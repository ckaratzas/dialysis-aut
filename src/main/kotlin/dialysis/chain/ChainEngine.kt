package dialysis.chain

import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.defaultRootRule
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.luks.luksAutOf
import dialysis.refinement.colorRefine1WL
import dialysis.solver.*
import dialysis.util.GraphIO
import java.io.File

/**
 * Christos, 2026-09-29: on the capped / exponential-|T_C| families (highly symmetric), does RECURSIVE decomposition
 * produce the same pieces over and over? If so, the equation system can be written over pieces instead of vertices.
 *
 * For each instance: PI colouring of G (dispatchColouring), then the recursion of [dialysis.decomposition.peel]
 * replayed with its depth recorded: at every call a QUOTIENT piece (tree + orphans of dialysisPerSpec from the
 * default root) and recursion into each remainder component; a BASE piece when the part is a tree or 1-WL-discrete.
 * Per depth: parts, pieces, distinct piece types by OUR key (size, edges, sorted degree sequence, multiset of PI
 * colours, and the same for the whole part), and -- as an ORACLE only -- distinct types by Traces certificate of the
 * PI-coloured induced piece, to see whether our key merges non-isomorphic pieces. Also: are sibling remainder
 * components isomorphic to each other (the "same decomposition repeats" question). Env PP_FILES, OUT.
 */
/** Deterministic depth budgets of the stabiliser chain, in solver work units (SeriesSolver.workBudget);
 *  calibrated 2026-09-30 on the laptop to the old 10 s / 60 s wall-clock passes (median 4.5e8 units/s over the
 *  depths that hit the 10 s limit on had, ag, pg, pp; range 0.5e8 .. 9e8). */
internal const val DEFAULT_WORK1 = 4_500_000_000L
internal const val DEFAULT_WORK2 = 27_000_000_000L
/** SC_ENFORCE_B2=1 (2026-11-01): enforce paper 5's (B2), each two-sided query gets the level's work budget, an undecided
 *  query abandons the depth (default off: the query has only the 1 h wall-clock cap, rem:budgeted). */
internal val enforceB2 = System.getenv("SC_ENFORCE_B2") == "1"
/** Cost cap of one relative net invariant evaluation (see relPlaneInv): all 680 branch triples at order 16. */
internal const val REL_COST = 3L * 680 * 16 * 16 * 16

/** The decomposition-guided stabiliser chain (papers 1, 2, 3): roots, level solves under the work budget, orbit phase
 *  with tuple search, reset passes and components. `open` only so that dialysis.campaign.ChainCampaign can drive it. */
open class ChainEngine {
    internal val traces by lazy { dialysis.cl.TracesJni() }

    internal val solver by lazy { SeriesSolver() }

    // orbit-phase fingerprint (2026-10-05, see OrbitPhase.fingerprint): SC_FP=old = previous code path; SC_FP_THREADS (default 4)
    internal val oldFp = System.getenv("SC_FP") == "old"

    internal val fpPool by lazy { java.util.concurrent.ForkJoinPool(System.getenv("SC_FP_THREADS")?.toIntOrNull()?.coerceAtLeast(1) ?: 4) }

    /** SC_ROOT=random (DSS diagnostics): a uniformly random non-singleton vertex, seeded by SC_ROOT_SEED. Correctness of
     *  the chain does not depend on the root rule (it computes the orbit of whatever root it takes). */
    internal val rootRnd by lazy { java.util.Random(System.getenv("SC_ROOT_SEED")?.toLongOrNull() ?: 1L) }

    internal fun randomRoot(c: LongArray): Int? {
        val size = HashMap<Long, Int>(); for (x in c) size.merge(x, 1, Int::plus)
        // (2026-11-26) with ChainStats.rootAllowed (typed nets: cells only) the random root is drawn among allowed vertices
        val allow = ChainStats.rootAllowed
        val ns = c.indices.filter { size.getValue(c[it]) > 1 && (allow == null || allow[it]) }
        return if (ns.isEmpty()) null else ns[rootRnd.nextInt(ns.size)]
    }

    /** True iff [roots] extend, by admissible vertices, to a frame of at most 4 vertices whose closure is the whole plane.
     *  Each closure spends one unit of [genFrameLeft]; at 0 it throws [GenFrameCap]. */
    internal fun extendsToGeneratingFrame(g: Graph, roots: List<Int>): Boolean {
        if (--genFrameLeft < 0) throw GenFrameCap()
        if (planeClosure(g, roots).all { it }) return true
        if (roots.size >= 4) return false
        return frameAdmissible(g, roots).any { extendsToGeneratingFrame(g, roots + it) }
    }

    internal class GenFrameCap : RuntimeException(null, null, false, false)

    /** SC_GENFRAME=1 on planes (opt-in; paper 5, App. planes, rem:genframe): keep the greedy root
     *  [greedy] of the first four if the roots still extend to a generating frame (closure = the whole plane), else take the
     *  first admissible vertex, in the greedy order (largest refined class, lowest vertex), that does. Under Killgrove's
     *  conjecture some frame of 4 vertices generates, so by induction the first 4 roots generate and depth 4 is discrete.
     *  The lookahead is capped at SC_GENFRAME_CAP closures per root (default 1e3; a successful lookahead took <= 28 on pp-9/16/25; Desarguesian planes of non-prime order
     *  have no generating frame and would need ~n^3): on the cap, or when nothing extends, the greedy root is kept, and the
     *  cap is counted in genFrameCapHits (BITS), so a run states whether the uncapped rule was followed. Opt-in because it is
     *  slower (laptop 2026-10-31: no gain on pp-9/16, pp-25-4 726 -> 1005 s; the time is in the orbit phase at depth 4). */
    var b2Abandons = 0; var genFrameSwaps = 0; var genFrameCapHits = 0; var genFrameMaxUsed = 0L
    /** SC_ROOT=peel/peelc: the pending root and the number of root-free decomposition steps (picks already fixed by c). */
    internal var peelPick: Int? = null; internal var peelFree = 0

    internal var genFrameLeft = 0L

    internal val genFrameCap = System.getenv("SC_GENFRAME_CAP")?.toLongOrNull() ?: 1_000L

    internal fun genFrameRoot(g: Graph, c: LongArray, roots: List<Int>, greedy: Int?): Int? {
        if (roots.size >= 4 || planeClosure(g, roots).all { it }) return greedy
        genFrameLeft = genFrameCap
        try {
            if (greedy != null && extendsToGeneratingFrame(g, roots + greedy)) { genFrameMaxUsed = maxOf(genFrameMaxUsed, genFrameCap - genFrameLeft); return greedy }
            val size = HashMap<Long, Int>(); for (v in 0 until g.n) size.merge(c[v], 1, Int::plus)
            val alt = frameAdmissible(g, roots).sortedWith(compareBy<Int>({ -size.getValue(c[it]) }, { it }))
                .firstOrNull { extendsToGeneratingFrame(g, roots + it) } ?: return greedy
            genFrameMaxUsed = maxOf(genFrameMaxUsed, genFrameCap - genFrameLeft); genFrameSwaps++; return alt
        } catch (e: GenFrameCap) { genFrameCapHits++; return greedy }
    }

    /**
     * RELATIVE plane slice invariant (2026-09-29): invariant of (G, prefix, s) under automorphisms fixing the prefix, where
     * [c] is the refined colouring with the prefix individualised. s's decomposition must be a net (no remainder, one slice,
     * every orphan meeting every branch exactly once), else null. Per branch triple, over all 6 role assignments (row X,
     * column Y, symbol Z): branch colours and the multiset over row pairs x < x' of (colours of x, x'; multiset of the cycles
     * of R_x^-1 R_x' on Y, each as (length, sorted colours of its members)). Everything is a multiset of colour-labelled
     * structure read off s's net, so any automorphism fixing the prefix maps it onto sigma(s)'s value.
     */
    /** SC_THREADS > 1 (2026-10-02): relative plane invariants of a batch of vertices are evaluated in parallel. They are
     *  pure functions of (g, c, s) -- dialysisPerSpec and relPlaneInv use only local state -- and every caller consumes the
     *  values in the original vertex order, so the queries asked and every result are identical to the sequential run. */
    internal val relThreads = System.getenv("SC_THREADS")?.toIntOrNull()?.coerceAtLeast(1) ?: 1

    internal val relPool: java.util.concurrent.ForkJoinPool? = if (relThreads > 1) java.util.concurrent.ForkJoinPool(relThreads) else null

    /** batch size of the parallel evaluation: small, so that an early stop of the consumer wastes little */
    internal val relBatch = if (relThreads > 1) 2 * relThreads else 1   // 1 = exactly the old one-at-a-time order

    internal fun relPlaneInvAll(g: Graph, c: LongArray, vs: IntArray): Array<Long?> {
        val out = arrayOfNulls<Long>(vs.size); val pool = relPool
        if (pool == null || vs.size <= 1) { for (i in vs.indices) out[i] = relPlaneInv(g, c, vs[i]); return out }
        pool.submit { java.util.stream.IntStream.range(0, vs.size).parallel().forEach { i -> out[i] = relPlaneInv(g, c, vs[i]) } }.get()
        return out
    }

    /** relPlaneInv calls and their total time (all threads), printed in the REL line of stabiliserChain */
    internal val relCalls = java.util.concurrent.atomic.AtomicLong(); private val relNanos = java.util.concurrent.atomic.AtomicLong()

    internal fun relPlaneInv(g: Graph, c: LongArray, s: Int): Long? {
        val t0 = System.nanoTime()
        try { return relPlaneInv0(g, c, s) } finally { relCalls.incrementAndGet(); relNanos.addAndGet(System.nanoTime() - t0) }
    }

    /** Orbit phase at depth [kStar]: pulled by the batch solve of H = (G, r0..r_{k*-1}) (solved ONCE), it walks levels
     *  j = k*-1 .. 0; at level j the candidates s (refined colour of r_j at depth j) outside the current orbit, and per s the
     *  extension tuples (matching refined colours). Orbit closure under the verified generators of H plus every verified
     *  witness (all fix r0..r_{j-1}); a candidate whose tuples all answer "no" excludes its orbit under the known group. */
    internal inner class OrbitPhase(val g: Graph, val col: Array<Content>, val roots: List<Int>, val kStar: Int, val globalInv: ((Int) -> Long?)? = null,
                                   val seedFor: ((List<Int>) -> List<IntArray>)? = null, val resetAt: Int = -1,
                                   val adaptiveR: Double = 0.0, val seedCount: Int = 0) {
        val known = mutableListOf<IntArray>(); var stabK = Double.NaN
        val orbitSize = IntArray(kStar); val candCount = IntArray(kStar); val testsAt = IntArray(kStar); val unknownAt = IntArray(kStar)
        val notes = mutableListOf<String>()
        /** 2026-10-31 (paper 5, Remark rem:caps): maps that preserve adjacency and the refined names but not the input colouring
         *  chi (possible only through a hash collision of refined names). Any > 0 makes the invocation non-exact. */
        var chiFail = 0
        private fun chiPreserved(phi: IntArray): Boolean = (0 until g.n).all { v -> col[phi[v]] == col[v] }
        /** every accepted automorphism goes through this: bijection, edges, and chi itself (not only refined names) */
        private fun chiOk(phi: IntArray): Boolean = (isAutomorphism(phi) && chiPreserved(phi)).also { if (!it) chiFail++ }
        private var j = kStar - 1
        private lateinit var cands: List<Int>; private lateinit var candIt: Iterator<Int>
        private var inOrb = BooleanArray(0); private var excluded = BooleanArray(0)
        private var curS = -1; private var curExt: Iterator<List<Int>>? = null; private var curAnyNull = false
        // fingerprint of curS not yet compared: it is only computed after curS's FIRST query answers "no" (2026-09-30: on
        // tori nearly every candidate is a positive settled by one query, and the eager fingerprint -- n refinements of n
        // vertices -- was > 90% of the time, grid-w-2-70 1,350 s at a discrete depth with 3 queries). Sound either way:
        // the fingerprint only ever excludes.
        private var curFpPending = false
        fun closure(start: Int): BooleanArray {
            val seen = BooleanArray(g.n); seen[start] = true; val q = ArrayDeque(listOf(start))
            while (q.isNotEmpty()) { val x = q.removeFirst(); for (h in known) { val y = h[x]; if (!seen[y]) { seen[y] = true; q.add(y) } } }
            return seen
        }
        private fun prefix() = roots.subList(0, j)
        private fun initLevel() {
            // SC_RESET (2026-10-05): pass 1 stops here and hands its verified generators to pass 2
            if (resetAt >= 0 && j == resetAt && j < kStar - 1) throw ChainReset(known.toList(), roots, j)
            // pass 2: generators of the known group K that fix this level's prefix pointwise (sound: verified automorphisms)
            seedFor?.invoke(prefix())?.forEach { h -> if (known.none { it.contentEquals(h) } && chiOk(h)) known.add(h) }
            val cj = refined(g, col, prefix()); val rj = roots[j]
            cands = (0 until g.n).filter { cj[it] == cj[rj] }; candIt = cands.iterator(); candCount[j] = cands.size; fpR = null; relCache.clear(); relTarget.clear()
            inOrb = closure(rj); excluded = BooleanArray(g.n); curS = -1; curExt = null; curAnyNull = false; satCd = null; pendingWit = null
        }
        private fun finishLevel() { orbitSize[j] = cands.count { inOrb[it] } }
        /** Invariant of (G, r0..r_{j-1}, s) under automorphisms fixing the prefix: the sorted multiset, over all t, of the
         *  refined colour multiset after individualising prefix + s + t. Different fingerprints prove s is not in r_j's orbit
         *  (2026-09-29: negative answers otherwise exhaust the whole extension tree -- pp-9-2 needed 1.4M queries). */
        private fun fingerprint(s: Int): LongArray {
            val pre = prefix()
            if (oldFp) return LongArray(g.n) { t -> val c = refined(g, col, pre + s + t); c.sort(); var h = 0x2545F4914F6CDD1DL; for (x in c) h = h * 1000003L xor x; h }.also { it.sort() }
            // 2026-10-05 (CLOSURE_BOUND_SPEC Phase 1(b), group Latin square graphs: n string-hashed refinements per candidate
            // took minutes on n = 6,561). Same invariant, computed faster: refine (prefix, s) ONCE, then per t mark t and refine
            // from that stable colouring -- the coarsest equitable refinement is the same partition as from scratch, and the
            // colour names are canonical, so equal/different fingerprints mean the same as before (up to 64-bit collisions,
            // which can only fail to exclude). Numeric hashing, t in parallel (deterministic: each t is independent).
            // SC_FP=old restores the previous code path.
            val base = refined(g, col, pre + s)
            val out = LongArray(g.n)
            fpPool.submit { java.util.stream.IntStream.range(0, g.n).parallel().forEach { t -> out[t] = fpOne(base, t) } }.get()
            return out.also { it.sort() }
        }
        private fun fpOne(base: LongArray, t: Int): Long {
            var c = base.copyOf(); c[t] = FP_MARK
            var k = distinct(c)
            while (true) {
                val nx = LongArray(g.n) { v -> var s = 0L; for (u in g.adj[v]) s += mix64(c[u]); mix64(c[v] * -0x61c8864680b583ebL xor s) }
                val k2 = distinct(nx); c = nx; if (k2 == k) break; k = k2
            }
            c.sort(); var h = 0x2545F4914F6CDD1DL; for (x in c) h = h * 1000003L xor x; return h
        }
        private fun distinct(c: LongArray): Int { val a = c.copyOf(); a.sort(); var k = if (a.isEmpty()) 0 else 1; for (i in 1 until a.size) if (a[i] != a[i - 1]) k++; return k }
        private var fpR: LongArray? = null
        /** Relative plane invariant cache for the current level (cleared per level: it depends on the prefix). */
        private val relCache = HashMap<Int, Long?>()
        val relInvOn = globalInv != null
        // SC_RELREC=0 / SC_RELCAND=0 (2026-11-01 profiling): skip the relative plane invariant inside the tuple search / as a
        // candidate filter. Sound either way (it only excludes); pp-25-104 spends ~94% of its CPU in relPlaneInv.
        private val relRec = relInvOn && System.getenv("SC_RELREC") != "0"
        private val relCand = relInvOn && System.getenv("SC_RELCAND") != "0"
        val fpExcluded = IntArray(kStar)
        /** relative plane invariant of each deeper root under ITS prefix (for the current level j; cleared per level) */
        private val relTarget = HashMap<Int, Long?>()
        // SC_PROGRESS=1 (2026-10-03): progress lines on stdout (output only; the computation is unchanged)
        private val progress = System.getenv("SC_PROGRESS") == "1"
        // SC_PRUNE=1 (2026-10-04, pp-27-6): automorphism pruning in the tuple search. At a node with image prefix img, the
        // known generators that fix img pointwise generate a subgroup K of Aut_(img); an element k of K maps the search tree
        // below image x onto the one below kx (k fixes img, preserves refinement and both invariants), so one image per
        // K-orbit suffices, for "yes" and for "no". Deterministic (generators in order found). Default off: bit-identical.
        private val prune = System.getenv("SC_PRUNE") == "1"
        // SC_STABPRUNE=1 (2026-10-17, 2-CLASS_SPEC option (c), sound refutation caching): as SC_PRUNE, but with the full
        // pointwise stabiliser K_(img) of the known group K (Schreier-Sims, passed down the tuple tree: K_(img,x) =
        // (K_(img))_x), not only the generators that happen to fix img. Every k in K_(img) maps the subtree below x onto the
        // one below kx with the same verdict (dead or witness), so one image per K_(img)-orbit suffices. Needs SC_PRUNE.
        private val stabPrune = prune && System.getenv("SC_STABPRUNE") == "1"
        var stabPruned = 0L
        // SC_LOOKAHEAD=1 (2026-10-17, 2-CLASS_SPEC option (c), stronger pair invariant; needs SC_FASTNODE): at a CANDIDATE node
        // (prefix + s, tuple depth 1) that passed the node invariant, a one-step lookahead on the canonical cell C = the
        // smallest cell of size >= 3 (ties: smaller colour value): the multiset over t in C of the node invariant of
        // (prefix + s + t), compared with the same for the domain (prefix + r_j), cached per level. An automorphism
        // carrying the domain prefix to the image prefix maps C onto itself (canonical colour names) and preserves every
        // refined colouring, so a mismatch refutes s. Diagnostic (PairInvariantDiag, s2): separates all 14 deep level-1
        // refutations (122-634 nodes each) with 124 refinements, and no orbit member.
        private val lookahead = System.getenv("SC_LOOKAHEAD") == "1" && System.getenv("SC_FASTNODE") == "1"
        var lookPruned = 0; var lookRefinements = 0L
        private val lookDomCache = HashMap<Int, Long?>()
        private val lookFrac = System.getenv("SC_LOOK_FRAC")?.toDoubleOrNull() ?: 1.0
        // per-candidate ski-rental state (set at the candidate node, checked at EVERY node of its subtree: the deep cost of a
        // refutation sits inside a single child's subtree, so a check between the candidate's children comes too late)
        private var lookCd: LongArray? = null; private var lookCi: LongArray? = null; private var lookPos = 0; private var lookJ = 0
        private var lookStartN = 0L; private var lookCostN = Long.MAX_VALUE; private var lookState = 0   // 0 armed/off, 1 passed, 2 refuted
        private fun lookCheck(): Boolean {   // true = the current candidate is refuted by the lookahead: abort its subtree
            if (lookState == 2) return true
            if (lookState != 0 || lookCi == null || recNodes - lookStartN < lookCostN) return false
            val dv = lookDomCache.getOrPut(lookJ) { lookValue(lookCd!!, lookPos) }
            lookState = if (dv != lookValue(lookCi!!, lookPos)) { nodePruned[lookJ]++; lookPruned++; 2 } else 1
            return lookState == 2
        }
        private fun msHash(c: LongArray): Long { val a = c.copyOf(); a.sort(); var h = 0x2545F4914F6CDD1DL; for (x in a) h = h * 1000003L xor x; return h }
        private fun lookCell(c: LongArray): Long? {
            val cnt = HashMap<Long, Int>(); for (x in c) cnt.merge(x, 1, Int::plus)
            var best: Long? = null; var bs = Int.MAX_VALUE
            for ((x, k) in cnt) if (k >= 3 && (k < bs || (k == bs && x < best!!))) { bs = k; best = x }
            return best
        }
        /** lookahead value of a node colouring c at mark position pos: (cell colour, sorted child invariants) hashed */
        private fun lookValue(c: LongArray, pos: Int): Long? {
            val col = lookCell(c) ?: return null
            val hs = ArrayList<Long>(); for (t in 0 until g.n) if (c[t] == col) { hs.add(msHash(extendCol(c, t, pos))); lookRefinements++ }
            hs.sort(); var h = col * 31L + hs.size; for (x in hs) h = h * 1000003L xor x; return h
        }
        /** A group as generators plus its exact order (randomised Schreier-Sims needs the order). */
        inner class SG(val gens: List<IntArray>, val order: java.math.BigInteger)
        // 2026-10-17 cost breakdown (s2): deterministic Schreier-Sims on 16,384 points cost ~150 s of 577 s. The order of
        // <known> is known exactly: all known generators fix r_0..r_{j-1}; the stabiliser of r_j in <known> is
        // Aut_(r_0..r_j) (complete: deeper levels are finished), of order stabK * prod_{i>j} orbit_i; the orbit of r_j is
        // inOrb. So |<known>| = stabK * prod_{i>j} orbit_i * |inOrb|, and PermGroup.ofOrder (randomised, exact on return,
        // throws on a wrong target) builds the BSGS with the image prefix as base.
        private fun knownSG(): SG? {
            if (known.isEmpty() || stabK.isNaN() || stabK > 9.0e15 || stabK != Math.rint(stabK)) return null
            var o = java.math.BigInteger.valueOf(stabK.toLong())
            for (i in j + 1 until kStar) o = o.multiply(java.math.BigInteger.valueOf(orbitSize[i].toLong()))
            o = o.multiply(java.math.BigInteger.valueOf(inOrb.count { it }.toLong()))
            return SG(known.toList(), o)
        }
        private fun stabSG(p: SG?, pts: List<Int>): SG? {
            if (p == null || p.order == java.math.BigInteger.ONE) return null
            val grp = dialysis.group.PermGroup.ofOrder(g.n, p.gens, p.order, pts.toIntArray())
            val k = pts.size
            var o = java.math.BigInteger.ONE; for (l in grp.levels.drop(k)) o = o.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong()))
            if (o == java.math.BigInteger.ONE) return null
            return SG(grp.stabiliserGens(k), o)
        }
        // SC_NODE_INV=1 (2026-10-05, CLOSURE_BOUND_SPEC Phase 1(b)): node-invariant pruning at EVERY depth of the tuple search.
        // At a node the domain refinement cd and the image refinement ci are canonical (E), so an automorphism mapping the
        // domain prefix onto the image prefix gives equal colour multisets; different multisets prune the whole subtree with
        // no query. Default off: bit-identical.
        private val nodeInv = System.getenv("SC_NODE_INV") == "1"
        private val netClose = if (System.getenv("SC_NETCLOSE") == "1") NetClosure.of(g) else null
        private val netDom = HashMap<Int, Int>()
        // SC_FP_AFTER=k (2026-10-05): the lazy fingerprint runs only after k "no" answers for the same candidate (default 1 =
        // previous behaviour). On group Latin square graphs a non-orbit candidate is refuted after ~1 query, and the
        // fingerprint (n refinements) then costs ~50 s per candidate and excludes nothing more.
        private val fpAfter = System.getenv("SC_FP_AFTER")?.toIntOrNull()?.coerceAtLeast(1) ?: 1
        private var curNo = 0
        private val resetDepth = (System.getenv("SC_RESET_DEPTH") ?: "2").toInt()
        val nodePruned = IntArray(kStar)
        // per refuted candidate (SC_NODE_INV only): deepest tuple depth reached (1 = the candidate node, kStar-j = a leaf) and
        // whether a leaf was queried -- the "c" of Condition A_c (CLOSURE_BOUND_SPEC)
        private var curMaxD = 0; private var curLeaves = 0
        // cost model (2026-10-05, SC_NODE_INV only): search nodes per tuple depth for the current candidate, aggregated per level
        // separately for refutations and for witnesses; effective branching = nodes(t+1) / nodes(t) within one candidate
        private val curNodesAt = IntArray(kStar + 2)
        inner class SearchStats { var count = 0; var sum = 0L; var max = 0; var maxBeta = 0.0; val atDepth = LongArray(kStar + 2)
            fun add() { val tot = curNodesAt.sum(); count++; sum += tot; if (tot > max) max = tot
                for (t in curNodesAt.indices) atDepth[t] += curNodesAt[t].toLong()
                for (t in 1 until curNodesAt.size - 1) if (curNodesAt[t] > 0) maxBeta = maxOf(maxBeta, curNodesAt[t + 1].toDouble() / curNodesAt[t]) }
            override fun toString() = if (count == 0) "-" else "n=$count nodes sum=$sum max=$max beta_max=${"%.2f".format(maxBeta)} perDepth=${atDepth.drop(1).dropLastWhile { it == 0L }}" }
        val refStats = Array(kStar) { SearchStats() }; val witStats = Array(kStar) { SearchStats() }
        val cutHist = Array(kStar) { sortedMapOf<Int, Int>() }; val leafRefuted = IntArray(kStar)
        // 2026-10-29 (paper 4, refutation bits): largest tuple search of ONE candidate per level (refuted or witness), always on
        val maxCandNodes = IntArray(kStar)
        // candidates individually decided NOT in the orbit (searched and refuted, or excluded by an invariant); the rest of the
        // non-orbit candidates fall to orbit closure of those under the known group
        val decidedNeg = IntArray(kStar)
        // 2026-10-31 (paper 5, Condition R_t): ALWAYS on, output only. A dead node = a search node whose explored subtree yielded
        // no witness (a child of the tuple search that returned, a refuted candidate, or a candidate excluded by an invariant
        // before any search: height 0). deadHist[j] = {height -> count}; height = depth of the deepest explored node below it.
        // Orbit pruning skips only children whose subtrees are images of an explored one (same height), so it does not change
        // the maximum. SC_FREESEARCH: only the candidate roots are recorded.
        val deadHist = Array(kStar) { sortedMapOf<Int, Int>() }
        private fun noteDead(h: Int) { deadHist[j].merge(h, 1, Int::plus) }
        // 2026-10-31 (paper 5, Condition B): solver work units (deterministic, SeriesSolver.work) between two
        // consecutive answers = the cost of one two-sided query at this depth; output only
        var maxQueryWork = 0L; private var lastWork = -1L
        // SC_ENFORCE_B2=1 (2026-11-01, paper 5 def:budgeted (B2)): the solver caps each query at the level's work budget; an
        // undecided query (over budget, a cap, no witness, chi failure) abandons the depth: no further queries are supplied
        var abandoned = false
        fun tick(work: Long) { if (lastWork >= 0) maxQueryWork = maxOf(maxQueryWork, work - lastWork); lastWork = work }
        private fun noteCand() { val t = curNodesAt.sum(); if (t > maxCandNodes[j]) maxCandNodes[j] = t }
        private fun recordRefuted() {
            noteCand(); decidedNeg[j]++; noteDead(maxOf(curMaxD - 1, 0))
            if (nodeInv) { cutHist[j].merge(curMaxD, 1, Int::plus); if (curLeaves > 0) leafRefuted[j]++; refStats[j].add() }
            // SC_RESET=adaptive (v2): reset right after the first COMPLETED refutation that needed search below depth 1 (v1 fired
            // on any deep search, including positive candidates whose witness search goes deep: a regression everywhere),
            // on a level whose class is >= R x the known orbit, if this pass found generators beyond its seeds
            if (adaptiveR > 0 && curMaxD >= resetDepth && known.size > seedCount && cands.size >= adaptiveR * cands.count { inOrb[it] })
                throw ChainReset(known.toList(), roots, j)
        }
        private fun sameMultiset(a: LongArray, b: LongArray): Boolean { val x = a.copyOf(); val y = b.copyOf(); x.sort(); y.sort(); return x.contentEquals(y) }
        private val t0p = System.currentTimeMillis(); private var lastP = 0L; private var recNodes = 0L
        private fun prog(msg: String, force: Boolean = false) { if (!progress) return; val now = System.currentTimeMillis()
            if (force || now - lastP > 30000) { lastP = now; println("PROGRESS %8.1fs level=%d %s recNodes=%d%s".format((now - t0p) / 1000.0, j, msg, recNodes, if (netClose != null) " netPruned=${NetClosure.pruned.get()}" else "")); System.out.flush() } }
        // SC_FASTNODE=1 (2026-10-06, stress test: ~0.3-0.6 s per search node = two string-hashed refinements from scratch).
        // Node checks only (not the colourings handed to the solver): the domain colouring of roots[0 until l] is cached per
        // l, and each image node refines its parent's stable colouring plus one mark (numeric hashing). Same partitions; the
        // names are canonical for the procedure, and domain and image use the same procedure, so an automorphism carries
        // one onto the other with equal names: every node makes the same pruning decision. Default off: bit-identical.
        private val fastNode = System.getenv("SC_FASTNODE") == "1"
        private val domCache = HashMap<Int, LongArray>()
        private fun fastRefine(c0: LongArray): LongArray {
            var c = c0; var k = distinct(c)
            while (true) {
                val nx = LongArray(g.n) { v -> var s = 0L; for (u in g.adj[v]) s += mix64(c[u]); mix64(c[v] * -0x61c8864680b583ebL xor s) }
                val k2 = distinct(nx); c = nx; if (k2 == k) return c; k = k2
            }
        }
        // SC_TRACEREF=1 (with SC_FASTNODE; November 2026, third paper Version 3, loops section): ordered-partition refinement
        // with trace (OrdRefiner). A node is refined from its parent's partition and compared event by event with the domain
        // side; it is pruned at the first differing event. Colours = cell positions, never vertex names.
        private val traceRef = System.getenv("SC_TRACEREF") == "1" && fastNode
        private val ord by lazy { OrdRefiner(g) }
        private val domTrace = HashMap<Int, LongArray>()
        private fun extendCol(c: LongArray, v: Int, pos: Int): LongArray { if (traceRef) return ord.extend(c, v, null)!!
            val c0 = c.copyOf(); c0[v] = h64("node-mark$pos"); return fastRefine(c0) }
        /** Fast colouring of (G, col) with roots[0 until l] individualised, l <= kStar (cached; independent of the level j). */
        private fun domAt(l: Int): LongArray = domCache[l] ?: (if (traceRef) { val tb = LongArrayBuilder()
                (if (l == 0) ord.initial(LongArray(g.n) { h64(col[it].serialize()) }, tb) else ord.extend(domAt(l - 1), roots[l - 1], null, tb)!!).also { domTrace[l] = tb.toArray() } }
            else if (l == 0) fastRefine(LongArray(g.n) { h64(col[it].serialize()) })
            else extendCol(domAt(l - 1), roots[l - 1], l - 1)).also { domCache[l] = it }
        // SC_FREESEARCH=1 (2026-10-06, stress test): decide each candidate s at level j by an individualisation-refinement search
        // of our own instead of image tuples of the chain's roots + solver queries. Domain path: r_j, then always the lowest vertex
        // of the smallest non-singleton cell (ties: smaller colour value), until discrete; cached per level. Image side: s, then
        // every vertex with the domain choice's colour, pruned by the node invariant and by orbits of known automorphisms that fix
        // the image prefix. A discrete leaf gives a bijection, checked edge by edge: an automorphism is a witness. Exhaustive, so
        // "none found" refutes s: any automorphism fixing the prefix with r_j -> s carries the domain path onto an image branch
        // with equal canonical colours at every node. Needs SC_FASTNODE (canonical incremental colourings). Default off.
        private val freeSearch = System.getenv("SC_FREESEARCH") == "1" && System.getenv("SC_FASTNODE") == "1"
        private var satCd: LongArray? = null
        private var pendingWit: IntArray? = null
        private val histFirst = System.getenv("SC_HIST_FIRST") == "1"; var histRef = 0
        private var freeDomLevel = -1; private val freeDom = ArrayList<LongArray>(); private val freeDomV = ArrayList<Int>()
        private val sortedAdj by lazy { Array(g.n) { g.adj[it].copyOf().also { a -> a.sort() } } }
        private fun isAutomorphism(phi: IntArray): Boolean {
            val seen = BooleanArray(g.n); for (v in phi) { if (v < 0 || v >= g.n || seen[v]) return false; seen[v] = true }
            for (u in 0 until g.n) { val au = sortedAdj[phi[u]]; if (au.size != g.adj[u].size) return false
                for (w in g.adj[u]) if (java.util.Arrays.binarySearch(au, phi[w]) < 0) return false }
            return true
        }
        private fun cellChoice(c: LongArray): Int {   // lowest vertex of the smallest non-singleton cell, -1 if discrete
            val cnt = HashMap<Long, Int>(); for (x in c) cnt.merge(x, 1, Int::plus)
            var best: Long? = null; var bs = Int.MAX_VALUE
            for ((x, k) in cnt) if (k > 1 && (k < bs || (k == bs && x < best!!))) { bs = k; best = x }
            if (best == null) return -1
            for (v in 0 until g.n) if (c[v] == best) return v
            return -1
        }
        private fun freeDomain(t: Int): LongArray {   // domain colouring after r_j and t further choices
            if (freeDomLevel != j) { freeDomLevel = j; freeDom.clear(); freeDomV.clear(); freeDom.add(extendCol(domAt(j), roots[j], j)) }
            while (freeDom.size <= t) { val c = freeDom.last(); val v = cellChoice(c); check(v >= 0) { "freeDomain past discrete" }
                freeDomV.add(v); freeDom.add(extendCol(c, v, j + freeDom.size)) }
            return freeDom[t]
        }
        /** Witness automorphism (fixes the prefix, r_j -> s) or null (s refuted). */
        private fun freeDecide(s: Int): IntArray? {
            fun dfs(ic: LongArray, img: List<Int>, t: Int): IntArray? {
                val d = t + 1; if (d > curMaxD) curMaxD = d; if (d < curNodesAt.size) curNodesAt[d]++ else curNodesAt[curNodesAt.size - 1]++
                recNodes++; prog("free cand=$s depth=$d img=${img.drop(j)}")
                val dc = freeDomain(t)
                if (!sameMultiset(dc, ic)) { nodePruned[j]++; return null }
                if (cellChoice(dc) < 0) {   // discrete leaf: read off the bijection and verify it
                    curLeaves++
                    val byCol = HashMap<Long, Int>(g.n * 2); for (v in 0 until g.n) byCol[ic[v]] = v
                    val phi = IntArray(g.n) { v -> byCol[dc[v]] ?: -1 }
                    return if (isAutomorphism(phi) && phi[roots[j]] == s && (0 until j).all { phi[roots[it]] == roots[it] }) { if (chiOk(phi)) phi else null } else null
                }
                freeDomain(t + 1); val dv = freeDomV[t]; val target = dc[dv]
                var orbRep: IntArray? = null
                if (prune) { val fix = known.filter { h -> img.all { h[it] == it } }
                    if (fix.isNotEmpty()) { val par = IntArray(g.n) { it }
                        fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
                        for (h in fix) for (v in 0 until g.n) { val a = find(v); val b = find(h[v]); if (a != b) par[maxOf(a, b)] = minOf(a, b) }
                        orbRep = IntArray(g.n) { find(it) } } }
                val seenRep = HashSet<Int>()
                for (w in 0 until g.n) {
                    if (ic[w] != target) continue
                    if (orbRep != null && !seenRep.add(orbRep[w])) continue
                    val r = dfs(extendCol(ic, w, j + 1 + t), img + w, t + 1)
                    if (r != null) return r
                }
                return null
            }
            return dfs(extendCol(domAt(j), s, j), roots.subList(0, j) + s, 0)
        }
        private fun extTuples(s: Int): Sequence<List<Int>> {
            val pre = prefix(); val rj = roots[j]; val jj = j
            // 2026-09-30: image tuples filtered by the same invariants as the candidates. An automorphism mapping the root
            // prefix onto the image prefix maps r_level to an image with the SAME global plane invariant (Aut(G)-invariant)
            // and the SAME relative plane invariant (the canonical refined colours correspond, so relPlaneInv carries over);
            // null-ness (net or not) is invariant too. Without this, pp-16-6 spent 230,856 queries on POSITIVE candidates:
            // the colour class of r1 under (s) has 272 vertices of which 3 extend.
            return sequence {
                suspend fun SequenceScope<List<Int>>.rec(img: List<Int>, level: Int, par: LongArray?, stab: Lazy<SG?>?): Int {
                    if (level - jj > curMaxD) curMaxD = level - jj
                    if (level - jj < curNodesAt.size) curNodesAt[level - jj]++
                    if (level == kStar) {
                        if (traceRef) { domAt(kStar); if (ord.extend(par!!, img.last(), domTrace.getValue(kStar)) == null) { nodePruned[jj]++; return 0 } }
                        else if (nodeInv && !sameMultiset(if (fastNode) domAt(kStar) else refined(g, col, pre + rj + roots.subList(jj + 1, kStar)),
                                                     if (fastNode) extendCol(par!!, img.last(), kStar - 1) else refined(g, col, img))) { nodePruned[jj]++; return 0 }
                        curLeaves++; yield(img.drop(pre.size + 1)); return 0 }
                    recNodes++; prog("cand=$s tupleDepth=${level - jj} img=${img.drop(pre.size)}")
                    val cd = if (fastNode) domAt(level) else refined(g, col, pre + rj + roots.subList(jj + 1, level))
                    val ci = if (traceRef) (ord.extend(par!!, img.last(), domTrace.getValue(level)) ?: run { nodePruned[jj]++; return 0 })
                             else if (fastNode) extendCol(par!!, img.last(), level - 1) else refined(g, col, img)
                    if (!traceRef && nodeInv && !sameMultiset(cd, ci)) { nodePruned[jj]++; return 0 }
                    // SC_NETCLOSE=1 (2026-11-10): sub-net closure size, domain tuple vs image tuple (NetClosure)
                    if (netClose != null && netDom.getOrPut(jj * 4096 + level) { netClose.size(pre + rj + roots.subList(jj + 1, level)) } != netClose.size(img)) {
                        nodePruned[jj]++; NetClosure.pruned.incrementAndGet(); return 0 }
                    // ski-rental: the lookahead (|C| refinements) runs only once this candidate's subtree has used |C| search nodes,
                    // so witnesses and quick refutations never pay for it and the overhead is at most 2x the better choice
                    if (lookahead && level - jj == 1) {
                        val lc = lookCell(ci)
                        lookCd = cd; lookCi = ci; lookPos = level; lookJ = jj; lookStartN = recNodes; lookState = 0
                        // SC_LOOK_FRAC (default 1): trigger after FRAC * |C| subtree nodes (1 = classic ski-rental, overhead <= 2x)
                        lookCostN = if (lc == null) Long.MAX_VALUE else maxOf(1L, (ci.count { it == lc } * lookFrac).toLong())
                    }
                    fun lookFails(): Boolean = pendingWit != null || (lookahead && lookCheck()) || (curS < 0) || (luksDue() && luksLevel())
                    var hgt = 0
                    // a child that returns yielded no witness (a witness ends the sequence): a dead node of the given height
                    suspend fun SequenceScope<List<Int>>.recChild(x: Int, cs: Lazy<SG?>?, np: LongArray?) { val h = rec(img + x, level + 1, np, cs); deadHist[jj].merge(h, 1, Int::plus); hgt = maxOf(hgt, h + 1) }
                    if (lookFails()) return hgt
                    val target = roots[level]
                    val gi = globalInv; val giT = gi?.invoke(target)
                    val rrT = if (relRec) relTarget.getOrPut(level) { relPlaneInv(g, cd, target) } else null
                    // lazily, as before: collect up to relBatch images that pass the (cached) global invariant, evaluate their
                    // relative invariants together, then recurse in vertex order; relBatch = 1 is the old sequential order
                    val batch = ArrayList<Int>(relBatch); var t = 0
                    // orbits of the known generators that fix the image prefix pointwise (SC_PRUNE)
                    var orbRep: IntArray? = null; var repSeen: BooleanArray? = null
                    // SC_STABPRUNE: lazy. K_(img) is computed only when a node is about to explore its SECOND child, i.e. after the
                    // first child's subtree yielded no witness (a sequence is pulled further only on "no"); witness searches whose
                    // first child succeeds pay no Schreier-Sims (2026-10-17 cost breakdown: 150 s of 577 s at level 0).
                    val exploredHere = ArrayList<Int>(); var stabDone = false
                    fun stabSkip(x: Int): Boolean {
                        if (exploredHere.isEmpty()) { exploredHere.add(x); return false }
                        if (!stabDone) { stabDone = true; val st = stab?.value
                            if (st != null) { orbRep = dialysis.group.Perms.orbits(g.n, st.gens); repSeen = BooleanArray(g.n).also { rs -> for (e in exploredHere) rs[orbRep!![e]] = true } } }
                        val o = orbRep; val rs = repSeen
                        if (o != null && rs != null) { if (rs[o[x]]) { stabPruned++; return true }; rs[o[x]] = true }
                        exploredHere.add(x); return false
                    }
                    if (stabPrune) { }
                    else if (prune) { val fix = known.filter { h -> img.all { h[it] == it } }
                        if (fix.isNotEmpty()) { val par = IntArray(g.n) { it }
                            fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
                            for (h in fix) for (v in 0 until g.n) { val a = find(v); val b = find(h[v]); if (a != b) par[maxOf(a, b)] = minOf(a, b) }
                            orbRep = IntArray(g.n) { find(it) }; repSeen = BooleanArray(g.n) } }
                    while (t < g.n || batch.isNotEmpty()) {
                        while (t < g.n && batch.size < relBatch) { val tt = t++; if (ci[tt] == cd[target] && (gi == null || giT == null || gi(tt).let { it == null || it == giT })) {   // null = unknown, never a filter (2026-10-31)
                            val o = orbRep; val rs = repSeen
                            if (!stabPrune && o != null && rs != null) { if (rs[o[tt]]) continue; rs[o[tt]] = true }
                            batch.add(tt) } }
                        if (batch.isEmpty()) break
                        val nextPar = if (fastNode) ci else null
                        fun child(x: Int) = if (stabPrune && stab != null) lazy { stabSG(stab.value, listOf(x)) } else null
                        if (!relRec) { for (x in batch) { if (lookFails()) return hgt; if (stabPrune && stabSkip(x)) continue; recChild(x, child(x), nextPar) } }
                        else { val rel = relPlaneInvAll(g, ci, batch.toIntArray()); for (i in batch.indices) if (rel[i] == rrT) { if (lookFails()) return hgt; if (stabPrune && stabSkip(batch[i])) continue; recChild(batch[i], child(batch[i]), nextPar) } }
                        batch.clear()
                    }
                    return hgt
                }
                rec(pre + s, jj + 1, if (fastNode) domAt(jj) else null, if (stabPrune) lazy { stabSG(knownSG(), pre + s) } else null)
            }
        }
        // SC_LUKS_DECIDE=T (2026-11-12, Christos: "the non-abelian step inside the chain"): ski rental per level. When one
        // candidate of level j has asked T two-sided queries, compute H_j = Aut(G, chi)_(r_0..r_{j-1}) ONCE by the (D) route
        // (luksAutOf: invariant cut, piece groups, Luks over the quotient), seeded with the refined colouring of the prefix.
        // An automorphism fixing the prefix and preserving chi preserves that colouring, and luksAutOf's automorphisms preserve
        // the seed, which refines chi; so H_j is the whole level stabiliser and the orbit of r_j under H_j is exact. The level
        // is then finished: every candidate outside that orbit is refuted. If (D) does not apply (no invariant cut, a piece
        // not solved) or a generator fails the checks, nothing is changed and the tuple search continues (sound either way).
        // Bound: if (D) is polynomial on G (Cut_d), it is on every coloured G_(prefix) (the cut stays invariant, piece groups
        // are subgroups), so the chain costs at most k* (D) calls on top of the capped tuple search. SC_LUKS_S: (D) deadline
        // per piece in seconds (default 600). A fresh SeriesSolver, so the running batch's solver state is untouched.
        private val luksDecide = System.getenv("SC_LUKS_DECIDE")?.toIntOrNull() ?: 0
        private val luksTried = BooleanArray(kStar); val luksLevels = IntArray(kStar); var luksFail = 0; var luksMs = 0L
        private var candTests0 = 0; private var candNodes0 = 0L
        /** this candidate's work so far (queries asked + tuple-search nodes) has reached T, and level j has not tried (D) */
        private fun luksDue(): Boolean = luksDecide > 0 && !luksTried[j] && curS >= 0 && (testsAt[j] - candTests0) + (recNodes - candNodes0) >= luksDecide
        // SC_LUKS_MODE (2026-11-12): level (default) = (D) on G coloured by the prefix, once per level; global = (D) ONCE on
        // (G, chi) (cached), then H_j = its pointwise stabiliser of the prefix by randomised Schreier-Sims with the known
        // order (exact on return); fallback = level first, global if the level call fails. SC_LUKS_LOG=1: (D)'s own log lines.
        private val luksMode = System.getenv("SC_LUKS_MODE") ?: "level"
        private val luksLog = System.getenv("SC_LUKS_LOG") == "1"
        private var globalAut: dialysis.group.PermGroup? = null; private var globalTried = false
        private fun luksCall(seed: LongArray): Pair<dialysis.group.PermGroup?, String> = try {
            dialysis.solver.SeriesSolver().luksAutOf(g, seed, (System.getenv("SC_LUKS_S")?.toLongOrNull() ?: 600) * 1000,
                rec = if (System.getenv("LUKS_RECURSE") == "1") 0 else -1, cutSeed = refined(g, col, emptyList()),
                log = { if (luksLog) prog("  (D) $it", force = true) })
        } catch (e: Throwable) { null to "${e.javaClass.simpleName} ${e.message ?: ""}" }
        /** generators of H_j = Aut(G, chi)_(prefix), or null (then nothing is changed) */
        private fun levelGroup(pre: List<Int>): Pair<List<IntArray>, java.math.BigInteger>? {
            if (luksMode != "global") {
                val (grp, why) = luksCall(refined(g, col, pre))
                if (grp != null) return grp.generators to grp.order
                prog("luks level solve failed: ${why.take(160)}", force = true)
                if (luksMode != "fallback") return null
            }
            if (!globalTried) { globalTried = true; val t = System.currentTimeMillis()
                val (ga, why) = luksCall(refined(g, col, emptyList()))
                if (ga == null) prog("luks global solve failed: ${why.take(160)}", force = true)
                else { globalAut = ga; prog("luks global solve done: |Aut| = ${ga.order} (${(System.currentTimeMillis() - t) / 1000.0}s)", force = true) } }
            val ga = globalAut ?: return null
            if (pre.isEmpty()) return ga.generators to ga.order
            val st = try { dialysis.group.PermGroup.ofOrder(g.n, ga.generators, ga.order, pre.toIntArray()) } catch (e: Throwable) { prog("luks stabiliser failed: ${e.message}", force = true); return null }
            val k = pre.size
            check((0 until k).all { st.levels[it].point == pre[it] }) { "stabiliser base does not start with the prefix" }
            if (k >= st.levels.size) return emptyList<IntArray>() to java.math.BigInteger.ONE
            var o = java.math.BigInteger.ONE; for (l in st.levels.drop(k)) o = o.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong()))
            return st.stabiliserGens(k) to o
        }
        private fun luksLevel(): Boolean {
            luksTried[j] = true
            val t = System.currentTimeMillis(); val pre = prefix(); val rj = roots[j]
            prog("luks level solve ($luksMode): prefix=${pre.size} cand=$curS after ${testsAt[j] - candTests0} queries, ${recNodes - candNodes0} nodes", force = true)
            val res = levelGroup(pre)
            luksMs += System.currentTimeMillis() - t
            if (res == null) { luksFail++; return false }
            val (gens, order) = res
            if (gens.any { h -> pre.any { h[it] != it } || !chiOk(h) }) { luksFail++; prog("luks level solve: a generator fails the prefix/chi check", force = true); return false }
            for (h in gens) if (known.none { it.contentEquals(h) }) known.add(h)
            inOrb = closure(rj)
            for (c in cands) if (!inOrb[c]) excluded[c] = true
            luksLevels[j] = 1; curS = -1; curExt = null; curAnyNull = false; pendingWit = null
            prog("luks level solve done: orbit=${inOrb.count { it }} of ${cands.size} candidates, |H| = $order (${(System.currentTimeMillis() - t) / 1000.0}s)", force = true)
            return true
        }
        fun start(h: ParityResult) {
            stabK = h.autOrder ?: Double.NaN; for (x in h.generators ?: emptyList()) if (chiOk(x)) known.add(x)   // a failure makes the run non-exact
            if (j >= 0) initLevel()
        }
        /** Supplier for the batch: consume the answer to the previous image, return the next image or null. */
        fun next(ans: Boolean?, phi: IntArray?): Array<Content>? {
            if (j < 0) return null
            if (ans != null) prog("answer=$ans cand=$curS tests=${testsAt[j]}", force = true)
            when (ans) {
                true -> if (curS >= 0) {
                    val rj = roots[j]
                    if (phi == null || phi[rj] != curS || prefix().any { phi[it] != it }) { unknownAt[j]++; notes.add("witness missing or not fixing the prefix") }
                    else if (!chiOk(phi)) { unknownAt[j]++; notes.add("witness does not preserve chi") }
                    else { noteCand(); known.add(phi); inOrb = closure(rj); if (nodeInv) witStats[j].add() }
                    curS = -1; curExt = null; curAnyNull = false
                }
                null -> if (curS >= 0) curAnyNull = true
                false -> if (curS >= 0 && curFpPending && ++curNo >= fpAfter) {
                    curFpPending = false
                    val fr = fpR ?: fingerprint(roots[j]).also { fpR = it }
                    if (!fingerprint(curS).contentEquals(fr)) { fpExcluded[j]++; recordRefuted(); val o = closure(curS); for (v in 0 until g.n) if (o[v]) excluded[v] = true
                        curS = -1; curExt = null; curAnyNull = false }
                }
            }
            if (enforceB2 && (curAnyNull || unknownAt[j] > 0)) { abandoned = true; return null }
            while (true) {
                val e = curExt
                if (curS >= 0 && e != null && luksDue() && luksLevel()) continue
                if (curS >= 0 && e != null && e.hasNext()) { testsAt[j]++; return asContent(refined(g, col, prefix() + curS + e.next())) }
                if (curS >= 0) {   // all tuples of curS answered "no" (or stopped)
                    val pw = pendingWit
                    if (pw != null) { pendingWit = null; noteCand(); known.add(pw); inOrb = closure(roots[j]); if (nodeInv) witStats[j].add() }
                    else if (curAnyNull) unknownAt[j]++ else { recordRefuted(); val o = closure(curS); for (v in 0 until g.n) if (o[v]) excluded[v] = true }
                    curS = -1; curExt = null; curAnyNull = false
                }
                var s0 = -1
                while (candIt.hasNext()) { val c = candIt.next(); if (!inOrb[c] && !excluded[c]) { s0 = c; break } }
                if (s0 >= 0) {
                    // cheap invariant first: a different fingerprint proves "not in the orbit" without any query
                    // cheapest first: the global net invariant is cached per vertex, the relative one costs a full evaluation
                    // SC_HIST_FIRST=1 (2026-11-08, SAT experiment by-product): the 1-WL histogram test of (prefix + r_j) against
                    // (prefix + s0) before the plane invariants; a different histogram proves s0 not in the orbit (E)
                    if (histFirst) {
                        val cdS = satCd ?: refined(g, col, prefix() + roots[j]).also { satCd = it }
                        if (!sameMultiset(cdS, refined(g, col, prefix() + s0))) { histRef++; fpExcluded[j]++; decidedNeg[j]++; noteDead(0); val o = closure(s0); for (v in 0 until g.n) if (o[v]) excluded[v] = true; continue }
                    }
                    val gi = globalInv; val giR = gi?.invoke(roots[j])
                    if (gi != null && giR != null) { val gs = gi(s0); if (gs != null && gs != giR) { fpExcluded[j]++; decidedNeg[j]++; noteDead(0); val o = closure(s0); for (v in 0 until g.n) if (o[v]) excluded[v] = true; continue } }
                    if (relCand) {
                        val cj = refined(g, col, prefix())
                        val rr = relCache.getOrPut(roots[j]) { relPlaneInv(g, cj, roots[j]) }
                        if (rr != null && relPool != null && s0 !in relCache) {
                            // prefetch: s0 and the next open candidates (not yet in the orbit, not excluded) in one parallel batch
                            val ahead = ArrayList<Int>(relBatch).apply { add(s0) }
                            var p = cands.indexOf(s0) + 1
                            while (ahead.size < relBatch && p < cands.size) { val c2 = cands[p++]; if (!inOrb[c2] && !excluded[c2] && c2 !in relCache) ahead.add(c2) }
                            val vals = relPlaneInvAll(g, cj, ahead.toIntArray()); for (i in ahead.indices) relCache[ahead[i]] = vals[i]
                        }
                        if (rr != null) { val rs = relCache.getOrPut(s0) { relPlaneInv(g, cj, s0) }
                            if (rs != null && rs != rr) { fpExcluded[j]++; decidedNeg[j]++; noteDead(0); val o = closure(s0); for (v in 0 until g.n) if (o[v]) excluded[v] = true; continue } }
                    }
                    prog("start cand=$s0 (#${cands.indexOf(s0) + 1} of ${cands.size}, inOrb=${inOrb.count { it }}, excluded=${excluded.count { it }}, tests=${testsAt[j]})", force = true)
                    if (freeSearch) {
                        curMaxD = 0; curLeaves = 0; curNodesAt.fill(0)
                        val phi = freeDecide(s0)
                        if (phi != null) { noteCand(); known.add(phi); inOrb = closure(roots[j]); if (nodeInv) witStats[j].add(); prog("answer=true cand=$s0 (free search)", force = true) }
                        else { recordRefuted(); val o = closure(s0); for (v in 0 until g.n) if (o[v]) excluded[v] = true; prog("answer=false cand=$s0 (free search)", force = true) }
                        continue
                    }
                    curS = s0; curExt = extTuples(s0).iterator(); curAnyNull = false; curFpPending = true; curNo = 0; curMaxD = 0; curLeaves = 0; curNodesAt.fill(0); candTests0 = testsAt[j]; candNodes0 = recNodes; continue
                }
                finishLevel(); j--
                if (j < 0) return null
                initLevel()
            }
        }
    }

    class ChainOutcome(val total: Double?, val ok: Boolean, val log: String, val gens: List<IntArray> = emptyList())

    // ───────────── SC_RESET (Christos, 2026-10-05): stop the orbit phase at a level, restart the chain with what is known ─────────────
    /** Thrown by [OrbitPhase] in pass 1 at level [level]: [gens] are the verified automorphisms found so far. */
    class ChainReset(val gens: List<IntArray>, val roots: List<Int>, val level: Int) : RuntimeException(null, null, false, false)

    internal val stabCache = HashMap<List<Int>, List<IntArray>>()

    /** Generators of a subgroup of K_(base) (pointwise stabiliser), K = <gens>: per base point a deterministic Schreier sample
     *  u_x * s * u_{s(x)}^-1 over the first 64 orbit points, at most 40 kept. Every element is a product of verified
     *  automorphisms fixing the prefix, so it is sound for orbit closure; it may generate a proper subgroup (efficiency only). */
    internal fun stabiliserSample(gens: List<IntArray>, base: List<Int>): List<IntArray> {
        if (base.isEmpty()) return gens
        stabCache[base]?.let { return it }
        val up = stabiliserSample(gens, base.dropLast(1)); val b = base.last(); val n = gens.firstOrNull()?.size ?: return emptyList()
        val parent = IntArray(n) { -2 }; val via = IntArray(n) { -1 }; parent[b] = -1
        val order = ArrayList<Int>(); val q = ArrayDeque(listOf(b)); order.add(b)
        while (q.isNotEmpty()) { val x = q.removeFirst(); for ((i, s) in up.withIndex()) { val y = s[x]; if (parent[y] == -2) { parent[y] = x; via[y] = i; q.add(y); order.add(y) } } }
        val tr = HashMap<Int, IntArray>()
        fun u(x: Int): IntArray = tr.getOrPut(x) { if (x == b) IntArray(n) { it } else { val pu = u(parent[x]); val gg = up[via[x]]; IntArray(n) { gg[pu[it]] } } }
        val out = ArrayList<IntArray>(); val seen = HashSet<Int>()
        loop@ for (x in order.take(64)) for (s in up) {
            val ux = u(x); val uy = u(s[x]); val inv = IntArray(n); for (v in 0 until n) inv[uy[v]] = v
            val h = IntArray(n) { inv[s[ux[it]]] }
            if ((0 until n).all { h[it] == it }) continue
            check(base.all { h[it] == it }) { "stabiliserSample: element does not fix the base" }
            if (seen.add(h.contentHashCode())) out.add(h)
            if (out.size >= 40) break@loop
        }
        stabCache[base] = out; return out
    }

    /** SC_RESET=adaptive: every pass may stop at the first level whose candidate class is >= SC_RESET_R (default 4) x the known
     *  orbit of its root, right after its first deep refutation; the verified generators seed the next pass. At most SC_RESET_MAX (default 1)
     *  resets; the last pass runs to the end. */
    internal fun runChainAdaptiveReset(g: Graph, col: Array<Content>, maxDepth: Int, minDepth: Int, naive: Boolean, planeRemove: Boolean, tr: (String) -> Unit): ChainOutcome {
        val r = (System.getenv("SC_RESET_R") ?: "4").toDouble(); val maxResets = (System.getenv("SC_RESET_MAX") ?: "1").toInt()
        val edges = HashSet<Long>(); for (u in 0 until g.n) for (v in g.adj[u]) edges.add(u.toLong() * g.n + v)
        fun isAut(p: IntArray) = p.size == g.n && p.toSet().size == g.n && (0 until g.n).all { u -> g.adj[u].all { v -> (p[u].toLong() * g.n + p[v]) in edges } }
        var seeds = emptyList<IntArray>(); val head = StringBuilder(); var solveFrom = 0
        val skip = System.getenv("SC_RESET_SKIP") == "1"
        for (pass in 1..maxResets + 1) {
            val t = System.currentTimeMillis(); stabCache.clear()
            try {
                val res = runChain(g, col, maxDepth, minDepth, naive, planeRemove, tr, seeds = seeds, adaptiveR = if (pass <= maxResets) r else 0.0, solveFrom = solveFrom)
                head.append("   RESET adaptive: pass $pass ran to the end (${"%.1f".format((System.currentTimeMillis() - t) / 1000.0)}s); log of the last pass below\n")
                return ChainOutcome(res.total, res.ok, head.toString() + res.log, res.gens)
            } catch (e: ChainReset) {
                val good = e.gens.filter(::isAut); val rejected = e.gens.size - good.size
                head.append("   RESET adaptive: pass $pass roots=${e.roots} stopped at level ${e.level} after ${"%.1f".format((System.currentTimeMillis() - t) / 1000.0)}s, ${good.size} verified generators" + (if (rejected > 0) " ($rejected REJECTED)" else "") + "\n")
                tr("reset: pass $pass stopped at level ${e.level}, ${good.size} generators")
                seeds = good
                if (skip) solveFrom = maxOf(0, e.roots.size - 2)
            }
        }
        error("unreachable")
    }

    /** SC_RESET=1: pass 1 stops at level SC_RESET_LEVEL (default 1); its generators are re-verified on G and seed pass 2. */
    internal fun runChainWithReset(g: Graph, col: Array<Content>, maxDepth: Int, minDepth: Int, naive: Boolean, planeRemove: Boolean, tr: (String) -> Unit): ChainOutcome {
        if (System.getenv("SC_RESET") == "adaptive") return runChainAdaptiveReset(g, col, maxDepth, minDepth, naive, planeRemove, tr)
        val level = (System.getenv("SC_RESET_LEVEL") ?: "1").toInt()
        val t1 = System.currentTimeMillis()
        val reset = try { return runChain(g, col, maxDepth, minDepth, naive, planeRemove, tr, resetAt = level) } catch (e: ChainReset) { e }
        val s1 = (System.currentTimeMillis() - t1) / 1000.0
        val edges = HashSet<Long>(); for (u in 0 until g.n) for (v in g.adj[u]) edges.add(u.toLong() * g.n + v)
        val good = reset.gens.filter { p -> p.toSet().size == g.n && (0 until g.n).all { u -> g.adj[u].all { v -> (p[u].toLong() * g.n + p[v]) in edges } } }
        tr("reset: pass 1 stopped at level ${reset.level} (roots ${reset.roots}) after ${s1}s, ${good.size}/${reset.gens.size} generators verified")
        stabCache.clear()
        val r2 = runChain(g, col, maxDepth, minDepth, naive, planeRemove, tr, seeds = good,
                          solveFrom = if (System.getenv("SC_RESET_SKIP") == "1") maxOf(0, reset.roots.size - 2) else 0)
        val head = "   RESET: pass 1 roots=${reset.roots} stopped at level ${reset.level} after ${"%.1f".format(s1)}s with ${good.size} verified generators" +
            (if (good.size < reset.gens.size) " (${reset.gens.size - good.size} REJECTED)" else "") + "; pass 2 below\n"
        return ChainOutcome(r2.total, r2.ok, head + r2.log, r2.gens)
    }

    /** Combination (2026-10-02, Christos): a disconnected graph is never handed to the pipeline. Every component -- a
     *  connected graph -- is solved by the chain on its own; the components are grouped by coloured isomorphism (exact test:
     *  the chain on the union of two pieces, which are isomorphic iff a generator maps one onto the other); and
     *  |Aut| = prod over types |Aut(C)|^k * k!. Generators: the first copy's own generators, and for every further copy the
     *  map exchanging it with the first copy. [chi] are the colours every map must preserve. */
    internal fun solveByComponents(g: Graph, chi: Array<Content>, maxDepth: Int, tr: (String) -> Unit): ChainOutcome {
        val sb = StringBuilder(); val comps = componentsOf(g)
        val pieces = comps.map { c -> val (sub, _) = g.induced(c); val sc = Array(c.size) { chi[c[it]] }; Triple(c, sub, pieceColouring(sub, sc)) }
        // 2026-10-29: the key and the union test use the ABSOLUTE colours chi. pieceColouring is compacted per piece
        // (colorRefine1WL numbers classes 0..k-1 in each graph), so its values are not comparable across pieces: every
        // single-vertex piece got colour 0 and differently coloured singletons were merged and swapped (glue W0 of
        // G u G with twin roots: K_{3,3} and latin-3 undercounted, sts-9 ORDER_MISMATCH)
        fun key(i: Int) = pieces[i].let { (c, sub, _) -> "${c.size}/${sub.m}/" + c.map { chi[it].serialize() }.sorted().hashCode() }
        val types = ArrayList<MutableList<Pair<Int, IntArray?>>>()       // per type: (piece index, isomorphism first copy -> piece)
        val byKey = HashMap<String, MutableList<Int>>()                    // key -> indices of types with that key
        var ok = true
        for (i in pieces.indices) {
            var placed = false
            for (t in byKey[key(i)].orEmpty()) {
                val a = pieces[types[t][0].first]; val b = pieces[i]; val na = a.first.size
                val uAdj = Array(na + b.first.size) { v -> if (v < na) a.second.adj[v].copyOf() else IntArray(b.second.adj[v - na].size) { b.second.adj[v - na][it] + na } }
                val u = Graph(uAdj.size, uAdj, Array(uAdj.size) { "$it" })
                val uCol = Array(u.n) { if (it < na) chi[a.first[it]] else chi[b.first[it - na]] }
                val r = runChain(u, uCol, maxDepth, 0, false, false, tr)
                // sub-run logs are kept (renamed BITS lines, so the parsers still read the top-level line only)
                sb.appendLine("   union test (type $t, component $i):"); sb.append(r.log.replace("BITS n=", "subBITS n=").prependIndent("  ")).appendLine()
                // an unfinished isomorphism test must not split one type into two (the k! factor would be lost): give up.
                // 2026-11-03 (paper 3 audit): also when the union run was not complete (undecided query or chi failure)
                if (r.total == null || !r.ok) { sb.appendLine("   combination: isomorphism test of two components not exact within $maxDepth"); return ChainOutcome(null, false, sb.toString()) }
                val swap = r.gens.firstOrNull { p -> p[0] >= na }
                if (swap != null) { types[t].add(i to IntArray(na) { swap[it] - na }); placed = true; break }
            }
            if (!placed) { types.add(mutableListOf(i to null)); byKey.getOrPut(key(i)) { mutableListOf() }.add(types.size - 1) }
        }
        var total = 1.0; val gens = ArrayList<IntArray>()
        for ((t, members) in types.withIndex()) {
            val (c0, sub0, col0) = pieces[members[0].first]
            val r = runChain(sub0, col0, maxDepth, 0, false, false, tr)
            sb.appendLine("   component type $t run:"); sb.append(r.log.replace("BITS n=", "subBITS n=").prependIndent("  ")).appendLine()
            if (r.total == null) { sb.appendLine("   component type $t (${c0.size} vertices): no exact depth within $maxDepth"); return ChainOutcome(null, false, sb.toString()) }
            ok = ok && r.ok
            val k = members.size; var kf = 1.0; for (j in 2..k) kf *= j
            total *= Math.pow(r.total, k.toDouble()) * kf
            sb.appendLine("   component type $t: ${c0.size} vertices, |Aut| = ${"%.6g".format(r.total)}, $k cop${if (k == 1) "y" else "ies"}")
            for (p0 in r.gens) gens.add(IntArray(g.n) { it }.also { p -> for (x in c0.indices) p[c0[x]] = c0[p0[x]] })
            for ((idx, phi) in members.drop(1)) { val ci = pieces[idx].first
                gens.add(IntArray(g.n) { it }.also { p -> for (x in c0.indices) { p[c0[x]] = ci[phi!![x]]; p[ci[phi[x]]] = c0[x] } }) }
        }
        sb.appendLine("   combination: ${comps.size} components, ${types.size} types; |Aut| = prod |Aut(C)|^k k! = ${"%.6g".format(total)}")
        return ChainOutcome(total, ok, sb.toString(), gens)
    }

    /** Playbook S2c (2026-11-23): replaces the series level solve (group + queries) at the depths where level solves run
     *  (k >= solveFrom); same protocol as SeriesSolver.parityIsoBatch. null = the series solver (unchanged behaviour). */
    internal var levelHook: ((Graph, Array<Content>, (Boolean?, IntArray?) -> Array<Content>?, (dialysis.solver.ParityResult) -> Unit) -> dialysis.solver.ParityResult)? = null

    internal fun runChain(g: Graph, col: Array<Content>, maxDepth: Int = 20, minDepth: Int = 0, naive: Boolean = false,
                         planeRemove: Boolean = false, tr: (String) -> Unit = {}, seeds: List<IntArray> = emptyList(), resetAt: Int = -1,
                         adaptiveR: Double = 0.0, solveFrom: Int = 0): ChainOutcome {
        ChainStats.invocations++   // every call of runChain is one invocation (top, reset passes, components, two-sided unions)
        val seedStab: ((List<Int>) -> List<IntArray>)? = if (seeds.isEmpty()) null else { pre -> stabiliserSample(seeds, pre) }
        val solveFromEnv = System.getenv("SC_SOLVE_FROM")?.toIntOrNull() ?: 0
        val satDescent = System.getenv("SC_SAT_DESCENT") == "1"
        val sb = StringBuilder()
        // Plane slice invariant (rootInvariant: cycle types of the net's Latin-square permutations, Aut(G)-
        // invariant, exact orbit partition on 47/47 planes) as an extra fingerprint -- bipartite graphs only, cached per
        // vertex, null when the root's decomposition is not a net (then no filter from it).
        val side0 = g.bipartition()?.first
        // projective planes: frame root rule while it applies (closure-based general position), see frameRoot
        val planeMode = System.getenv("SC_FRAME") != "0" && isProjectivePlane(g)
        // Roots come from peeling G (= dialysis when G is bipartite). 2026-10-02: dialysis of sd(G) also gave no gain on tnn
        // 416/806 (no exact depth within 32 either way: individualisation itself barely splits tnn). 2026-10-01 ablation: taking them from recursive
        // dialysis of sd(G) instead gave the same depth on all 29 instances at equal cost, so that variant was removed.
        val giCache = HashMap<Int, Long?>()
        val globalInv: ((Int) -> Long?)? = if (side0 == null) null else { v -> giCache.getOrPut(v) {
            if (!isNet(g, v)) null else try { rootInvariant(g, v, side0, withSide = false) } catch (e: Exception) { null } } }
        var phase: OrbitPhase? = null; var total = Double.NaN; var ok = false
        var maxTAll = 0
        val roots = mutableListOf<Int>()
        // two-pass group budget per depth: a short one first (a depth that does not work fails fast and we go deeper),
        // the long one only if no depth was exact under the short budget. Roots are deterministic, so both passes agree.
        // 2026-09-30: DETERMINISTIC depth budget. The two passes are budgets of solver WORK (refinement visits plus
        // search / pair-table steps, see SeriesSolver.workBudget), not seconds, so the depth the
        // chain takes is the same on every machine and every run. SC_BUDGET=time restores the old 10 s / 60 s passes.
        val timeBudget = System.getenv("SC_BUDGET") == "time"
        val work1 = System.getenv("SC_WORK1")?.toLongOrNull() ?: DEFAULT_WORK1
        val work2 = System.getenv("SC_WORK2")?.toLongOrNull() ?: DEFAULT_WORK2
        // SC_GROUP_ONLY=1 (2026-10-11, diagnostics): stop at the first depth whose group phase is exact (|Aut(H)| known), with
        // no orbit phase -- measures the exact depth k alone (use with SC_QUERY_MS=1)
        val groupOnly = System.getenv("SC_GROUP_ONLY") == "1"; var groupDone = false
        val chainDeadline = System.getenv("SC_DEADLINE_MS")?.toLongOrNull()?.let { System.currentTimeMillis() + it } ?: 0L
        for ((budgetMs, workBudget) in listOf(10_000L to work1, 60_000L to work2)) {
        if (phase != null || groupDone) break
        roots.clear(); var part = IntArray(g.n) { it }; var generalPos = false
        // remove mode: sibling pieces of the last decomposition of the rest; the next roots are taken one per piece
        // (pp-9-2 minus a vertex = a 91-piece + 9 identical 10-vertex pieces, the pencil lines: recursing into ONE piece
        // gave collinear roots 19..25, one root per piece gives points on different lines = general position)
        var siblings = ArrayDeque<IntArray>()
        sb.appendLine(if (timeBudget) "   group budget ${budgetMs / 1000}s per depth:" else "   group budget ${workBudget} work units per depth:")
        for (k in 0..maxDepth) {
            // SC_DEADLINE_MS (2026-11-23, playbook S1): wall-clock end of the chain phase, checked before each depth; the
            // run then ends as "no exact depth" and the caller hands over (absent: unchanged behaviour)
            if (chainDeadline > 0 && System.currentTimeMillis() > chainDeadline) { sb.appendLine("   chain deadline reached before depth $k"); break }
            tr("depth $k: refine, roots=$roots")
            val c = refined(g, col, roots)
            tr("depth $k: OrbitPhase")
            val ph = OrbitPhase(g, col, roots.toList(), k, globalInv, seedStab, resetAt, adaptiveR, seeds.size)
            tr("depth $k: solve (${c.toSet().size} refined classes)")
            val ts = System.currentTimeMillis()
            // SC_RESET_SKIP (2026-10-05): pass 2 does not attempt level solves below solveFrom (pass 1 showed they stop on the
            // budget); roots are still chosen at every depth. Sound: any exact depth gives |Aut|.
            // SC_SOLVE_FROM=k (2026-10-06): attempt level solves only from depth k on (roots are still chosen at every depth);
            // sound: any exact depth gives |Aut|. Used to test "break the base symmetry with roots, then algebra".
            // SC_SAT_DESCENT=1 (2026-11-08 SAT experiment): no level solve before the discrete depth (H trivial there); the
            // orbit phase then decides every candidate (with SC_SAT=cand: by one SAT query each). Sound: any exact depth.
            val r = if (k < maxOf(solveFrom, solveFromEnv) || (satDescent && c.toSet().size < g.n)) ParityResult().also { it.status = "SKIPPED" }
                    else if (levelHook != null) levelHook!!(g, asContent(c), { a, p -> ph.next(a, p) }, { ph.start(it) })
                    else if (k < minDepth) solver.parityAutFull(g, asContent(c))
                    else if (timeBudget) solver.parityIsoBatch(g, asContent(c), ph::next, deadlineMs = budgetMs, onGroup = { ph.start(it) })
                    else solver.parityIsoBatch(g, asContent(c), { a, p -> ph.tick(solver.work); ph.next(a, p) }, deadlineMs = Long.MAX_VALUE, onGroup = { ph.start(it) }, workBudget = workBudget)
            sb.appendLine("   depth $k: roots=$roots refinedClasses=${c.toSet().size} mu=${c.toList().groupingBy { it }.eachCount().values.maxOrNull() ?: 0} singletons=${c.toList().groupingBy { it }.eachCount().values.count { it == 1 }} ours=${r.status} |Aut(H)|=${r.autOrder} maxT=${r.maxT} maxBase=${r.maxBaseLen} groupWork=${solver.groupWork}${if (planeMode) " closure=${planeClosure(g, roots).count { it }}/${g.n}" else ""} (${"%.1f".format((System.currentTimeMillis() - ts) / 1000.0)}s)")
            tr("depth $k: ${r.status} |Aut(H)|=${r.autOrder} maxT=${r.maxT}")
            maxTAll = maxOf(maxTAll, r.maxT)   // sigma over the level solves of this invocation, abandoned depths included (not the leaf cross sets; a class stopped by the candidate cap is not counted)
            if (groupOnly && r.autOrder != null) { sb.appendLine("   group-only: exact group phase at depth $k"); groupDone = true; break }
            if (enforceB2 && ph.abandoned) { b2Abandons++; sb.appendLine("   depth $k abandoned (B2): a query was undecided or over ${if (timeBudget) "the time" else "$workBudget work units"}") }
            else if (r.status == "EXACT" && r.autOrder != null && k >= minDepth) {
                phase = ph; ok = ph.unknownAt.all { it == 0 } && ph.chiFail == 0
                total = r.autOrder!!; for (jj in 0 until k) total *= ph.orbitSize[jj]
                for (jj in k - 1 downTo 0) sb.appendLine("   orbit of r$jj=${roots[jj]}: ${ph.orbitSize[jj]} of ${ph.candCount[jj]} candidates, ${ph.testsAt[jj]} two-sided queries, ${ph.fpExcluded[jj]} ruled out by fingerprint${if (ph.nodePruned[jj] > 0) ", ${ph.nodePruned[jj]} nodes pruned by invariant" else ""}${if (ph.cutHist[jj].isNotEmpty()) "; refuted candidates by cut depth ${ph.cutHist[jj]}, ${ph.leafRefuted[jj]} needed a leaf query" else ""}${if (ph.unknownAt[jj] > 0) " (${ph.unknownAt[jj]} unresolved)" else ""}")
                if (ph.refStats.any { it.count > 0 } || ph.witStats.any { it.count > 0 })
                    for (jj in k - 1 downTo 0) sb.appendLine("   search r$jj: refutations ${ph.refStats[jj]}; witnesses ${ph.witStats[jj]}")
                    if (System.getenv("SC_STABPRUNE") == "1") sb.appendLine("   stabiliser-orbit pruning (SC_STABPRUNE): ${ph.stabPruned} image nodes skipped")
                    if (System.getenv("SC_LOOKAHEAD") == "1") sb.appendLine("   lookahead (SC_LOOKAHEAD): ${ph.lookPruned} candidates refuted at the candidate node, ${ph.lookRefinements} lookahead refinements")
                if (System.getenv("SC_HIST_FIRST") == "1") sb.appendLine("   histogram-first (SC_HIST_FIRST): ${ph.histRef} candidates refuted")
                ph.notes.take(3).forEach { sb.appendLine("      note: $it") }
                sb.appendLine("   generators known at the end: ${ph.known.size}; two-sided queries in total: ${ph.testsAt.sum()}")
                // 2026-10-29: refutation bits of paper 4 (Hand-over paragraph) on the chain's branch: log2 of the class of each
                // root, + log2 of the series solve's largest admissible image set (maxT), + log2 of the largest tuple search of
                // one candidate (siblings across levels: max, not sum). L = log2 n.
                val lg = { x: Double -> Math.log(maxOf(1.0, x)) / Math.log(2.0) }; val bL = lg(g.n.toDouble())
                val classBits = (0 until k).sumOf { lg(ph.candCount[it].toDouble()) }; val seriesBits = lg(r.maxT.toDouble())
                val tupleBits = (0 until k).maxOfOrNull { lg(ph.maxCandNodes[it].toDouble()) } ?: 0.0; val bits = classBits + seriesBits + tupleBits
                // 2026-10-31 (paper 5): refutation levels of paper 4 = levels j where some colour class of R(chi; r_<j) is not an
                // orbit of H_j. When the run is exact, the known generators fixing r_<j pointwise generate H_j (Schreier-Sims), so
                // their orbits are the H_j-orbits. refBits = paper 4's class term over refutation levels only. Null if not exact.
                val refLevels: List<Int>? = if (!ok) null else (0 until k).filter { jj ->
                    val pre = roots.subList(0, jj); val cl = refined(g, col, pre)
                    val par = IntArray(g.n) { it }
                    fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
                    for (h in ph.known) if (pre.all { h[it] == it }) for (v in 0 until g.n) { val x = find(v); val y = find(h[v]); if (x != y) par[maxOf(x, y)] = minOf(x, y) }
                    val orbOfClass = HashMap<Any, Int>(); var refut = false
                    for (v in 0 until g.n) { val o = find(v); val prev = orbOfClass.putIfAbsent(cl[v], o); if (prev != null && prev != o) { refut = true; break } }
                    refut }
                val refBits = refLevels?.sumOf { lg(ph.candCount[it].toDouble()) }
                val deadAll = sortedMapOf<Int, Int>().also { m -> for (h in ph.deadHist) for ((a, b) in h) m.merge(a, b, Int::plus) }
                sb.appendLine("   DEAD heights ${deadAll} per level ${(k - 1 downTo 0).map { "r$it=${ph.deadHist[it]}" }}")
                sb.appendLine("   REL calls=${relCalls.get()} cpuSec=${"%.1f".format(relNanos.get() / 1e9)}")
                if (System.getenv("SC_NETCLOSE") == "1") sb.appendLine("   NETCLOSE pruned=${NetClosure.pruned.get()}")
                sb.appendLine("   BITS n=${g.n} deadMax=${deadAll.keys.maxOrNull() ?: 0} deadNodes=${deadAll.values.sum()} groupWorkK=${solver.groupWork} maxQueryWork=${ph.maxQueryWork} b2Abandons=$b2Abandons genFrameSwaps=$genFrameSwaps genFrameCapHits=$genFrameCapHits genFrameMaxUsed=$genFrameMaxUsed peelFree=$peelFree L=${"%.3f".format(bL)} k=$k class=${"%.2f".format(classBits)} series=${"%.2f".format(seriesBits)} seriesAll=${"%.2f".format(lg(maxTAll.toDouble()))} invocations=${ChainStats.invocations} unresolved=${ph.unknownAt.sum()} chiFail=${ph.chiFail} refLevels=${refLevels ?: "na"} refClassBits=${refBits?.let { "%.2f".format(it) } ?: "na"} tuple=${"%.2f".format(tupleBits)} total=${"%.2f".format(bits)} perL=${"%.3f".format(bits / bL)} perL2=${"%.3f".format(bits / (bL * bL))} nonOrbit=${"%.2f".format((0 until k).sumOf { lg(1.0 + ph.candCount[it] - ph.orbitSize[it]) })} decided=${"%.2f".format((0 until k).sumOf { lg(1.0 + ph.decidedNeg[it]) })} orbits=${ph.orbitSize.toList()} decidedNeg=${ph.decidedNeg.toList()} maxCandNodes=${ph.maxCandNodes.toList()} classes=${ph.candCount.toList()}" + (if (System.getenv("SC_LUKS_DECIDE") != null) " luksLevels=${ph.luksLevels.toList()} luksFail=${ph.luksFail} luksMs=${ph.luksMs}" else ""))
                break
            }
            if (planeRemove) { while (siblings.isNotEmpty() && siblings.first().any { it in roots }) siblings.removeFirst()
                if (siblings.isNotEmpty()) part = siblings.removeFirst() }
            tr("depth $k: next root")
            // SC_ROOT=peel / peelc (2026-11-07, experimental: Peel's root rule on the component 1-WL): the root is the lowest vertex
            // of the smallest class of 1-WL on G[part], seeded by col (peel) or by the marked refinement c (peelc). A pick that is
            // a singleton of c is fixed already: decompose from it without adding a root and continue in its largest remainder.
            val peelSeed = when (System.getenv("SC_ROOT")) { "peel" -> 1; "peelc" -> 2; else -> 0 }
            if (peelSeed > 0) {
                val csize = HashMap<Long, Int>(); for (x in c) csize.merge(x, 1, Int::plus)
                var guard = 0
                while (part.size > 1 && guard++ < g.n) {
                    val (sp, _) = g.induced(part)
                    val wl = colorRefine1WL(sp, Array(sp.n) { if (peelSeed == 1) col[part[it]] else Content.Num(c[part[it]]) })
                    if (sp.m == sp.n - 1 || wl.isDiscrete()) break
                    val loc = (0 until sp.n).groupBy { wl.color[it] }.values.minWith(compareBy({ it.size }, { it.min() })).min()
                    if (csize.getValue(c[part[loc]]) > 1) { peelPick = part[loc]; break }
                    val d = dialysisPerSpec(sp, loc)
                    part = d.remainderComps.maxByOrNull { it.size }?.let { cc -> IntArray(cc.size) { part[cc[it]] } } ?: break
                    peelFree++
                }
            }
            val nr0 = (when (System.getenv("SC_ROOT")) { "lineframe" -> lineFrameRoot(g, c, roots); "pointframe" -> pointFrameRoot(g, c, roots); "random" -> randomRoot(c); "split" -> splitRoot(g, col, c, part, roots); "gen2" -> genRoot(g, col, c, part, roots, generalPos); "seq" -> System.getenv("SC_ROOT_SEQ")!!.split(",").map { it.trim().toInt() }.getOrNull(roots.size); "peel", "peelc" -> peelPick.also { peelPick = null }
                // SC_ROOT=largest (2026-11-07, experimental): lowest vertex of the largest non-singleton class of c
                "largest" -> { val sz = HashMap<Long, Int>(); for (x in c) sz.merge(x, 1, Int::plus); val mu = sz.values.max()
                    if (mu <= 1) null else (0 until g.n).first { sz.getValue(c[it]) == mu } }
                else -> null })
                ?: (if (planeMode && generalPos && roots.isNotEmpty()) frameRoot(g, c, roots) else null)
                ?: (if (seedStab != null) knownGroupRoot(g, c, seedStab(roots)) else null)
                ?: nextRoot(g, c, part, generalPos)
            val nr1 = (if (planeMode && System.getenv("SC_GENFRAME") == "1") genFrameRoot(g, c, roots, nr0) else nr0)
            val allow = ChainStats.rootAllowed
            val nr = (if (nr1 != null && allow != null && !allow[nr1]) {
                ChainStats.rootReplaced++
                val sz = HashMap<Long, Int>(); for (x in c) sz.merge(x, 1, Int::plus)
                (0 until g.n).filter { allow[it] && sz.getValue(c[it]) > 1 }.minWithOrNull(compareBy({ sz.getValue(c[it]) }, { it }))
            } else nr1) ?: break
            tr("depth $k: root $nr, decompose part of ${part.size}")
            // decomposition from the new root inside the current part: continue in its largest remainder component
            val (sub, _) = g.induced(part); val local = part.indexOf(nr)
            val d = dialysisPerSpec(sub, if (local >= 0) local else 0)
            generalPos = d.remainderComps.isEmpty()
            part = d.remainderComps.maxByOrNull { it.size }?.let { cc -> IntArray(cc.size) { part[cc[it]] } } ?: part
            if (naive) { part = IntArray(g.n) { it }; generalPos = false }
            else if (planeRemove && generalPos) {   // generalPos = the last decomposition had no remainder
                // trick: drop the individualised roots and decompose the REST OF THE WHOLE GRAPH; its remainder pieces become
                // the sibling list (recomputed only when used up), and the next roots are taken one per sibling piece
                val rest = (0 until g.n).filter { it != nr && it !in roots }.toIntArray()
                if (siblings.isEmpty() && rest.isNotEmpty()) {
                    val (sub3, _) = g.induced(rest); val rc3 = Array(sub3.n) { col[rest[it]] }
                    val d3 = dialysisPerSpec(sub3, defaultRootRule(sub3, rc3))
                    val pieces = d3.remainderComps.map { cc -> IntArray(cc.size) { rest[cc[it]] } }.sortedWith(compareBy<IntArray>({ -it.size }, { it.min() }))
                    if (pieces.size >= 2) siblings = ArrayDeque(pieces)
                }
                part = if (rest.isNotEmpty()) rest else part
                generalPos = false
            }
            roots.add(nr)
        }
        }
        return ChainOutcome(if (phase == null) null else total, ok, sb.toString(), phase?.known?.toList() ?: emptyList())
    }
}

/** Run-wide counters for the BITS line (paper 5, Definition of an invocation). */
object ChainStats { @JvmField var invocations = 0
    /** (2026-11-26, class-2 coloured nets) roots only among these vertices (null = any): set by ChainCampaign from
     *  SC_VCOL + SC_ROOT_VCOL. A root outside is replaced by the lowest allowed vertex of the smallest non-singleton class
     *  that contains an allowed vertex. Root choice affects speed only, not soundness. */
    @JvmField var rootAllowed: BooleanArray? = null
    @JvmField var rootReplaced = 0 }
