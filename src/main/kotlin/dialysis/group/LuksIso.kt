package dialysis.group

/**
 * Luks's string isomorphism (Luks 1982; phase L2 of the Luks integration, 2026-10-10, CLOSURE_BOUND_SPEC "Luks
 * machinery"). For a permutation group K on a domain D (GAP right action), a K-invariant window W of D and two strings
 * x, y : D -> Int, [iso] returns the set { g in K*sigma : x(w) = y(w^g) for all w in W } as a coset H*tau, or null when
 * it is empty. With x = y and sigma = id this is the string automorphism group Aut_K^W(x).
 *
 * Recursion: |W| = 1 (W fixed by K): one check. K intransitive on W: chain rule over the orbit of min W and the rest.
 * K transitive on W: a block system on which K acts PRIMITIVELY (refined by repeated minimal block systems); N = kernel
 * of the action on the blocks; K*sigma = union of N*tau_i*sigma over coset representatives tau_i of N; each part is
 * solved with N, which is intransitive on W (the blocks are N-invariant); the non-empty answers H*rho_i combine into
 * <H, rho_i rho_1^-1>*rho_1. For K with composition factors of bounded order the primitive quotients have polynomial
 * order (Babai-Cameron-Palfy), so the branching is polynomial.
 *
 * [maxCosets] guards the branching: a primitive quotient larger than that throws [TooManyCosets] (no silent cut).
 */
class TooManyCosets(val count: Long) : RuntimeException("primitive block action has $count cosets")

class Coset(val group: PermGroup, val rep: IntArray) {
    /** Set when the group was NOT built (edgeSetIso with needGroup = false): its generators and exact order, so the caller
     *  can fold them into one final Schreier-Sims instead of building a large intermediate group (memory, 2026-10-12). */
    var lazyGens: List<IntArray>? = null; var lazyOrder: java.math.BigInteger? = null
}

/** [LuksIso.defaultMaxCalls] exceeded (a budget for measurements; off by default). */
class LuksCallBudget(val calls: Long) : RuntimeException("Luks call budget exceeded after $calls calls")

class LuksIso(private val maxCosets: Long = 100_000, private val kernelBranchMax: Long = System.getenv("LUKS_KERNEL_BRANCH_MAX")?.toLong() ?: 64,
              private val maxCalls: Long = defaultMaxCalls) {
    var calls = 0L; private set
    var maxBranch = 0L; private set
    /** Ablation counters (2026-10-12, FALLBACK_SPEC "do we need Babai"): primitive quotients met in the transitive step.
     *  A quotient on nb >= 5 blocks of order >= nb!/2 is a GIANT (Alt/Sym on the blocks) -- the case Babai's local
     *  certificates are for. giantMaxDegree = largest nb of a giant; maxQuotientDegree = largest nb of any quotient. */
    var giants = 0L; private set
    var giantMaxDegree = 0; private set
    var maxQuotientDegree = 0; private set
    /** LUKS_WREATH=0 turns the full-wreath giant shortcut off (ablation). */
    var wreathOn = dialysis.util.Flags.on("LUKS_WREATH")
    /** Left-action pruning of the block-stabiliser branching (2026-11-25, option, LUKS_LEFTPRUNE=1), see isoTransitiveBody. */
    var leftPruneOn = System.getenv("LUKS_LEFTPRUNE") == "1"
    var leftPruned = 0L; private set
    /** Column split (2026-11-25, ATTACK_R Z3; LUKS_COLSPLIT=0 disables), see [columnSplit]. */
    var colSplitOn = dialysis.util.Flags.on("LUKS_COLSPLIT")
    var colSplitHits = 0L; private set
    private val colSplitMax = System.getenv("LUKS_COLSPLIT_MAX")?.toLongOrNull() ?: 720L
    /** set by [wreathIso]: K acts on the blocks as Sym(nb) */
    private var lastWreathSym = false
    /** LUKS_GIANT_LOG=1 (2026-11-24, per-giant census): one GIANTLOG line per giant quotient met, with the path that
     *  handled it (wreath-full = independent blocks, types + matching; wreath-abelian = GF(2) linear algebra; branch =
     *  Luks branching over the block-system quotient, with the branches tried and solved). */
    private val giantLog = System.getenv("LUKS_GIANT_LOG") == "1"
    private var lastGiantDeg = 0
    private val wreathDiag = System.getenv("LUKS_WREATH_DIAG") != null
    /** LUKS_ABELIAN=0 turns the abelian-kernel extension off. */
    var abelianOn = dialysis.util.Flags.on("LUKS_ABELIAN")
    var abelianHits = 0L; private set
    /** Lemma 6 completion (2026-11-25): pi0 infeasible, another matching found (search) / no matching at all (noIso). */
    var abelianSearchHits = 0L; private set
    var abelianNoIso = 0L; private set
    /** LUKS_ABELIAN_SEARCH=0: an infeasible canonical matching falls back to the branching (old behaviour). */
    var abelianSearchOn = dialysis.util.Flags.on("LUKS_ABELIAN_SEARCH")
    /** Lemma 6 with K^B = Alt(m) (LUKS_ABELIAN_ALT=0 disables; 2026-11-25) */
    var abelianAltOn = dialysis.util.Flags.on("LUKS_ABELIAN_ALT")
    var abelianAltHits = 0L; private set
    /** Lemma 6 over GF(p), p odd (2026-11-25, ATTACK_R Z3; LUKS_ABELIAN_P=0 disables). [abelianPAll] (tests,
     *  LUKS_ABELIAN_P_ALL=1) also sends p = 2 through the GF(p) path, for the cross-check against the GF(2) path. */
    var abelianPOn = dialysis.util.Flags.on("LUKS_ABELIAN_P")
    var abelianPAll = System.getenv("LUKS_ABELIAN_P_ALL") == "1"
    var abelianPHits = 0L; private set
    private var wreathDiagCount = 0
    /** LUKS_GIANT_CLASS=1: classify every giant (split / genuine / loose), see [classifyGiant]. */
    private val giantClassOn = System.getenv("LUKS_GIANT_CLASS") == "1"
    private val giantLogMax = System.getenv("LUKS_GIANT_LOG_MAX")?.toInt() ?: 200
    /** LUKS_GIANT_TSTAR=1 (2026-11-18): for loose non-split giants of degree >= 8, the local-certificate size t*. */
    private val tstarOn = System.getenv("LUKS_GIANT_TSTAR") == "1"
    private val tstarMax = System.getenv("LUKS_GIANT_TSTAR_MAX")?.toInt() ?: 300
    private val tstarK = System.getenv("LUKS_GIANT_TSTAR_K")?.toInt() ?: 8
    private val tstarSamples = System.getenv("LUKS_GIANT_TSTAR_SAMPLES")?.toInt() ?: 20
    private var inTstar = false


    fun iso(k: Coset, w: IntArray, x: IntArray, y: IntArray): Coset? {
        calls++
        if (giantClassOn && (++GiantClassStats.totalCalls and 0xFFFFL) == 0L) GiantClassStats.heartbeat()
        if (calls > maxCalls || (calls and 63L) == 0L && System.currentTimeMillis() > defaultDeadlineMs) throw LuksCallBudget(calls)
        val n = k.group.n; val sigma = k.rep
        if (w.isEmpty()) return k
        // constant strings on W: every element of the coset maps x to y on W, or none does
        run { val c = x[w[0]]; if (w.all { x[it] == c }) return if (w.all { y[sigma[it]] == c }) k else null }
        // optimisation 1 (window restriction): solve on K^W (degree |W|) and lift, unless W is the whole domain
        if (w.size > 1 && w.size < n) return isoRestricted(k, w, x, y)
        if (w.size == 1) {
            val p = w[0]
            return if (x[p] == y[sigma[p]]) k else null
        }
        val gens = k.group.generators
        // all K-orbits on W at once (W is K-invariant)
        val orbitOf = HashMap<Int, Int>(w.size * 2); val orbits = ArrayList<IntArray>()
        for (s0 in w) if (s0 !in orbitOf) {
            val o = ArrayList<Int>(); o.add(s0); orbitOf[s0] = orbits.size; var i = 0
            while (i < o.size) { val p = o[i++]; for (g in gens) { val q = g[p]; if (q !in orbitOf) { orbitOf[q] = orbits.size; o.add(q) } } }
            orbits.add(o.toIntArray())
        }
        if (orbits.size > 1) {
            // fixed points of K: one check each, no recursion
            for (o in orbits) if (o.size == 1 && x[o[0]] != y[sigma[o[0]]]) return null
            // chain rule over the non-trivial K-orbits: each stays invariant under the shrinking coset group
            var cur: Coset = k
            for (o in orbits.filter { it.size > 1 }.sortedBy { it.size }) cur = iso(cur, o, x, y) ?: return null
            return cur
        }
        val orb = orbits[0]
        // transitive on W: block system with primitive action on the blocks
        val diag = w.size >= 1000 && System.getenv("LUKS_DIAG") != null; val t0 = System.currentTimeMillis()
        val blockOf = blockSystemByRule(k.group, w)
        val nb = blockOf.values.max() + 1
        if (diag) System.err.println("  [iso] |W|=${w.size} blocks=$nb (${System.currentTimeMillis() - t0} ms)")
        val gc = if (giantClassOn && !inTstar && nb >= 5) classifyGiant(k.group, blockOf, nb) else null
        if (gc != null) {   // genuine = the automorphisms of the string induce >= Alt on the blocks (x == y: Aut_H(x))
            val res = isoTransitiveBody(k, w, x, y, blockOf, nb)
            val genuine = if (res == null) "noiso" else {
                val img = PermGroup.of(nb, res.group.actionOnBlocks(blockOf)).order
                if (img >= halfFactorial(nb)) "genuine" else "loose" }
            val isSplitT = gc.contains("split=true")
            val tstarCtrl = System.getenv("LUKS_GIANT_TSTAR_CTRL") == "1" && genuine == "genuine"   // control: genuine giants should be full
            if (tstarOn && !inTstar && (tstarCtrl || genuine == "loose" && !isSplitT) && nb >= 8 &&
                (GiantClassStats.tstarRuns < tstarMax || nb > GiantClassStats.m1Value)) {
                inTstar = true
                val ts = try { tstar(k.group, blockOf, nb, w, x) } finally { inTstar = false }
                GiantClassStats.recordTstar(nb, ts)
                if (GiantClassStats.tstarRuns <= 50 || nb > GiantClassStats.m1Value) System.err.println("TSTAR ${if (tstarCtrl) "CONTROL-genuine " else ""}deg=$nb t*=${if (ts < 0) ">" + tstarK else ts.toString()} $gc")
            }
            val isSplit = isSplitT
            // covered: (A) and a kernel that the diagonal lemma (diag) or linear algebra (abelian code kernel) resolves
            val coveredDiag = gc.contains("inducedEqKd=true") && gc.contains("diag=true")
            val covered = coveredDiag || (gc.contains("inducedEqKd=true") && gc.contains("Kab=true"))
            if (!isSplit && genuine != "genuine" && nb > GiantClassStats.m1Value && !coveredDiag && covered) GiantClassStats.abelianCovered++
            val line = "$gc $genuine |W|=${w.size} log2H=${k.group.order.bitLength() - 1}"
            val viol = GiantClassStats.record(nb, isSplit, genuine, covered)
            if (viol == 2 && GiantClassStats.revLogged++ < 5000) System.err.println("GIANTVIOL REVISED $line")
            else if (viol == 1 && GiantClassStats.origLogged++ < 300) System.err.println("GIANTVIOL ORIGINAL-ONLY $line")
            if (GiantClassStats.events <= giantLogMax || (!isSplit && genuine == "loose" && GiantClassStats.nonSplitLogged++ < 3000))
                System.err.println("GIANTCLASS $line")
            return res
        }
        return isoTransitiveBody(k, w, x, y, blockOf, nb)
    }

    /**
     * Local-certificate size (Babai's test sets, measured): the smallest k in 5..LUKS_GIANT_TSTAR_K for which a sampled
     * k-set T of blocks is NOT full, i.e. some 3-cycle on T is induced by no element of H that preserves the string x on
     * the blocks of T (elements mapping T to itself as the 3-cycle: the coset Hfix(T) h_sigma, Hfix = block-pointwise
     * stabiliser of T). Returns -1 if every sampled set up to the cap is full. Logging only.
     */
    private fun tstar(g: PermGroup, blockOf: Map<Int, Int>, nb: Int, w: IntArray, x: IntArray): Int {
        val n = g.n
        val rep = IntArray(nb) { -1 }; for ((p, b) in blockOf) if (rep[b] < 0) rep[b] = p
        val ext = g.generators.map { h -> IntArray(n + nb) { i -> if (i < n) h[i] else n + blockOf.getValue(h[rep[i - n]]) } }
        val blocks = Array(nb) { ArrayList<Int>() }; for ((p, b) in blockOf) blocks[b].add(p)
        val rnd = java.util.Random(31L * nb + w.size)
        for (k in 5..minOf(tstarK, nb - 1)) {
            repeat(tstarSamples) {
                val t = (0 until nb).shuffled(rnd).take(k)
                val eg = PermGroup.ofOrder(n + nb, ext, g.order, IntArray(k) { n + t[it] })
                val lvT = eg.levels.takeWhile { it.point >= n && (it.point - n) in t }.size
                val fix = PermGroup.ofOrder(n, eg.stabiliserGens(lvT).map { it.copyOf(n) }, g.order.divide(
                    eg.levels.take(lvT).fold(java.math.BigInteger.ONE) { a, l -> a.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong())) }))
                val wT = t.flatMap { blocks[it] }.sorted().toIntArray()
                var full = true
                for (i in 2 until k) {
                    // sigma = 3-cycle (t0 t1 ti) on block points; lift to h with h(n + t_j) = n + sigma(t_j) for all j
                    val target = IntArray(k) { j -> when (j) { 0 -> t[1]; 1 -> t[i]; i -> t[0]; else -> t[j] } }
                    var h: IntArray? = Perms.id(n + nb)
                    for ((li, lev) in eg.levels.withIndex()) {
                        if (li >= lvT) break
                        val j = t.indexOf(lev.point - n); val hh = h!!
                        val beta = Perms.inv(hh)[n + target[j]]
                        if (!lev.inOrbit(beta)) { h = null; break }
                        h = Perms.mul(lev.rep(beta), hh)
                    }
                    val hf = h ?: run { full = false; null } ?: break
                    if ((0 until k).any { j -> hf[n + t[j]] != n + target[j] }) { full = false; break }
                    if (iso(Coset(fix, hf.copyOf(n)), wT, x, x) == null) { full = false; break }
                }
                if (!full) return k
            }
        }
        return -1
    }

    /** Question G2* instrumentation (LUKS_GIANT_CLASS=1, 2026-11-17): for a quotient on nb >= 5 blocks of order >= nb!/2,
     *  "deg=nb log2K=.. log2prodKd=.. split=..": split iff |K| = prod_d |K_d| (K_d = K restricted to block d) and the setwise
     *  stabiliser of one block induces K_d on it (one block suffices: the quotient is transitive). null if not a giant.
     *  Logging only: the caller's computation is unchanged. */
    private fun classifyGiant(g: PermGroup, blockOf: Map<Int, Int>, nb: Int): String? {
        val n = g.n
        if (nb == blockOf.size) {   // singleton blocks: K = 1, split trivially; the quotient is g itself on the points
            if (g.order < halfFactorial(nb)) return cameron(g.order, nb)
            return "deg=$nb blocksize=1 log2K=0 log2prodKd=0 inducedEqKd=true split=true"
        }
        val rep = IntArray(nb) { -1 }; for ((p, b) in blockOf) if (rep[b] < 0) rep[b] = p
        val ext = g.generators.map { h -> IntArray(n + nb) { i -> if (i < n) h[i] else n + blockOf.getValue(h[rep[i - n]]) } }
        val eg = PermGroup.ofOrder(n + nb, ext, g.order, IntArray(nb) { n + it })
        val lv = eg.levels.takeWhile { it.point >= n }
        val qOrder = lv.fold(java.math.BigInteger.ONE) { acc, l -> acc.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong())) }
        if (qOrder < halfFactorial(nb)) return null
        val kOrder = g.order.divide(qOrder)
        val kGens = eg.stabiliserGens(lv.size).map { it.copyOf(n) }
        val blocks = Array(nb) { ArrayList<Int>() }; for ((p, b) in blockOf) blocks[b].add(p)
        var prod = java.math.BigInteger.ONE
        val kd = Array(nb) { java.math.BigInteger.ONE }
        for (b in 0 until nb) { val on = blocks[b].sorted().toIntArray()
            kd[b] = if (kGens.isEmpty()) java.math.BigInteger.ONE else PermGroup.of(on.size, kGens.map { h -> val pos = HashMap<Int, Int>(); on.forEachIndexed { i, p -> pos[p] = i }; IntArray(on.size) { pos.getValue(h[on[it]]) } }.filter { !Perms.isId(it) }).order
            prod = prod.multiply(kd[b]) }
        // setwise stabiliser of the first base block d0 (level 0 point n + d0), restricted to d0
        val d0 = if (lv.isNotEmpty()) lv[0].point - n else 0
        val stabGens = if (lv.isNotEmpty()) eg.stabiliserGens(1).map { it.copyOf(n) } else g.generators
        val on0 = blocks[d0].sorted().toIntArray(); val pos0 = HashMap<Int, Int>(); on0.forEachIndexed { i, p -> pos0[p] = i }
        val induced = PermGroup.of(on0.size, stabGens.map { h -> IntArray(on0.size) { pos0.getValue(h[on0[it]]) } }.filter { !Perms.isId(it) }).order
        val split = kOrder == prod && induced == kd[d0]
        val diag = kOrder == kd[d0]   // (Diag): restriction K -> K_d0 injective (|K_d0| <= |K| always)
        // kernel type for the F-gap reading (2026-11-17): abelian K = an F_p-linear code inside prod K_d (CHH); else the
        // abelian part is the derived quotient: kAbIdx = [K : K'] (K' generated by commutators of the generators' normal closure)
        // K abelian iff its generators commute pairwise; no reduction needed (2026-11-22: reduceGenerators on ~700 kernel
        // generators over 1368 points did not finish in an hour on parz-Z4-K4-m400), early exit on the first non-commuting pair
        val kNt = kGens.filter { !Perms.isId(it) }
        val kAb = kNt.indices.all { i -> (i + 1 until kNt.size).all { j -> Perms.mul(kNt[i], kNt[j]).contentEquals(Perms.mul(kNt[j], kNt[i])) } }
        return "deg=$nb blocksize=${on0.size} log2K=${kOrder.bitLength() - 1} log2prodKd=${prod.bitLength() - 1} inducedEqKd=${induced == kd[d0]} split=$split K=$kOrder Kd=${kd[d0]} diag=$diag Kab=$kAb"
    }

    /** Attack A4 (2026-11-22): a primitive window of degree nb that is not a giant but carries Sym(u) or Alt(u) acting on
     *  t-sets (nb = C(u, t), 2 <= t <= nb/2, |g| = u! or u!/2) is a Cameron group of Johnson type; Babai's Reduce-to-Johnson
     *  hands a giant of degree u to the Luks step, and (D_G) counts it. Recognised by degree and order only (diagnostic);
     *  reported as deg=u with inducedEqKd=false ((A) fails: the block stabiliser of Johnson acts on the rest). null otherwise. */
    private fun cameron(order: java.math.BigInteger, nb: Int): String? {
        var u = 4
        while (true) {
            u++
            var c = java.math.BigInteger.ONE; var t = 0
            val maxT = u / 2
            var found = -1
            for (tt in 1..maxT) { c = c.multiply(java.math.BigInteger.valueOf((u - tt + 1).toLong())).divide(java.math.BigInteger.valueOf(tt.toLong()))
                if (tt >= 2 && c == java.math.BigInteger.valueOf(nb.toLong())) { found = tt; break }
                if (c > java.math.BigInteger.valueOf(nb.toLong())) break }
            if (found > 0) {
                var f = java.math.BigInteger.ONE; for (i in 2..u) f = f.multiply(java.math.BigInteger.valueOf(i.toLong()))
                if (order == f || order.shiftLeft(1) == f)
                    return "deg=$u blocksize=J$found log2K=0 log2prodKd=0 inducedEqKd=false split=false K=1 Kd=1 diag=false Kab=true cameron=true windowDeg=$nb"
            }
            if (u.toLong() * (u - 1) / 2 > nb) return null
        }
    }

    /** STAR_CLASSIFY_ONLY (2026-11-21, attack A1 on Question G2*): the GROUP-ONLY part of Luks's recursion on the group
     *  [g] acting on the points [pts] (original ids; g's domain is 0..pts.size-1). It follows the same steps as Luks:
     *  orbits; a primitive block system on a transitive window; [classifyGiant] on the quotient; then the kernel (pointwise
     *  stabiliser of the blocks, from a stabiliser chain with the block points first, never by coset enumeration),
     *  restricted to each block. It does not branch over strings, so it costs a polynomial number of Schreier-Sims runs.
     *  Every giant of a quotient in this descent is reported as (kernelDepth, classification, blocks as original ids,
     *  group on the window). kernelDepth 0 = before any kernel step: the windows are orbits of g, so any subgroup of g
     *  (e.g. Aut(G, chi) restricted) preserves them and their blocks. Giants that Luks meets only in string stabilisers
     *  deeper down are NOT seen. */
    fun classifyDescent(g: PermGroup, pts: IntArray, kernelDepth: Int = 0, budget: IntArray = intArrayOf(100_000),
                        report: (Int, String, List<IntArray>, PermGroup) -> Unit) {
        if (budget[0]-- <= 0 || pts.size <= 1 || g.order == java.math.BigInteger.ONE) return
        val m = pts.size
        val orb = Perms.orbits(m, g.generators)
        val byOrb = (0 until m).groupBy { orb[it] }.values.filter { it.size > 1 }
        if (byOrb.size != 1 || byOrb[0].size != m) {   // intransitive: restrict to each orbit
            for (o in byOrb) {
                val loc = IntArray(m) { -1 }; o.forEachIndexed { i, p -> loc[p] = i }
                val gens = g.generators.map { h -> IntArray(o.size) { loc[h[o[it]]] } }.filter { !Perms.isId(it) }
                if (gens.isEmpty()) continue
                classifyDescent(PermGroup.of(o.size, PermGroup.reduceGenerators(o.size, gens)), IntArray(o.size) { pts[o[it]] }, kernelDepth, budget, report)
            }
            return
        }
        val all = IntArray(m) { it }
        val blockOf = blockSystemByRule(g, all)
        val nb = blockOf.values.max() + 1
        val blocks = Array(nb) { ArrayList<Int>() }; for ((p, b) in blockOf) blocks[b].add(p)
        if (nb >= 5) classifyGiant(g, blockOf, nb)?.let { gc -> report(kernelDepth, gc, blocks.map { b -> IntArray(b.size) { pts[b[it]] } }, g) }
        if (nb == m) return   // primitive on the points: the kernel of the action on points is trivial
        val rep = IntArray(nb) { -1 }; for ((p, b) in blockOf) if (rep[b] < 0) rep[b] = p
        val ext = g.generators.map { h -> IntArray(m + nb) { i -> if (i < m) h[i] else m + blockOf.getValue(h[rep[i - m]]) } }
        val eg = PermGroup.ofOrder(m + nb, ext, g.order, IntArray(nb) { m + it })
        val lv = eg.levels.takeWhile { it.point >= m }
        val qOrder = lv.fold(java.math.BigInteger.ONE) { acc, l -> acc.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong())) }
        val kOrder = g.order.divide(qOrder)
        if (kOrder == java.math.BigInteger.ONE) return
        val kGens = eg.stabiliserGens(lv.size).map { it.copyOf(m) }.filter { !Perms.isId(it) }
        if (kGens.isEmpty()) return
        val kernel = PermGroup.ofOrder(m, kGens, kOrder)
        for (b in blocks) {
            val loc = IntArray(m) { -1 }; b.forEachIndexed { i, p -> loc[p] = i }
            val gens = kernel.generators.map { h -> IntArray(b.size) { loc[h[b[it]]] } }.filter { !Perms.isId(it) }
            if (gens.isEmpty()) continue
            classifyDescent(PermGroup.of(b.size, PermGroup.reduceGenerators(b.size, gens)), IntArray(b.size) { pts[b[it]] }, kernelDepth + 1, budget, report)
        }
    }

    private fun halfFactorial(nb: Int): java.math.BigInteger {
        var h = java.math.BigInteger.ONE; for (i in 3..nb) h = h.multiply(java.math.BigInteger.valueOf(i.toLong())); return h }

    private fun isoTransitiveBody(k: Coset, w: IntArray, x: IntArray, y: IntArray, blockOf: Map<Int, Int>, nb: Int): Coset? {
        val n = k.group.n; val sigma = k.rep; val diag = w.size >= 1000 && System.getenv("LUKS_DIAG") != null; val t0 = System.currentTimeMillis()
        lastWreathSym = false
        if (nb >= 5 && wreathOn) wreathIso(k, x, y, blockOf, nb)?.let { return it.c }
        if (nb >= 5 && colSplitOn && lastWreathSym) columnSplit(k.group, w, blockOf, nb)?.let { (w0, reps) ->
            // Column split: W0 normal in K of small index, K sigma = U_tau W0 tau sigma; each coset solved recursively
            // (W0 fixes every column class, so the recursion runs the chain rule over the classes). Same union as the
            // normal-kernel branching: the parts are cosets of the one group Aut_{W0}(x).
            colSplitHits++
            val parts = reps.mapNotNull { tau -> iso(Coset(w0, Perms.mul(tau, sigma)), w, x, y) }
            if (giantLog) System.err.println("GIANTLOG column deg=$nb |W|=${w.size} index=${reps.size} solved=${parts.size}")
            if (parts.isEmpty()) return null
            val r1 = parts[0].rep; val r1inv = Perms.inv(r1)
            val newGens = ArrayList<IntArray>(parts[0].group.generators)
            for (c in parts.drop(1)) newGens.add(Perms.mul(c.rep, r1inv))
            val target = parts[0].group.order.multiply(java.math.BigInteger.valueOf(parts.size.toLong()))
            return Coset(PermGroup.ofOrder(n, newGens, target).withFewGenerators(), r1)
        }
        lastGiantDeg = 0
        val (kernel, reps) = kernelAndReps(k.group, w, blockOf, nb)
        val gDeg = lastGiantDeg; val gNormal = lastRepsNormal
        if (diag) System.err.println("  [iso] kernel |N|=${kernel.order} cosets=${reps.size} (${System.currentTimeMillis() - t0} ms)")
        if (reps.size > maxBranch) maxBranch = reps.size.toLong()
        TransStats.record(w.size, nb, reps.size)
        val parts = ArrayList<Coset>()
        // automorphism pruning (LUKS_AUTPRUNE, default on, 2026-11-23): an element g of coset N tau sigma solves the
        // problem iff x[p] = y[g(p)] on W. If g1, g2 both solve it, a = g2^-1 o g1 lies in K and preserves x, and then
        // g o a solves it iff g does; g o a lies in N (tau o a) sigma (N normal in K). So the branches tau and tau o a
        // have the same verdict (and solution sets in bijection): a solved branch decides its orbit under the found
        // automorphisms acting on the right. Orbits are computed on block permutations (the reps are one per N-coset).
        // The order stays exact: |H| * (number of successful branches); pruned successes add no generators (they are
        // products of found ones).
        // only with the normal kernel: for the block-stabiliser branching (cosets S tau, S not normal) the branch of
        // a o g is not a function of the branch of g (2026-11-24: the function-step test found the order undercounted)
        val autPrune = autPruneOn && lastRepsNormal && reps.size > 2
        val leftPrune = leftPruneOn && !lastRepsNormal && reps.size > 2 && lastStabBlock >= 0
        var successes = 0
        if (leftPrune) {
            // Left-action pruning (2026-11-25, option). Branch i is the set { sigma o tau_i o h : h in H }, H = Stab_K(B0),
            // so every element of it maps B0 onto the same set S_i = sigma(tau_i(B0)); the S_i are pairwise disjoint (images
            // of a block). If a' preserves y and lies in sigma K sigma^-1, then g solves iff a' o g solves, and a' o g lies
            // in the branch with S = a'(S_i): branches in one orbit of such a' share their verdict. Such a' are
            // r1 o a o r1^-1 (r1 the first solution, a in the first branch's group) and g_j o r1^-1 (g_j a later solution).
            // Order: |H_sol| * (number of successful branches) as before; the explicit generators generate the group whose
            // orbit gives the pruned successes, so the target order is that of the generated group.
            val b0pts = blockOf.filter { it.value == lastStabBlock }.keys.toIntArray()
            val sets = reps.map { tau -> val e = Perms.mul(tau, sigma); b0pts.map { e[it] }.toIntArray() }
            val keyOf = HashMap<Int, Int>(reps.size * 2); for ((i, st) in sets.withIndex()) keyOf[st.min()] = i
            val status = IntArray(reps.size); val yAuts = ArrayList<IntArray>()
            fun propagate() {
                val q = ArrayDeque<Int>(); for (i in reps.indices) if (status[i] != 0) q.add(i)
                while (q.isNotEmpty()) { val i = q.removeFirst()
                    for (a in yAuts) { val j = keyOf[sets[i].minOf { a[it] }] ?: continue
                        if (status[j] == 0) { status[j] = status[i]; q.add(j) } } }
            }
            var r1: IntArray? = null; var r1inv: IntArray? = null; var tried = 0
            for (i in reps.indices) {
                if (status[i] != 0) continue
                tried++
                val c = iso(Coset(kernel, Perms.mul(reps[i], sigma)), w, x, y)
                if (c == null) { status[i] = 2; propagate(); continue }
                status[i] = 1; parts.add(c)
                if (r1 == null) { r1 = c.rep; val ri = Perms.inv(c.rep); r1inv = ri
                    for (a in c.group.generators) yAuts.add(Perms.mul(Perms.mul(ri, a), c.rep)) }   // r1 o a o r1^-1
                else yAuts.add(Perms.mul(r1inv!!, c.rep))                                           // g_j o r1^-1
                propagate()
            }
            successes = status.count { it == 1 }; leftPruned += reps.size - tried
            if (giantLog && gDeg > 0) System.err.println("GIANTLOG branch deg=$gDeg |W|=${w.size} reps=${reps.size} by=blockstab-left solved=$successes tried=$tried")
        } else if (!autPrune) {
            for (tau in reps) { val c = iso(Coset(kernel, Perms.mul(tau, sigma)), w, x, y) ?: continue; parts.add(c) }
            successes = parts.size
            if (giantLog && gDeg > 0) System.err.println("GIANTLOG branch deg=$gDeg |W|=${w.size} reps=${reps.size} by=${if (gNormal) "kernel" else "blockstab"} solved=$successes pruned=0")
        } else {
            val bRep = IntArray(nb) { -1 }; for ((pt, b) in blockOf) if (bRep[b] < 0) bRep[b] = pt
            fun bperm(g: IntArray) = List(nb) { b -> blockOf.getValue(g[bRep[b]]) }
            val idxOf = HashMap<List<Int>, Int>(reps.size * 2); val bp = reps.map { bperm(it) }
            for ((i, q) in bp.withIndex()) idxOf[q] = i
            val status = IntArray(reps.size)            // 0 unknown, 1 success, 2 failure
            val autBlock = ArrayList<List<Int>>()
            fun propagate() {
                // closure of the decided reps under right multiplication by the found automorphisms (on blocks)
                var changed = true
                while (changed) { changed = false
                    for (i in reps.indices) if (status[i] != 0) for (a in autBlock) {
                        val q = bp[i]; val img = List(nb) { b -> q[a[b]] }      // tau o a on blocks: b -> tau(a(b))
                        val j = idxOf[img] ?: continue
                        if (status[j] == 0) { status[j] = status[i]; changed = true }
                    } }
            }
            var r1: IntArray? = null
            for (i in reps.indices) {
                if (status[i] != 0) continue
                val c = iso(Coset(kernel, Perms.mul(reps[i], sigma)), w, x, y)
                if (c == null) { status[i] = 2; propagate(); continue }
                status[i] = 1; parts.add(c)
                val g1 = r1
                if (g1 == null) r1 = c.rep
                else { val a = Perms.mul(g1, Perms.inv(c.rep)); autBlock.add(bperm(a)); propagate() }   // a = g2^-1 o g1
            }
            successes = status.count { it == 1 }
            if (giantLog && gDeg > 0) System.err.println("GIANTLOG branch deg=$gDeg |W|=${w.size} reps=${reps.size} by=${if (gNormal) "kernel" else "blockstab"} solved=$successes tried=${parts.size + status.count { it == 2 }}")
            TransStats.pruned(reps.size - parts.size - status.count { it == 2 } + status.count { it == 2 }, reps.size)
        }
        if (parts.isEmpty()) return null
        val r1 = parts[0].rep; val r1inv = Perms.inv(r1)
        val newGens = ArrayList<IntArray>(parts[0].group.generators)
        for (c in parts.drop(1)) newGens.add(Perms.mul(c.rep, r1inv))
        // the parts are disjoint cosets H*rho_i of the same H = Aut_N^W, so |A| = |H| * #successes: exact randomised build
        val target = parts[0].group.order.multiply(java.math.BigInteger.valueOf(successes.toLong()))
        return Coset(PermGroup.ofOrder(n, newGens, target).withFewGenerators(), r1)
    }

    /**
     * The same answer computed on the restriction K^W: with y'(u) = y(u^sigma) the condition for g = k sigma is
     * x(w) = y'(w^k), which depends only on k|W. Solve on K^W (local indices 0..|W|-1), then lift: K is rebuilt once
     * (known order |K|) with a base starting at a base of K^W, an element of K^W lifts by sifting along those levels,
     * and the kernel of K -> K^W is the stabiliser of those base points. Exact group sizes throughout (ofOrder).
     */
    private fun isoRestricted(k: Coset, w: IntArray, x: IntArray, y: IntArray): Coset? {
        val m = w.size; val sigma = k.rep
        val wc = WindowChain.of(k.group, w)
        val xW = IntArray(m) { x[w[it]] }; val yW = IntArray(m) { y[sigma[w[it]]] }
        val rw = iso(Coset(wc.kw, Perms.id(m)), IntArray(m) { it }, xW, yW) ?: return null
        val c = wc.liftCoset(rw.group, rw.rep)
        return Coset(c.group, Perms.mul(c.rep, sigma))
    }

    /** Block id per point of the transitive window [w] (= the domain of [g] here), with K acting primitively on the
     *  blocks (singletons if K is primitive on [w]). Repeated minimal coarsenings, computed on W directly: the smallest
     *  block containing B(alpha) u {beta} (union-find closure under the generators) over beta outside B(alpha); one beta
     *  per orbit of the point stabiliser K_alpha suffices (h in K_alpha maps that block to the one for beta^h). */
    private fun primitiveBlockSystem(g: PermGroup, w: IntArray): Map<Int, Int> {
        val n = g.n
        val pos = IntArray(n) { -1 }; for (i in w.indices) pos[w[i]] = i
        val alphaPt = if (g.levels.isNotEmpty() && pos[g.levels[0].point] >= 0) g.levels[0].point else w[0]
        val stabGens = if (alphaPt == g.levels.firstOrNull()?.point) g.stabiliserGens(1) else g.generators.filter { it[alphaPt] == alphaPt }
        val sOrb = Perms.orbits(n, stabGens)
        val reps = ArrayList<Int>(); run { val seen = HashSet<Int>(); for (x in w) if (x != alphaPt && seen.add(sOrb[x])) reps.add(x) }
        val gens = g.generators; val m = w.size; val a = pos[alphaPt]
        var block = IntArray(m) { it }   // block id per local point
        if (m >= 1000 && System.getenv("LUKS_DIAG") != null) System.err.println("  [blocks] m=$m gens=${gens.size} stabGens=${stabGens.size} reps=${reps.size} |K|=${g.order}")
        while (true) {
            val inB = (0 until m).filter { block[it] == block[a] }
            var best: IntArray? = null; var bestSize = Int.MAX_VALUE
            for (bp in reps) {
                val b0 = pos[bp]; if (block[b0] == block[a]) continue
                val par = IntArray(m) { it }
                fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
                val queue = ArrayDeque<Long>()   // pairs packed as x * m + y
                fun union(x: Int, y: Int) { val rx = find(x); val ry = find(y); if (rx != ry) { par[maxOf(rx, ry)] = minOf(rx, ry); queue.add(rx.toLong() * m + ry) } }
                for (i in inB) union(a, i)   // B(alpha); closure makes the result a union of current blocks
                union(a, b0)
                while (queue.isNotEmpty()) {
                    val pr = queue.removeFirst(); val x = (pr / m).toInt(); val y = (pr % m).toInt()
                    for (h in gens) union(pos[h[w[x]]], pos[h[w[y]]])
                }
                val ra = find(a); val size = (0 until m).count { find(it) == ra }
                if (size < m && size < bestSize) { bestSize = size; best = IntArray(m) { find(it) } }
            }
            if (m >= 1000 && System.getenv("LUKS_DIAG") != null) System.err.println("  [blocks] iter: |B(alpha)|=${inB.size} -> best=$bestSize")
            val nb = best ?: return w.withIndex().associate { (i, p) -> p to block[i] }
            val ids = HashMap<Int, Int>(); block = IntArray(m) { ids.getOrPut(nb[it]) { ids.size } }
        }
    }

    /**
     * Block-system rule (B) (2026-11-23, playbook I2; notes/playbook/PLAYBOOK_SPEC.md, notes/johnson_gadgets/G2_REVISED.md):
     * LUKS_BLOCK_RULE=nongiant: among the maximal block systems of the transitive window, take one whose quotient is NOT a
     * giant (smallest number of blocks), so that a giant is met inside the kernel, where it is split in the coupled-kernel
     * constructions (diagonal lemma, rows corollary); if every maximal system has a giant quotient, or the enumeration
     * exceeds its cap, the finest maximal system as before. Any maximal block system gives a valid Luks step, so the rule
     * changes cost, never correctness. LUKS_BLOCK_DIAG=1 logs the candidates.
     */
    private val blockRule = System.getenv("LUKS_BLOCK_RULE") ?: "finest"
    private val blockCap = System.getenv("LUKS_BLOCK_CAP")?.toInt() ?: 64
    private val blockWorkMax = System.getenv("LUKS_BLOCK_WORK")?.toLongOrNull() ?: 50_000_000L
    private val blockClosures = System.getenv("LUKS_BLOCK_CLOSURES")?.toIntOrNull() ?: 8
    private object BlockWorkExceeded : RuntimeException("block-system enumeration over its work budget") { private fun readResolve(): Any = BlockWorkExceeded }
    private fun blockSystemByRule(g: PermGroup, w: IntArray): Map<Int, Int> {
        val finest = primitiveBlockSystem(g, w)
        if (blockRule != "nongiant" || w.size < 4) return finest
        val systems = (try { maximalBlockSystems(g, w) } catch (e: BlockWorkExceeded) { null }) ?: return finest
        if (systems.size <= 1) return finest
        val cand = systems.map { sys ->
            val nb = sys.values.max() + 1
            val rep = IntArray(nb) { -1 }; for ((p, b) in sys) if (rep[b] < 0) rep[b] = p
            val q = g.generators.map { h -> IntArray(nb) { b -> sys.getValue(h[rep[b]]) } }.filter { !Perms.isId(it) }
            Triple(sys, nb, looksGiant(q, nb))
        }
        if (System.getenv("LUKS_BLOCK_DIAG") == "1") System.err.println("  [blockrule] m=${w.size} maximal systems: " + cand.joinToString { "${it.second} blocks${if (it.third) " (giant)" else ""}" })
        return cand.filter { !it.third }.minByOrNull { it.second }?.first ?: finest
    }

    /** All maximal block systems of g on the transitive window w (point -> block id), or null if more than [blockCap]
     *  blocks through alpha are met. Blocks through alpha are unions of orbits of the stabiliser of alpha; breadth-first
     *  from {alpha}, each step joins one more stabiliser orbit and closes under g. */
    private fun maximalBlockSystems(g: PermGroup, w: IntArray): List<Map<Int, Int>>? {
        val n = g.n; val m = w.size
        val pos = IntArray(n) { -1 }; for (i in w.indices) pos[w[i]] = i
        val alphaPt = if (g.levels.isNotEmpty() && pos[g.levels[0].point] >= 0) g.levels[0].point else w[0]
        val stabGens = if (alphaPt == g.levels.firstOrNull()?.point) g.stabiliserGens(1) else g.generators.filter { it[alphaPt] == alphaPt }
        val sOrb = Perms.orbits(n, stabGens)
        val reps = ArrayList<Int>(); run { val seen = HashSet<Int>(); for (x in w) if (x != alphaPt && seen.add(sOrb[x])) reps.add(pos[x]) }
        val gens = g.generators; val a = pos[alphaPt]
        var work = 0L   // generator applications; over the cap: null (the finest system, 2026-11-24 parz-m110)
        // per call: about LUKS_BLOCK_CLOSURES closures (one closure costs <= m |gens|), at most LUKS_BLOCK_WORK
        val workCap = minOf(blockWorkMax, blockClosures.toLong() * m * maxOf(1, gens.size))
        fun closure(seed: IntArray): IntArray {   // partition (local point -> root) generated by joining seed with alpha
            val par = IntArray(m) { it }
            fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
            val queue = ArrayDeque<Long>()
            fun union(x: Int, y: Int) { val rx = find(x); val ry = find(y); if (rx != ry) { par[maxOf(rx, ry)] = minOf(rx, ry); queue.add(rx.toLong() * m + ry) } }
            for (i in seed) union(a, i)
            while (queue.isNotEmpty()) { val pr = queue.removeFirst(); val x = (pr / m).toInt(); val y = (pr % m).toInt()
                work += gens.size; if (work > workCap) throw BlockWorkExceeded
                for (h in gens) union(pos[h[w[x]]], pos[h[w[y]]]) }
            return IntArray(m) { find(it) }
        }
        fun blockOf(part: IntArray): IntArray { val ra = part[a]; return (0 until m).filter { part[it] == ra }.toIntArray() }
        val seen = HashMap<List<Int>, IntArray>(); val queue = ArrayDeque<IntArray>()
        val start = IntArray(m) { it }; queue.add(start)
        val maximal = ArrayList<IntArray>()
        while (queue.isNotEmpty()) {
            val part = queue.removeFirst(); val b = blockOf(part); val inB = BooleanArray(m); for (x in b) inB[x] = true
            var isMax = b.size < m
            for (r in reps) {
                if (inB[r]) continue
                val c = closure(b + r); val cb = blockOf(c)
                if (cb.size == m) continue
                isMax = false
                val key = cb.toList()
                if (key !in seen) { if (seen.size >= blockCap) return null; seen[key] = c; queue.add(c) }
            }
            if (isMax && b.size > 1) maximal.add(part)
        }
        return maximal.map { part -> val ids = HashMap<Int, Int>(); w.withIndex().associate { (i, p) -> p to ids.getOrPut(part[i]) { ids.size } } }
    }

    /** Giant test on a primitive quotient (generators on nb points): exact for nb <= 8; else Jordan: a random element with
     *  a cycle of prime length p, nb/2 < p < nb - 2, proves a giant (its suitable power is a p-cycle). Negative answers are
     *  heuristic (200 random elements by product replacement); they only affect the block-system preference. */
    private fun looksGiant(q: List<IntArray>, nb: Int): Boolean {
        if (nb < 5 || q.isEmpty()) return false
        if (nb <= 8) { var f = java.math.BigInteger.ONE; for (i in 2..nb) f = f.multiply(java.math.BigInteger.valueOf(i.toLong()))
            return PermGroup.of(nb, q).order.shiftLeft(1) >= f }
        fun isPrime(p: Int) = p >= 2 && (2..Math.sqrt(p.toDouble()).toInt()).none { p % it == 0 }
        val rnd = java.util.Random(7L * nb + q.size)
        val pool = ArrayList<IntArray>(); repeat(maxOf(10, q.size)) { pool.add(q[it % q.size]) }
        repeat(60) { val i = rnd.nextInt(pool.size); var j = rnd.nextInt(pool.size - 1); if (j >= i) j++; pool[i] = Perms.mul(pool[i], pool[j]) }
        repeat(200) {
            val i = rnd.nextInt(pool.size); var j = rnd.nextInt(pool.size - 1); if (j >= i) j++; pool[i] = Perms.mul(pool[i], pool[j])
            val e = pool[i]; val seen = BooleanArray(nb)
            for (s0 in 0 until nb) if (!seen[s0]) { var len = 0; var x = s0; while (!seen[x]) { seen[x] = true; x = e[x]; len++ }
                if (2 * len > nb && len < nb - 2 && isPrime(len)) return true }
        }
        return false
    }

    private class WRes(val c: Coset?)

    /**
     * Giant shortcut for full wreath products (2026-10-25, boundary gluing on cmz: isomorphic sibling units give
     * B wr Sym(k), and branching over Sym(k) is k!). Applies when K (transitive on the whole domain) acts on the blocks
     * as Sym(nb) and |K| = |B|^nb nb!, B = Stab_K(block 0) restricted to block 0: then K is the FULL wreath product, every
     * block-wise choice t_c beta t_b^-1 (beta in B) is in K, and the string problem splits: blocks are sorted into types by
     * Luks on B (block b against a representative), types are matched between x and y' = y o sigma, and
     *   Aut_K(x) = (prod_b Aut_B(x_b)) x| (prod_types Sym(type)),  rep = the type-respecting block-wise matching.
     * About 3 nb small Luks calls instead of nb! branches. Returns null when not applicable (then the usual branching).
     */
    private fun wreathIso(k: Coset, x: IntArray, y: IntArray, blockOf: Map<Int, Int>, nb: Int): WRes? {
        val g = k.group; val n = g.n; val sigma = k.rep
        var fact = java.math.BigInteger.ONE; for (i in 2..nb) fact = fact.multiply(java.math.BigInteger.valueOf(i.toLong()))
        // 2026-11-23: only "is the quotient Sym(nb)?" is needed. Randomised Schreier-Sims to the target nb! is exact when
        // it reaches it; if it does not within the round cap the shortcut is skipped (null = usual branching, sound). The
        // exact Schreier-Sims on the quotient ran out of heap on par (P with thousands of generators).
        val qOrd = if (System.getenv("LUKS_WREATH_EXACTQ") == "1") PermGroup.of(nb, g.actionOnBlocks(blockOf)).order else {
            val qg = g.actionOnBlocks(blockOf)
            if (qg.isEmpty()) java.math.BigInteger.ONE
            else try { PermGroup.ofOrder(nb, qg, fact, maxRounds = 50 * nb + 2000); fact } catch (e: IllegalStateException) { java.math.BigInteger.ZERO }
        }
        if (wreathDiag && wreathDiagCount++ < 40) System.err.println("  [wreath] nb=$nb |W|=$n log2|K|=${g.order.bitLength()} quotient=${if (qOrd == fact) "Sym" else "log2 ${qOrd.bitLength()} of ${fact.bitLength()}"}")
        // Lemma 6 with K^B = Alt(nb) (2026-11-25, LUKS_ABELIAN_ALT=0 disables): every generator even and the quotient
        // reaches nb!/2 (exact when reached); only the elementary-abelian path handles it (a full wreath needs Sym).
        var altQ = false
        lastWreathSym = qOrd == fact
        if (qOrd != fact) {
            if (!abelianOn || !abelianAltOn || nb < 5) return null
            val qg = g.actionOnBlocks(blockOf)
            if (qg.isEmpty() || qg.any { Perms.sign(it) < 0 }) return null
            val half = fact.shiftRight(1)
            try { PermGroup.ofOrder(nb, qg, half, maxRounds = 50 * nb + 2000) } catch (e: IllegalStateException) { return null }
            altQ = true
        }
        val blocks = Array(nb) { ArrayList<Int>() }; for ((p, b) in blockOf) blocks[b].add(p); blocks.forEach { it.sort() }
        val rep = IntArray(nb) { blocks[it][0] }
        val ext = g.generators.map { h -> IntArray(n + nb) { i -> if (i < n) h[i] else n + blockOf.getValue(h[rep[i - n]]) } }
        val eg = PermGroup.ofOrder(n + nb, ext, g.order, intArrayOf(n))
        val l0 = eg.levels[0]; if (l0.point != n || l0.orbit.size != nb) return null
        val bFull = PermGroup.ofOrder(n, eg.stabiliserGens(1).map { it.copyOf(n) }, g.order.divide(java.math.BigInteger.valueOf(nb.toLong())))
        val b0 = blocks[0].toIntArray()
        val bOrder = PermGroup.of(b0.size, bFull.actionOn(b0)).order
        if (wreathDiag && wreathDiagCount < 40) System.err.println("  [wreath]   |B|=$bOrder abelian=${bFull.actionOn(b0).let { gs -> gs.all { a -> gs.all { b -> Perms.mul(a, b).contentEquals(Perms.mul(b, a)) } } }} |K|/q=${g.order.divide(if (altQ) fact.shiftRight(1) else fact)} full=${g.order == bOrder.pow(nb).multiply(fact)}")
        val full = !altQ && g.order == bOrder.pow(nb).multiply(fact)
        if (!full && !abelianOn) return null
        if (full && wreathLocalOn) return wreathFullLocal(k, x, y, blocks, nb, l0, bFull, b0)
        val t = Array(nb) { b -> l0.rep(n + b).copyOf(n) }            // t_b: block 0 -> block b
        val ti = Array(nb) { Perms.inv(t[it]) }
        // non-full: B must be elementary abelian (p = 2: BSpace, GF(2) path; p odd: PSpace, GF(p) path)
        val bSpace = if (full || (abelianPAll && abelianPOn)) null else BSpace.of(bFull, b0)
        val pSpace = if (full || bSpace != null || !abelianPOn) null else PSpace.of(bFull, b0)
        if (!full && bSpace == null && pSpace == null) return null
        giants++; if (nb > giantMaxDegree) giantMaxDegree = nb
        if (giantLog) System.err.println("GIANTLOG ${if (full) "wreath-full" else "wreath-abelian"} deg=$nb |W|=${k.group.n} |B|bits=${bOrder.bitLength()}")
        val yp = IntArray(n) { y[sigma[it]] }
        val xs = Array(nb) { b -> IntArray(n) { v -> x[t[b][v]] } }    // x_b on block 0
        val ys = Array(nb) { c -> IntArray(n) { v -> yp[t[c][v]] } }
        fun bIso(a: IntArray, b: IntArray) = iso(Coset(bFull, Perms.id(n)), b0, a, b)
        fun inv0(a: IntArray) = Perms.inv(a)
        // types of the x-blocks: representative r, delta_b with x_r(v) = x_b(delta_b v)
        val typeOf = IntArray(nb) { -1 }; val reps = ArrayList<Int>(); val delta = arrayOfNulls<IntArray>(nb)
        val key = Array(nb) { b -> blocks[b].map { x[it] }.sorted() }
        for (b in 0 until nb) {
            for ((ti0, r) in reps.withIndex()) { if (key[r] != key[b]) continue
                val c = bIso(xs[r], xs[b]) ?: continue; typeOf[b] = ti0; delta[b] = c.rep; break }
            if (typeOf[b] < 0) { typeOf[b] = reps.size; reps.add(b); delta[b] = Perms.id(n) }
        }
        // y'-blocks: type and beta_c with x_r(v) = y_c(beta_c v)
        val yKey = Array(nb) { c -> blocks[c].map { yp[it] }.sorted() }
        val yType = IntArray(nb) { -1 }; val beta = arrayOfNulls<IntArray>(nb)
        for (c in 0 until nb) for ((ti0, r) in reps.withIndex()) { if (key[r] != yKey[c]) continue
            val cc = bIso(xs[r], ys[c]) ?: continue; yType[c] = ti0; beta[c] = cc.rep; break }
        if (yType.any { it < 0 }) return WRes(null)
        val xBy = (0 until nb).groupBy { typeOf[it] }; val yBy = (0 until nb).groupBy { yType[it] }
        if (reps.indices.any { (xBy[it]?.size ?: 0) != (yBy[it]?.size ?: 0) }) return WRes(null)
        if (bSpace != null) return abelianWreath(k, x, yp, blocks, b0, t, ti, bFull, bSpace, eg, ext, typeOf, reps, delta, yType, beta, xBy, yBy, altQ)
        if (pSpace != null) return abelianWreathP(k, x, yp, blocks, b0, t, ti, bFull, pSpace, ext, typeOf, reps, delta, beta, xBy, yBy, altQ)
        // rep rho: x-block b_i of type T -> y-block c_i of T: u -> t_c beta_c delta_b^-1 t_b^-1 u
        val rho = IntArray(n) { it }
        for (tt in reps.indices) { val xb = xBy.getValue(tt); val yb = yBy.getValue(tt)
            for (i in xb.indices) { val b = xb[i]; val c = yb[i]; val di = inv0(delta[b]!!); val bc = beta[c]!!
                for (u in blocks[b]) rho[u] = t[c][bc[di[ti[b][u]]]] } }
        // Aut_K(x): local automorphisms of every block, and transpositions (r b) inside each type
        val gens = ArrayList<IntArray>(); var order = java.math.BigInteger.ONE
        for (b in 0 until nb) {
            val h = bIso(xs[b], xs[b])!!.group
            order = order.multiply(PermGroup.of(b0.size, h.actionOn(b0)).order)
            for (q in h.generators) gens.add(IntArray(n) { it }.also { p -> for (u in blocks[b]) p[u] = t[b][q[ti[b][u]]] })
        }
        for (tt in reps.indices) { val xb = xBy.getValue(tt); val r = reps[tt]
            var m = java.math.BigInteger.ONE; for (i in 2..xb.size) m = m.multiply(java.math.BigInteger.valueOf(i.toLong())); order = order.multiply(m)
            for (b in xb) if (b != r) { val d = delta[b]!!; val di = inv0(d)
                gens.add(IntArray(n) { it }.also { p -> for (u in blocks[r]) p[u] = t[b][d[ti[r][u]]]; for (u in blocks[b]) p[u] = t[r][di[ti[b][u]]] }) } }
        return WRes(Coset(PermGroup.ofOrder(n, gens, order), Perms.mul(rho, sigma)))
    }

    /**
     * (2026-11-24, memory) The full-wreath case of [wreathIso] computed on block 0 only: every block isomorphism there
     * is a window iso on b0 (it reads the strings on b0 only and is used only through its action on b0), so it is solved
     * on B^{b0} (degree |b0|) instead of B on all n points, and t_b, delta_b, beta_c are kept as maps on b0 (one array
     * of |b0| entries per block instead of four arrays of n). Same formulas as the old path, point for point.
     */
    private fun wreathFullLocal(k: Coset, x: IntArray, y: IntArray, blocks: Array<ArrayList<Int>>, nb: Int, l0: ChainLevel,
                                bFull: PermGroup, b0: IntArray): WRes {
        val g = k.group; val n = g.n; val sigma = k.rep; val m0 = b0.size
        wreathLocalHits++
        giants++; if (nb > giantMaxDegree) giantMaxDegree = nb
        if (giantLog) System.err.println("GIANTLOG wreath-full deg=$nb |W|=$n |b0|=$m0")
        val tL = Array(nb) { b -> val r = l0.rep(n + b); IntArray(m0) { r[b0[it]] } }   // t_b on b0 (local index -> point of block b)
        val tinv = IntArray(n) { -1 }; for (b in 0 until nb) for (i in 0 until m0) tinv[tL[b][i]] = i
        val bLoc = PermGroup.of(m0, bFull.actionOn(b0))
        val all0 = IntArray(m0) { it }
        fun bIso(a: IntArray, c: IntArray) = iso(Coset(bLoc, Perms.id(m0)), all0, a, c)
        val yp = IntArray(n) { y[sigma[it]] }
        val xs = Array(nb) { b -> IntArray(m0) { x[tL[b][it]] } }
        val ys = Array(nb) { c -> IntArray(m0) { yp[tL[c][it]] } }
        val typeOf = IntArray(nb) { -1 }; val reps = ArrayList<Int>(); val delta = arrayOfNulls<IntArray>(nb)
        val key = Array(nb) { b -> blocks[b].map { x[it] }.sorted() }
        for (b in 0 until nb) {
            for ((ti0, r) in reps.withIndex()) { if (key[r] != key[b]) continue
                val c = bIso(xs[r], xs[b]) ?: continue; typeOf[b] = ti0; delta[b] = c.rep; break }
            if (typeOf[b] < 0) { typeOf[b] = reps.size; reps.add(b); delta[b] = Perms.id(m0) }
        }
        val yKey = Array(nb) { c -> blocks[c].map { yp[it] }.sorted() }
        val yType = IntArray(nb) { -1 }; val beta = arrayOfNulls<IntArray>(nb)
        for (c in 0 until nb) for ((ti0, r) in reps.withIndex()) { if (key[r] != yKey[c]) continue
            val cc = bIso(xs[r], ys[c]) ?: continue; yType[c] = ti0; beta[c] = cc.rep; break }
        if (yType.any { it < 0 }) return WRes(null)
        val xBy = (0 until nb).groupBy { typeOf[it] }; val yBy = (0 until nb).groupBy { yType[it] }
        if (reps.indices.any { (xBy[it]?.size ?: 0) != (yBy[it]?.size ?: 0) }) return WRes(null)
        // old: rho[u] = t_c beta_c delta_b^-1 t_b^-1 u, u in block b
        val rho = IntArray(n) { it }
        for (tt in reps.indices) { val xb = xBy.getValue(tt); val yb = yBy.getValue(tt)
            for (i in xb.indices) { val b = xb[i]; val c = yb[i]; val di = Perms.inv(delta[b]!!); val bc = beta[c]!!
                for (u in blocks[b]) rho[u] = tL[c][bc[di[tinv[u]]]] } }
        val gens = ArrayList<IntArray>(); var order = java.math.BigInteger.ONE
        for (b in 0 until nb) {
            val h = bIso(xs[b], xs[b])!!.group
            order = order.multiply(h.order)
            for (q in h.generators) gens.add(IntArray(n) { it }.also { p -> for (u in blocks[b]) p[u] = tL[b][q[tinv[u]]] })
        }
        for (tt in reps.indices) { val xb = xBy.getValue(tt); val r = reps[tt]
            var m = java.math.BigInteger.ONE; for (i in 2..xb.size) m = m.multiply(java.math.BigInteger.valueOf(i.toLong())); order = order.multiply(m)
            for (b in xb) if (b != r) { val d = delta[b]!!; val di = Perms.inv(d)
                gens.add(IntArray(n) { it }.also { p -> for (u in blocks[r]) p[u] = tL[b][d[tinv[u]]]; for (u in blocks[b]) p[u] = tL[r][di[tinv[u]]] }) } }
        return WRes(Coset(PermGroup.ofOrder(n, gens, order), Perms.mul(rho, sigma)))
    }

    /** B (a group on the whole domain leaving block 0 invariant) restricted to block 0, as GF(2)^r when it is elementary
     *  abelian of exponent 2 (|B| <= 2^16): element <-> bit vector. */
    private class BSpace(val b0: IntArray, val r: Int, val vecOf: HashMap<List<Int>, Int>, val elemOf: Array<IntArray>) {
        companion object {
            fun of(bFull: PermGroup, b0: IntArray): BSpace? {
                val m = b0.size; val loc = HashMap<Int, Int>(); b0.forEachIndexed { i, p -> loc[p] = i }
                val gens = bFull.generators.map { q -> IntArray(m) { i -> loc.getValue(q[b0[i]]) } }.filter { !Perms.isId(it) }
                val order = PermGroup.of(m, if (gens.isEmpty()) listOf(Perms.id(m)) else gens).order
                if (order.bitCount() != 1 || order.bitLength() > 17) return null
                val r = order.bitLength() - 1
                for (a in gens) { if (!Perms.isId(Perms.mul(a, a))) return null; for (c in gens) if (!Perms.mul(a, c).contentEquals(Perms.mul(c, a))) return null }
                // basis: greedy over generators, elements by span
                val elemOf = arrayOfNulls<IntArray>(1 shl r); val vecOf = HashMap<List<Int>, Int>()
                elemOf[0] = Perms.id(m); vecOf[Perms.id(m).toList()] = 0; var dim = 0
                for (a in gens) { if (a.toList() in vecOf) continue
                    val bit = 1 shl dim; dim++
                    for (v in 0 until bit) { val e = Perms.mul(elemOf[v]!!, a); elemOf[v or bit] = e; vecOf[e.toList()] = v or bit } }
                if (dim != r) return null
                return BSpace(b0, r, vecOf, Array(1 shl r) { elemOf[it]!! })
            }
        }
    }

    /** GF(2) subspace with a pivot basis; each basis vector carries a tag (which part of it came from the A-generators). */
    private class Gf2Span(val len: Int) {
        val vecs = ArrayList<java.util.BitSet>(); val tags = ArrayList<java.util.BitSet>(); val piv = ArrayList<Int>()
        /** reduce v (in place) and return the tag of the combination removed */
        fun reduce(v: java.util.BitSet): java.util.BitSet { val tg = java.util.BitSet(len)
            for (i in vecs.indices) if (v.get(piv[i])) { v.xor(vecs[i]); tg.xor(tags[i]) }; return tg }
        fun add(v0: java.util.BitSet, tag0: java.util.BitSet): Boolean { val v = v0.clone() as java.util.BitSet; val tg = tag0.clone() as java.util.BitSet
            tg.xor(reduce(v)); if (v.isEmpty) return false; vecs.add(v); tags.add(tg); piv.add(v.nextSetBit(0)); return true }
    }

    /**
     * Non-full giant with an elementary abelian block group (2026-10-25, cmz gluing: Sym(nb) over a parity-constrained
     * kernel, |K| < |B|^nb nb!). Coordinates of k in the full wreath product K^ (K <= K^): block action pi and
     * beta_b = t_pi(b)^-1 k t_b on block 0, a vector of GF(2)^(r nb). K = { (pi, beta) : beta in v(pi) + N } with N = the
     * kernel of K (a subspace) and v(pi) the coordinates of one element of K over pi. For the canonical type matching pi0
     * the allowed beta are w0 + (+)A_type (A = Aut_B(x_rep) as a subspace), so a solution exists iff w0 - v(pi0) lies in
     * M = N + (+)A; then beta = w0 + a. Aut_K(x): the kernel part N cap (+)A, and for each type the transpositions
     * (rep b) that lift into K (plus products of two non-lifting ones with the same class mod M). Every element built is
     * checked (membership in K, x preserved); a failed check or an infeasible pi0 returns null (the usual branching).
     */
    private fun abelianWreath(k: Coset, x: IntArray, yp: IntArray, blocks: Array<ArrayList<Int>>, b0: IntArray, t: Array<IntArray>,
                              ti: Array<IntArray>, bFull: PermGroup, bs: BSpace, eg0: PermGroup, ext: List<IntArray>, typeOf: IntArray,
                              reps: List<Int>, delta: Array<IntArray?>, yType: IntArray, beta: Array<IntArray?>,
                              xBy: Map<Int, List<Int>>, yBy: Map<Int, List<Int>>, altQ: Boolean = false): WRes? {
        val g = k.group; val n = g.n; val nb = blocks.size; val r = bs.r; val len = nb * r; val sigma = k.rep
        val loc0 = HashMap<Int, Int>(); b0.forEachIndexed { i, p -> loc0[p] = i }
        fun vecOfB(q: IntArray): Int? = bs.vecOf[IntArray(b0.size) { i -> loc0.getValue(q[b0[i]]) }.toList()]
        // coordinates of an element of K^: block action + beta vector
        fun coords(e: IntArray): Pair<IntArray, java.util.BitSet>? {
            val pi = IntArray(nb); val bv = java.util.BitSet(len)
            val blockOfP = IntArray(n); for (b in 0 until nb) for (u in blocks[b]) blockOfP[u] = b
            for (b in 0 until nb) { val c = blockOfP[e[t[b][b0[0]]]]; pi[b] = c
                val q = Perms.mul(Perms.mul(t[b], e), ti[c])   // block 0 -> block 0
                val v = vecOfB(q) ?: return null
                for (i in 0 until r) if ((v shr i) and 1 == 1) bv.set(b * r + i) }
            return pi to bv
        }
        fun build(pi: IntArray, bv: java.util.BitSet): IntArray {
            val e = IntArray(n) { it }
            for (b in 0 until nb) { var v = 0; for (i in 0 until r) if (bv.get(b * r + i)) v = v or (1 shl i)
                val q = bs.elemOf[v]; val c = pi[b]
                for (u in blocks[b]) { val w = ti[b][u]; e[u] = t[c][b0[q[loc0.getValue(w)]]] } }
            return e
        }
        fun vecToBits(b: Int, v: Int, into: java.util.BitSet) { for (i in 0 until r) if ((v shr i) and 1 == 1) into.flip(b * r + i) }
        // kernel N (extended action with a base of all block points)
        val egK = PermGroup.ofOrder(n + nb, ext, g.order, IntArray(nb) { n + it })
        val lv = egK.levels.takeWhile { it.point >= n }
        val nSpan = Gf2Span(len); val zero = java.util.BitSet(len)
        for (q in egK.stabiliserGens(lv.size)) { val (pi, bv) = coords(q.copyOf(n)) ?: return null
            if (pi.indices.any { pi[it] != it }) return null; nSpan.add(bv, zero) }
        // element of K with a given block action (sifting through the block levels)
        fun withAction(pi: IntArray): IntArray? {
            var e = Perms.id(n + nb)
            for (l in lv) { val bi = l.point - n; val want = n + pi[bi]; val pre = Perms.inv(e)[want]
                if (!l.inOrbit(pre)) return null; e = Perms.mul(l.rep(pre), e) }
            return e.copyOf(n)
        }
        // A per type (as subspace of one block) -> M = N + (+)A, tags mark the A-part
        val aBasis = reps.map { rr -> bIsoGroup(bFull, b0, IntArray(n) { v -> x[t[rr][v]] })?.generators?.mapNotNull { vecOfB(it) }?.filter { it != 0 } ?: return null }
        val mSpan = Gf2Span(len)
        for (b in 0 until nb) for (v in aBasis[typeOf[b]]) { val bits = java.util.BitSet(len); vecToBits(b, v, bits); mSpan.add(bits, bits) }
        for (i in nSpan.vecs.indices) mSpan.add(nSpan.vecs[i], zero)
        fun dVec(b: Int, q: IntArray?): Int = vecOfB(q!!) ?: -1
        // representative for a type-preserving matching pi (x-block b -> y-block pi[b]): Claim (a), feasible iff
        // w(pi) - v(pi) lies in M. Returns rho (checked: in K, maps x to y'), INFEASIBLE, or null (not applicable).
        val infeasible = IntArray(0)
        fun tryMatch(pi: IntArray): IntArray? {
            val k0 = withAction(pi) ?: return null
            val (_, v0) = coords(k0) ?: return null
            val w0 = java.util.BitSet(len)
            for (b in 0 until nb) { val db = dVec(b, delta[b]); val bc = dVec(pi[b], beta[pi[b]]); if (db < 0 || bc < 0) return null; vecToBits(b, db xor bc, w0) }
            val tgt = w0.clone() as java.util.BitSet; tgt.xor(v0)
            val aPart = mSpan.reduce(tgt)
            if (!tgt.isEmpty) return infeasible
            val bvRho = w0.clone() as java.util.BitSet; bvRho.xor(aPart)
            val rho = build(pi, bvRho)
            if (rho !in g || (0 until n).any { x[it] != yp[rho[it]] }) return null
            return rho
        }
        // canonical matching pi0
        val pi0 = IntArray(nb); for (tt in reps.indices) { val xb = xBy.getValue(tt); val yb = yBy.getValue(tt); for (i in xb.indices) pi0[xb[i]] = yb[i] }
        // K^B = Alt: only even matchings lift. pi0 odd -> pi0 o tau1 (tau1 a transposition inside one type); with no type
        // of two or more blocks every matching is pi0, so an odd pi0 means no element of K maps x to y'.
        val tau1: IntArray? = reps.indices.map { xBy.getValue(it) }.firstOrNull { it.size >= 2 }?.let { xb -> IntArray(nb) { it }.also { p -> p[xb[0]] = xb[1]; p[xb[1]] = xb[0] } }
        if (altQ && Perms.sign(pi0) < 0) {
            if (tau1 == null) { abelianNoIso++; return WRes(null) }
            val p2 = IntArray(nb) { pi0[tau1[it]] }; for (i in 0 until nb) pi0[i] = p2[i]
        }
        var rho: IntArray? = tryMatch(pi0) ?: return null
        if (rho === infeasible) { if (!abelianSearchOn) return null; rho = null }   // decided after S_H (below)
        // Aut_K(x): kernel part N cap (+)A
        val gens = ArrayList<IntArray>()
        val aSpan = Gf2Span(len); for (b in 0 until nb) for (v in aBasis[typeOf[b]]) { val bits = java.util.BitSet(len); vecToBits(b, v, bits); aSpan.add(bits, zero) }
        // intersection via the tags: reduce each N vector by A first, the combinations that vanish lie in A cap N
        val inter = Gf2Span(len)
        run { val joint = Gf2Span(len)
            for (i in aSpan.vecs.indices) joint.add(aSpan.vecs[i], zero)
            for (i in nSpan.vecs.indices) { val v = nSpan.vecs[i].clone() as java.util.BitSet; val tg = java.util.BitSet(len)
                // tag = the N vector itself; after reduction by A (and earlier N residues) a zero residue gives an element of A cap N
                tg.or(nSpan.vecs[i]); val v2 = v.clone() as java.util.BitSet
                for (j in joint.vecs.indices) if (v2.get(joint.piv[j])) { v2.xor(joint.vecs[j]); tg.xor(joint.tags[j]) }
                if (v2.isEmpty) inter.add(tg, zero) else { joint.vecs.add(v2); joint.tags.add(tg); joint.piv.add(v2.nextSetBit(0)) } } }
        val idPi = IntArray(nb) { it }
        for (v in inter.vecs) gens.add(build(idPi, v))
        var kerOrder = java.math.BigInteger.ONE.shiftLeft(inter.vecs.size)
        // permutation part S_H = { sigma in S = prod_types Sym(type) : the lift of sigma lands in K }. The residue of a
        // block permutation mod M is a crossed homomorphism, so S_H is the stabiliser of residue 0 under an affine action:
        // orbit of the residues (Schreier tree), Schreier generators with residue 0; exactness check |S_H| = |S| / orbit.
        fun liftOf(pi: IntArray): Pair<java.util.BitSet, java.util.BitSet>? {   // (beta wanted, residue mod M)
            val kp = withAction(pi) ?: return null; val (_, vp) = coords(kp) ?: return null
            val w = java.util.BitSet(len)
            for (b in 0 until nb) { val c = pi[b]; val db = dVec(b, delta[b]); val dc = dVec(c, delta[c]); if (db < 0 || dc < 0) return null; vecToBits(b, db xor dc, w) }
            val res = w.clone() as java.util.BitSet; res.xor(vp); val ap = mSpan.reduce(res)
            val bv = w.clone() as java.util.BitSet; bv.xor(ap); return bv to res
        }
        var sGens = ArrayList<IntArray>(); var sOrderAll = java.math.BigInteger.ONE
        for (tt in reps.indices) { val xb = xBy.getValue(tt); if (xb.size < 2) continue
            for (i in 2..xb.size) sOrderAll = sOrderAll.multiply(java.math.BigInteger.valueOf(i.toLong()))
            sGens.add(IntArray(nb) { it }.also { it[xb[0]] = xb[1]; it[xb[1]] = xb[0] })
            if (xb.size > 2) sGens.add(IntArray(nb) { it }.also { p -> for (i in xb.indices) p[xb[i]] = xb[(i + 1) % xb.size] }) }
        // K^B = Alt: S = (prod_T Sym(T)) n Alt(nb), index 2 (when some type has two blocks). Schreier generators for the
        // transversal {1, tau1}: g tau1 for odd g, tau1 g for odd g, and g, tau1 g tau1 for even g.
        if (altQ && tau1 != null) {
            val ev = ArrayList<IntArray>()
            fun cmp(a: IntArray, b: IntArray) = IntArray(nb) { a[b[it]] }
            for (gq in sGens) if (Perms.sign(gq) < 0) { ev.add(cmp(gq, tau1)); ev.add(cmp(tau1, gq)) } else { ev.add(gq); ev.add(cmp(tau1, cmp(gq, tau1))) }
            sGens = ArrayList(ev.filter { p -> p.indices.any { p[it] != it } }); sOrderAll = sOrderAll.shiftRight(1)
        }
        val stateRep = LinkedHashMap<java.util.BitSet, IntArray>(); stateRep[java.util.BitSet(len)] = IntArray(nb) { it }
        val queue = ArrayDeque<java.util.BitSet>(); queue.add(java.util.BitSet(len))
        val blockGens = ArrayList<IntArray>(); val stateCap = 1 shl 14
        while (queue.isNotEmpty()) {
            val q = queue.removeFirst(); val sq = stateRep.getValue(q)
            for (tau in sGens) {
                val p = IntArray(nb) { tau[sq[it]] }                 // sigma_q, then tau
                val (_, res) = liftOf(p) ?: return null
                val known = stateRep[res]
                if (known == null) { if (stateRep.size >= stateCap) return null; stateRep[res] = p; queue.add(res) }
                else { val ki = IntArray(nb); for (i in 0 until nb) ki[known[i]] = i
                    val sch = IntArray(nb) { ki[p[it]] }               // p, then known^-1: residue 0 if the action is affine
                    if (sch.indices.any { sch[it] != it }) { val (_, r0) = liftOf(sch) ?: return null; if (!r0.isEmpty) return null; blockGens.add(sch) } }
            }
        }
        val sOrder = if (blockGens.isEmpty()) java.math.BigInteger.ONE else PermGroup.of(nb, blockGens).order
        if (sOrder.multiply(java.math.BigInteger.valueOf(stateRep.size.toLong())) != sOrderAll) return null   // not affine: no shortcut
        for (pi in blockGens) { val (bv, res) = liftOf(pi) ?: return null; if (!res.isEmpty) return null
            val e = build(pi, bv); if (e !in g) return null; gens.add(e) }
        for (e in gens) if ((0 until n).any { x[it] != x[e[it]] }) return null
        // Lemma 6 completion (2026-11-25): pi0 infeasible. Every type-preserving matching is pi0 o s (s in S, x-blocks),
        // and feasibility of pi0 o s is unchanged under s -> s h for h in S_H (h lifts to an automorphism of x in K). The
        // states above hold one s per left coset s S_H (exact: |S_H| * #states = |S| was checked), so trying pi0 o s for
        // each decides the question: a feasible one gives rho; none feasible = no element of K maps x to y'.
        if (rho == null) {
            for (s0 in stateRep.values) { val r1 = tryMatch(IntArray(nb) { pi0[s0[it]] }) ?: return null
                if (r1 !== infeasible) { rho = r1; break } }
            if (rho == null) { abelianNoIso++; if (altQ) abelianAltHits++; return WRes(null) }
            abelianSearchHits++
        }
        val order = kerOrder.multiply(sOrder)
        val h = try { PermGroup.ofOrder(n, gens, order) } catch (ex: IllegalStateException) { return null }
        abelianHits++; if (altQ) abelianAltHits++
        return WRes(Coset(h, Perms.mul(rho!!, sigma)))
    }

    /** B restricted to block 0 as GF(p)^r when it is elementary abelian of exponent p (|B| = p^r <= 2^16). Element code
     *  = sum_i d_i p^i for the coordinate vector d (basis greedy over the generators). */
    private class PSpace(val b0: IntArray, val p: Int, val r: Int, val vecOf: HashMap<List<Int>, Int>, val elemOf: Array<IntArray>) {
        fun digits(code: Int, into: IntArray, off: Int) { var c = code; for (i in 0 until r) { into[off + i] = c % p; c /= p } }
        fun code(v: IntArray, off: Int): Int { var c = 0; for (i in r - 1 downTo 0) c = c * p + v[off + i]; return c }
        companion object {
            fun of(bFull: PermGroup, b0: IntArray): PSpace? {
                val m = b0.size; val loc = HashMap<Int, Int>(); b0.forEachIndexed { i, q -> loc[q] = i }
                val gens = bFull.generators.map { q -> IntArray(m) { i -> loc.getValue(q[b0[i]]) } }.filter { !Perms.isId(it) }
                if (gens.isEmpty()) return null
                val order = PermGroup.of(m, gens).order
                if (order.bitLength() > 17) return null
                var o = order.toInt(); var p = 2; while (o % p != 0) p++
                var r = 0; while (o % p == 0) { o /= p; r++ }; if (o != 1) return null
                fun pow(a: IntArray, e: Int): IntArray { var x = Perms.id(m); repeat(e) { x = Perms.mul(x, a) }; return x }
                for (a in gens) { if (!Perms.isId(pow(a, p))) return null; for (c in gens) if (!Perms.mul(a, c).contentEquals(Perms.mul(c, a))) return null }
                val size = order.toInt(); val elemOf = arrayOfNulls<IntArray>(size); val vecOf = HashMap<List<Int>, Int>()
                elemOf[0] = Perms.id(m); vecOf[Perms.id(m).toList()] = 0; var dim = 0; var pd = 1
                for (a in gens) { if (a.toList() in vecOf) continue
                    var aj = Perms.id(m)
                    for (j in 1 until p) { aj = Perms.mul(aj, a)
                        for (v in 0 until pd) { val e = Perms.mul(elemOf[v]!!, aj); elemOf[v + j * pd] = e; vecOf[e.toList()] = v + j * pd } }
                    dim++; pd *= p }
                if (dim != r || pd != size) return null
                return PSpace(b0, p, r, vecOf, Array(size) { elemOf[it]!! })
            }
        }
    }

    /** GF(p) subspace in echelon form: basis vectors normalised (1 at the pivot) and zero at every earlier pivot, so
     *  [reduce] leaves the canonical remainder mod the span. Tags are carried linearly. */
    private class GfpSpan(val len: Int, val p: Int) {
        val vecs = ArrayList<IntArray>(); val tags = ArrayList<IntArray>(); val piv = ArrayList<Int>()
        private fun inv(a: Int): Int { var r = 1; var b = a % p; var e = p - 2; while (e > 0) { if (e and 1 == 1) r = r * b % p; b = b * b % p; e = e shr 1 }; return r }
        /** v reduced in place; returns the combination of tags removed (v_in = v_out + sum c_i vecs_i, tag = sum c_i tags_i) */
        fun reduce(v: IntArray): IntArray { val tg = IntArray(len)
            for (i in vecs.indices) { val c = v[piv[i]]; if (c == 0) continue; val a = vecs[i]; val t = tags[i]
                for (j in 0 until len) { if (a[j] != 0) v[j] = ((v[j] - c * a[j]) % p + p) % p; if (t[j] != 0) tg[j] = (tg[j] + c * t[j]) % p } }
            return tg }
        /** adds v0 with tag tag0; returns the remainder's tag when v0 lies in the span (then nothing is added), else null */
        fun add(v0: IntArray, tag0: IntArray): IntArray? { val v = v0.copyOf(); val rm = reduce(v)
            val tg = IntArray(len) { ((tag0[it] - rm[it]) % p + p) % p }
            val pv = v.indexOfFirst { it != 0 }; if (pv < 0) return tg
            val ic = inv(v[pv]); for (j in 0 until len) { v[j] = v[j] * ic % p; tg[j] = tg[j] * ic % p }
            vecs.add(v); tags.add(tg); piv.add(pv); return null }
    }

    /**
     * Lemma 6 over GF(p), p odd (2026-11-25, ATTACK_R: coset-coupled Z3 copies gave residual R). Same statement and proof
     * as [abelianWreath]; signs are handled by never forming offset vectors by hand: w(pi) is the coordinate vector of an
     * explicit element of the full wreath K^ over pi mapping x to y' (the full-wreath formula t_c beta_c delta_b^-1 t_b^-1),
     * and the residue of sigma is coords(that element for y' = x) - coords(the element of K over sigma), mod M.
     * Coordinates are source-indexed (coords(e)_b = t_b e t_pi(b)^-1 on block 0, Perms.mul applies its first argument
     * first), so (a then e) has coordinates coords(a) + coords(e) for a in the base group. Every element built is checked
     * (membership in K, x -> y' or x -> x); any failure returns null (plain branching).
     */
    private fun abelianWreathP(k: Coset, x: IntArray, yp: IntArray, blocks: Array<ArrayList<Int>>, b0: IntArray, t: Array<IntArray>,
                               ti: Array<IntArray>, bFull: PermGroup, ps: PSpace, ext: List<IntArray>, typeOf: IntArray,
                               reps: List<Int>, delta: Array<IntArray?>, beta: Array<IntArray?>,
                               xBy: Map<Int, List<Int>>, yBy: Map<Int, List<Int>>, altQ: Boolean): WRes? {
        val g = k.group; val n = g.n; val nb = blocks.size; val r = ps.r; val p = ps.p; val len = nb * r; val sigma = k.rep
        val loc0 = HashMap<Int, Int>(); b0.forEachIndexed { i, q -> loc0[q] = i }
        val blockOfP = IntArray(n); for (b in 0 until nb) for (u in blocks[b]) blockOfP[u] = b
        fun vecOfB(q: IntArray): Int? = ps.vecOf[IntArray(b0.size) { i -> loc0.getValue(q[b0[i]]) }.toList()]
        fun coords(e: IntArray): Pair<IntArray, IntArray>? {
            val pi = IntArray(nb); val v = IntArray(len)
            for (b in 0 until nb) { val c = blockOfP[e[t[b][b0[0]]]]; pi[b] = c
                val q = Perms.mul(Perms.mul(t[b], e), ti[c]); val code = vecOfB(q) ?: return null; ps.digits(code, v, b * r) }
            return pi to v
        }
        fun build(pi: IntArray, v: IntArray): IntArray {
            val e = IntArray(n) { it }
            for (b in 0 until nb) { val q = ps.elemOf[ps.code(v, b * r)]; val c = pi[b]
                for (u in blocks[b]) e[u] = t[c][b0[q[loc0.getValue(ti[b][u])]]] }
            return e
        }
        fun sub(a: IntArray, b: IntArray) = IntArray(len) { ((a[it] - b[it]) % p + p) % p }
        fun local(b: Int, q: Int, into: IntArray) { ps.digits(q, into, b * r) }
        val zero = IntArray(len)
        // kernel N
        val egK = PermGroup.ofOrder(n + nb, ext, g.order, IntArray(nb) { n + it })
        val lv = egK.levels.takeWhile { it.point >= n }
        val nSpan = GfpSpan(len, p)
        for (q in egK.stabiliserGens(lv.size)) { val (pi, v) = coords(q.copyOf(n)) ?: return null
            if (pi.indices.any { pi[it] != it }) return null; nSpan.add(v, zero) }
        fun withAction(pi: IntArray): IntArray? {
            var e = Perms.id(n + nb)
            for (l in lv) { val bi = l.point - n; val want = n + pi[bi]; val pre = Perms.inv(e)[want]
                if (!l.inOrbit(pre)) return null; e = Perms.mul(l.rep(pre), e) }
            return e.copyOf(n)
        }
        // A per type, M = N + (+)A with the A-part as tag
        val aBasis = reps.map { rr -> bIsoGroup(bFull, b0, IntArray(n) { v -> x[t[rr][v]] })?.generators?.mapNotNull { vecOfB(it) }?.filter { it != 0 } ?: return null }
        val mSpan = GfpSpan(len, p); val aSpan = GfpSpan(len, p)
        for (b in 0 until nb) for (q in aBasis[typeOf[b]]) { val v = IntArray(len); local(b, q, v); mSpan.add(v, v); aSpan.add(v, zero) }
        for (v in nSpan.vecs) mSpan.add(v, zero)
        // explicit element of K^ over pi (x-block b -> y-block pi[b], same type) mapping x to target (y' or x)
        fun hatElement(pi: IntArray, tgt: Array<IntArray?>): IntArray {
            val e = IntArray(n) { it }
            for (b in 0 until nb) { val c = pi[b]; val di = Perms.inv(delta[b]!!); val bc = tgt[c]!!
                for (u in blocks[b]) e[u] = t[c][bc[di[ti[b][u]]]] }
            return e
        }
        /** (solution coordinates, residue mod M) over pi, or null if not applicable */
        fun solve(pi: IntArray, tgt: Array<IntArray?>, target: IntArray): Pair<IntArray, IntArray>? {
            val h = hatElement(pi, tgt); if ((0 until n).any { x[it] != target[h[it]] }) return null
            val (ph, w) = coords(h) ?: return null; if (!ph.contentEquals(pi)) return null
            val kp = withAction(pi) ?: return null; val (_, v) = coords(kp) ?: return null
            val res = sub(w, v); val aComp = mSpan.reduce(res)
            return sub(w, aComp) to res
        }
        val infeasible = IntArray(0)
        fun tryMatch(pi: IntArray): IntArray? {
            val (sol, res) = solve(pi, beta, yp) ?: return null
            if (res.any { it != 0 }) return infeasible
            val rho = build(pi, sol)
            if (rho !in g || (0 until n).any { x[it] != yp[rho[it]] }) return null
            return rho
        }
        val pi0 = IntArray(nb); for (tt in reps.indices) { val xb = xBy.getValue(tt); val yb = yBy.getValue(tt); for (i in xb.indices) pi0[xb[i]] = yb[i] }
        val tau1: IntArray? = reps.indices.map { xBy.getValue(it) }.firstOrNull { it.size >= 2 }?.let { xb -> IntArray(nb) { it }.also { q -> q[xb[0]] = xb[1]; q[xb[1]] = xb[0] } }
        if (altQ && Perms.sign(pi0) < 0) {
            if (tau1 == null) { abelianNoIso++; return WRes(null) }
            val p2 = IntArray(nb) { pi0[tau1[it]] }; for (i in 0 until nb) pi0[i] = p2[i]
        }
        var rho: IntArray? = tryMatch(pi0) ?: return null
        if (rho === infeasible) { if (!abelianSearchOn) return null; rho = null }
        // kernel part N cap (+)A: N vectors reduced against A (tag 0) and earlier N remainders (tag = their N combination)
        val gens = ArrayList<IntArray>(); val idPi = IntArray(nb) { it }
        val joint = GfpSpan(len, p); for (v in aSpan.vecs) joint.add(v, zero)
        var interDim = 0
        for (v in nSpan.vecs) { val inA = joint.add(v, v) ?: continue
            if (inA.any { it != 0 }) { gens.add(build(idPi, inA)); interDim++ } }
        val kerOrder = java.math.BigInteger.valueOf(p.toLong()).pow(interDim)
        val xs: Array<IntArray?> = Array(nb) { delta[it] }   // target x itself: beta_c = delta_c
        fun liftOf(pi: IntArray) = solve(pi, xs, x)
        var sGens = ArrayList<IntArray>(); var sOrderAll = java.math.BigInteger.ONE
        for (tt in reps.indices) { val xb = xBy.getValue(tt); if (xb.size < 2) continue
            for (i in 2..xb.size) sOrderAll = sOrderAll.multiply(java.math.BigInteger.valueOf(i.toLong()))
            sGens.add(IntArray(nb) { it }.also { it[xb[0]] = xb[1]; it[xb[1]] = xb[0] })
            if (xb.size > 2) sGens.add(IntArray(nb) { it }.also { q -> for (i in xb.indices) q[xb[i]] = xb[(i + 1) % xb.size] }) }
        if (altQ && tau1 != null) {
            val ev = ArrayList<IntArray>()
            fun cmp(a: IntArray, b: IntArray) = IntArray(nb) { a[b[it]] }
            for (gq in sGens) if (Perms.sign(gq) < 0) { ev.add(cmp(gq, tau1)); ev.add(cmp(tau1, gq)) } else { ev.add(gq); ev.add(cmp(tau1, cmp(gq, tau1))) }
            sGens = ArrayList(ev.filter { q -> q.indices.any { q[it] != it } }); sOrderAll = sOrderAll.shiftRight(1)
        }
        val stateRep = LinkedHashMap<List<Int>, IntArray>(); stateRep[zero.toList()] = IntArray(nb) { it }
        val queue = ArrayDeque<List<Int>>(); queue.add(zero.toList())
        val blockGens = ArrayList<IntArray>(); val stateCap = 1 shl 14
        while (queue.isNotEmpty()) {
            val q = queue.removeFirst(); val sq = stateRep.getValue(q)
            for (tau in sGens) {
                val pp = IntArray(nb) { tau[sq[it]] }
                val (_, res) = liftOf(pp) ?: return null
                val key = res.toList(); val known = stateRep[key]
                if (known == null) { if (stateRep.size >= stateCap) return null; stateRep[key] = pp; queue.add(key) }
                else { val ki = IntArray(nb); for (i in 0 until nb) ki[known[i]] = i
                    val sch = IntArray(nb) { ki[pp[it]] }
                    if (sch.indices.any { sch[it] != it }) { val (_, r0) = liftOf(sch) ?: return null; if (r0.any { it != 0 }) return null; blockGens.add(sch) } }
            }
        }
        val sOrder = if (blockGens.isEmpty()) java.math.BigInteger.ONE else PermGroup.of(nb, blockGens).order
        if (sOrder.multiply(java.math.BigInteger.valueOf(stateRep.size.toLong())) != sOrderAll) return null
        for (pi in blockGens) { val (sol, res) = liftOf(pi) ?: return null; if (res.any { it != 0 }) return null
            val e = build(pi, sol); if (e !in g) return null; gens.add(e) }
        for (e in gens) if ((0 until n).any { x[it] != x[e[it]] }) return null
        if (rho == null) {
            for (s0 in stateRep.values) { val r1 = tryMatch(IntArray(nb) { pi0[s0[it]] }) ?: return null
                if (r1 !== infeasible) { rho = r1; break } }
            if (rho == null) { abelianNoIso++; if (altQ) abelianAltHits++; abelianPHits++; return WRes(null) }
            abelianSearchHits++
        }
        val order = kerOrder.multiply(sOrder)
        val h = try { PermGroup.ofOrder(n, gens, order) } catch (ex: IllegalStateException) { return null }
        abelianHits++; abelianPHits++; if (altQ) abelianAltHits++
        return WRes(Coset(h, Perms.mul(rho!!, sigma)))
    }

    private fun bIsoGroup(bFull: PermGroup, b0: IntArray, xa: IntArray): PermGroup? = iso(Coset(bFull, Perms.id(bFull.n)), b0, xa, xa)?.group

    /** Kernel of the action of [g] on the blocks of [w] and its coset representatives (Luks); when the quotient has more
     *  than max([kernelBranchMax], #blocks) elements, instead the stabiliser of one block and its coset representatives. */
    /** true iff the last [kernelAndReps] returned the kernel on the blocks (normal; one rep per block permutation),
     *  false for the block-stabiliser branching (not normal): automorphism pruning needs the normal case. */
    private var lastRepsNormal = true
    /** the block fixed by the branching subgroup when [lastRepsNormal] is false */
    private var lastStabBlock = -1
    /**
     * Column split (2026-11-25). K transitive on W with block system {W_1..W_nb}, K acting on the blocks as Sym(nb).
     * Look for a second K-invariant partition Gamma of W ("columns") whose classes meet every block in the same number
     * of points: the finest block system of K containing {p0, p1}, p0 in W_1, p1 in W_2 (one candidate per p1). The
     * kernel W0 of the action of K on Gamma is normal, K = U_tau W0 tau over |K : W0| = |K^Gamma| coset representatives,
     * so iso(x, y, sigma K) is the union of iso(x, y, W0 tau sigma). Returns (W0, reps) for the candidate of least index,
     * provided 1 < index <= LUKS_COLSPLIT_MAX; null otherwise. Exact for any such Gamma; useful when W0 is a full wreath
     * product (then the recursion is Lemma 1 on each class), e.g. K = (L wr Sym(nb)) x diag(D) on blocks L x D.
     */
    private fun columnSplit(g: PermGroup, w: IntArray, blockOf: Map<Int, Int>, nb: Int): Pair<PermGroup, List<IntArray>>? {
        val n = g.n
        val blocks = Array(nb) { ArrayList<Int>() }; for ((p, b) in blockOf) blocks[b].add(p); blocks.forEach { it.sort() }
        val s = blocks[0].size; if (s < 2) return null
        val p0 = blocks[0][0]
        val seen = HashSet<List<Int>>()
        var best: Pair<PermGroup, List<IntArray>>? = null; var bestIdx = Long.MAX_VALUE
        for (p1 in blocks[1]) {
            val part = Perms.minimalBlocks(g.generators, w, p0, p1)
            val rootIdx = HashMap<Int, Int>(); val cls = IntArray(n) { -1 }
            for (p in w) cls[p] = rootIdx.getOrPut(part.getValue(p)) { rootIdx.size }
            val c = rootIdx.size
            if (c < 2 || s % c != 0) continue
            val per = s / c; val cnt = IntArray(c * nb)
            for (p in w) cnt[cls[p] * nb + blockOf.getValue(p)]++
            if (cnt.any { it != per }) continue
            if (!seen.add(cls.toList())) continue
            val clsRep = IntArray(c) { -1 }; for (p in w) if (clsRep[cls[p]] < 0) clsRep[cls[p]] = p
            val ext = g.generators.map { h -> IntArray(n + c) { i -> if (i < n) h[i] else n + cls[h[clsRep[i - n]]] } }
            val eg = PermGroup.ofOrder(n + c, ext, g.order, IntArray(c) { n + it })
            val lv = eg.levels.takeWhile { it.point >= n }
            var idx = 1L; for (l in lv) { idx *= l.orbit.size; if (idx > colSplitMax) break }
            if (idx <= 1 || idx > colSplitMax || idx >= bestIdx) continue
            val w0 = PermGroup.ofOrder(n, eg.stabiliserGens(lv.size).map { it.copyOf(n) }, g.order.divide(java.math.BigInteger.valueOf(idx))).withFewGenerators()
            var reps = listOf(Perms.id(n + c))
            for (i in lv.indices.reversed()) { val l = lv[i]; val next = ArrayList<IntArray>(reps.size * l.orbit.size)
                for (r in reps) for (pt in l.orbit) next.add(Perms.mul(r, l.rep(pt))); reps = next }
            if (wreathDiag && wreathDiagCount < 40) System.err.println("  [column] nb=$nb s=$s classes=$c index=$idx |W0|=${w0.order} log2|K|=${g.order.bitLength()}")
            best = w0 to reps.map { it.copyOf(n) }; bestIdx = idx
        }
        return best
    }

    private fun kernelAndReps(g: PermGroup, w: IntArray, blockOf: Map<Int, Int>, nb: Int): Pair<PermGroup, List<IntArray>> {
        val n = g.n
        // extended domain: D followed by one point per block
        val rep = IntArray(nb) { -1 }; for ((p, b) in blockOf) if (rep[b] < 0) rep[b] = p
        val ext = g.generators.map { h -> IntArray(n + nb) { i -> if (i < n) h[i] else n + blockOf.getValue(h[rep[i - n]]) } }
        val blockPts = IntArray(nb) { n + it }
        // same group in a faithful extended action: its order is known -> randomised Schreier-Sims with target (exact)
        val eg = PermGroup.ofOrder(n + nb, ext, g.order, blockPts)
        // number of levels at the start of the base that are block points
        val lv = eg.levels.takeWhile { it.point >= n }
        run {
            val qOrder = lv.fold(java.math.BigInteger.ONE) { acc, l -> acc.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong())) }
            if (nb > maxQuotientDegree) maxQuotientDegree = nb
            if (nb >= 5) {
                var half = java.math.BigInteger.ONE; for (i in 3..nb) half = half.multiply(java.math.BigInteger.valueOf(i.toLong()))   // nb!/2
                if (qOrder >= half) { giants++; if (nb > giantMaxDegree) giantMaxDegree = nb; lastGiantDeg = nb }
            }
        }
        var count = 1L; for (l in lv) { count = if (count > Long.MAX_VALUE / maxOf(1, l.orbit.size)) Long.MAX_VALUE else count * l.orbit.size }
        // large primitive quotient: branch over the stabiliser of one block (index = #blocks) instead of the kernel;
        // that subgroup leaves the block invariant, so the chain rule checks the string on it first (early rejection)
        if (count > maxOf(kernelBranchMax, nb.toLong()) && lv.isNotEmpty()) {
            val l0 = lv[0]
            val sub = PermGroup.ofOrder(n, eg.stabiliserGens(1).map { it.copyOf(n) }, g.order.divide(java.math.BigInteger.valueOf(l0.orbit.size.toLong())))
            lastRepsNormal = false; lastStabBlock = l0.point - n
            return sub to l0.orbit.map { l0.rep(it).copyOf(n) }
        }
        if (count > maxCosets) throw TooManyCosets(count)
        lastRepsNormal = true
        val kernelGens = eg.stabiliserGens(lv.size).map { it.copyOf(n) }
        val kernel = PermGroup.ofOrder(n, kernelGens, g.order.divide(java.math.BigInteger.valueOf(count))).withFewGenerators()
        // coset representatives: products u_{L-1} ... u_0 over the block levels (each coset of the kernel once)
        var reps = listOf(Perms.id(n + nb))
        for (i in lv.indices.reversed()) {
            val l = lv[i]
            val next = ArrayList<IntArray>(reps.size * l.orbit.size)
            for (r in reps) for (pt in l.orbit) next.add(Perms.mul(r, l.rep(pt)))
            reps = next
        }
        return kernel to reps.map { it.copyOf(n) }
    }

    companion object {
        /** automorphism pruning in isoTransitiveBody (LUKS_AUTPRUNE=0 disables; tests toggle it) */
        @JvmField var autPruneOn: Boolean = dialysis.util.Flags.on("LUKS_AUTPRUNE")
        /** LUKS_FUNC=0 disables the function-orbit step of the pair driver (edgeSetIso). */
        @JvmField var funcOn: Boolean = dialysis.util.Flags.on("LUKS_FUNC")
        /** LUKS_WREATH_LOCAL=0: the full-wreath case on all n points (old path) instead of block 0 (wreathFullLocal). */
        @JvmField var wreathLocalOn: Boolean = dialysis.util.Flags.on("LUKS_WREATH_LOCAL")
        @JvmField var wreathLocalHits: Long = 0
        /** Component step: largest local orbit enumerated before declining (2026-11-24: 100k ran > 30 min on parz-m110
         *  merge round 2; a decline hands the orbit to Luks, exact either way). LUKS_COMP_ORBIT_MAX. */
        @JvmField var compOrbitMax: Int = System.getenv("LUKS_COMP_ORBIT_MAX")?.toIntOrNull() ?: 2000
        /** Component step: total pair images per step before declining (LUKS_COMP_WORK_MAX; 2026-11-24, parz-m110: the
         *  orbit cap alone still let one step run > 30 min with thousands of kernel generators). */
        @JvmField var compWorkMax: Long = System.getenv("LUKS_COMP_WORK_MAX")?.toLongOrNull() ?: 20_000_000L
        /** function-orbit steps applied (tests) */
        @JvmField var funcHits: Long = 0
        /** of which case (iii) (tests) */
        @JvmField var funcCase3Hits: Long = 0
        /** function step: small-window path when |K^(A u B)| <= this (LUKS_FUNC_SMALLU, 0 disables; 2026-11-25) */
        @JvmField var smallUMax: Int = System.getenv("LUKS_FUNC_SMALLU")?.toIntOrNull() ?: 5040
        @JvmField var smallUHits: Long = 0
        /** function step: direct small-window route (LUKS_FUNC_DIRECT=0 disables; 2026-11-25) */
        @JvmField var funcDirectOn: Boolean = dialysis.util.Flags.on("LUKS_FUNC_DIRECT")
        @JvmField var funcExactOn: Boolean = dialysis.util.Flags.on("LUKS_FUNC_EXACT")
        @JvmField var funcBatchOn: Boolean = dialysis.util.Flags.on("LUKS_FUNC_BATCH")
        @JvmField var funcBatchHits: Long = 0
        @JvmField var funcExactHits: Long = 0
        @JvmField var funcDirectHits: Long = 0
        /** ... and |A u B| <= this (LUKS_FUNC_SMALLU_PTS) */
        @JvmField var smallUPts: Int = System.getenv("LUKS_FUNC_SMALLU_PTS")?.toIntOrNull() ?: 10
        /** function step: adjusted generators kept (LUKS_FUNC_KEEP, <= 0 keeps all; the rest come from random elements) */
        @JvmField var funcKeepAdj: Int = System.getenv("LUKS_FUNC_KEEP")?.toIntOrNull() ?: 24
        /** LUKS_COMP=0 disables the component step of the pair driver */
        @JvmField var compOn: Boolean = dialysis.util.Flags.on("LUKS_COMP")
        @JvmField var compHits: Long = 0
        /** Call budget for new instances (measurements only; default unlimited). */
        @JvmStatic var defaultMaxCalls: Long = Long.MAX_VALUE
        /** Wall-clock deadline (epoch ms) checked every 64 calls, same exception (measurements only; default none). */
        @JvmStatic var defaultDeadlineMs: Long = Long.MAX_VALUE

        /**
         * Stab_P(E) for a set [edges] of unordered pairs of points (the L1 cut), without the pair action on all of V:
         * (1) restrict P to U = P-closure of the endpoints (the kernel of P -> P^U fixes E pointwise);
         * (2) refine: colour a in U by (K-orbit of a, multiset of K-orbits of its E-neighbours) -- Stab_P(E)-invariant --
         *     and replace K by its string stabiliser (Luks on U only) until the colouring no longer splits a K-orbit;
         * (3) Luks on U u Omega with Omega = K-orbits of the E-pairs (much smaller than the P-orbits after (2));
         * (4) lift to P. Exact: Stab_P(E) <= K at every step, so Stab_K(E) = Stab_P(E).
         */
        fun edgeSetStabiliser(p: PermGroup, edges: List<IntArray>, maxCosets: Long = 100_000, log: (String) -> Unit = {}): Pair<PermGroup, LuksIso> {
            val (c, l) = edgeSetIso(p, edges, edges, maxCosets, log = log)
            return c!!.group to l
        }

        /**
         * Two-sided version: { g in P : E1^g = E2 } as a coset of Stab_P(E1), or null. Same driver as above with
         * x from E1 and y from E2. Invariant: the answer is { k sigma : k in K, E1^k = E2s } with E2s = E2^(sigma^-1)
         * (g = k sigma maps E1 to E2 iff k maps E1 to E2^(sigma^-1)); each Luks step returns H rho inside K, and the new
         * state is K := H, sigma := rho sigma.
         */
        fun edgeSetIso(p: PermGroup, e1: List<IntArray>, e2: List<IntArray>, maxCosets: Long = 100_000,
                       windowCache: MutableMap<List<Int>, WindowChain>? = null, needGroup: Boolean = true,
                       log: (String) -> Unit = {}): Pair<Coset?, LuksIso> {
            val n = p.n; val l = LuksIso(maxCosets)
            if (e1.size != e2.size) return null to l
            val inU = BooleanArray(n); val uList = ArrayList<Int>()
            for (e in e1 + e2) for (a in e) if (!inU[a]) { inU[a] = true; uList.add(a) }
            var i0 = 0
            // p.perms, not p.generators (2026-11-24: the dense view built an n-array per sparse generator per point, hj3 regression)
            val pg = p.perms
            while (i0 < uList.size) { val a = uList[i0++]; for (g in pg) { val b = g[a]; if (!inU[b]) { inU[b] = true; uList.add(b) } } }
            val u = uList.sorted().toIntArray(); val nu = u.size   // sorted: local indices = positions, same for every call with this U
            val loc = IntArray(n) { -1 }; for (j in u.indices) loc[u[j]] = j
            // memory (2026-10-12, A5 coset loops): P restricted to U is the same for every call with the same P and U --
            // the caller may pass a cache; the restriction is a Schreier-Sims on all of P's points with full transversals
            val uc = windowCache?.getOrPut(u.toList()) { WindowChain.of(p, u) } ?: WindowChain.of(p, u)
            log("U = ${nu} points, |P^U| = ${uc.kw.order}")
            val all = IntArray(nu) { it }
            fun key(a: Int, b: Int) = minOf(a, b).toLong() * nu + maxOf(a, b)
            val e1Keys = HashSet<Long>(); for (e in e1) e1Keys.add(key(loc[e[0]], loc[e[1]]))
            val e2l = e2.map { intArrayOf(loc[it[0]], loc[it[1]]) }
            var k = uc.kw; var sigma = Perms.id(nu)
            fun e2sKeys(): HashSet<Long> { val si = Perms.inv(sigma); return e2l.map { key(si[it[0]], si[it[1]]) }.toHashSet() }
            fun adjOf(keys: Set<Long>): Array<ArrayList<Int>> {
                val adj = Array(nu) { ArrayList<Int>() }
                for (kk in keys) { val a = (kk / nu).toInt(); val b = (kk % nu).toInt(); adj[a].add(b); adj[b].add(a) }
                return adj
            }
            /** refine by string isomorphisms on U; false = no element maps E1 to E2s */
            fun refine(): Boolean {
                while (true) {
                    val e2s = e2sKeys(); if (e2s.size != e1Keys.size) return false
                    val adj1 = adjOf(e1Keys); val adj2 = adjOf(e2s)
                    val orb = k.orbits()
                    val keyOf = HashMap<List<Int>, Int>()
                    val x = IntArray(nu) { a -> keyOf.getOrPut(listOf(orb[a]) + adj1[a].map { orb[it] }.sorted()) { keyOf.size } }
                    val y = IntArray(nu) { a -> keyOf.getOrPut(listOf(orb[a]) + adj2[a].map { orb[it] }.sorted()) { keyOf.size } }
                    val nOrb = orb.distinct().size
                    if (keyOf.size == nOrb) return true   // one colour per K-orbit on both sides: every k qualifies
                    val c = l.iso(Coset(k, Perms.id(nu)), all, x, y) ?: return false
                    k = c.group; sigma = Perms.mul(c.rep, sigma)
                    log("refine: $nOrb -> ${keyOf.size} colours, |K| = ${k.order}")
                }
            }
            if (!refine()) return null to l
            /*
             * Function-orbit step (2026-11-23, par after the GF(2) step; LUKS_FUNC=0 disables). Target orbit O of pairs
             * between two K-orbits A, B of points, with X = E1 n O the graph of a map F: A -> B onto B (every a in A in
             * exactly one pair of X). Applies when (i) the fibre partition of F is K-invariant, so every s in K induces
             * beta_s on B (beta_s(F(a)) = F(s(a))), and (ii) for every generator s, c_s = beta_s o s^-1 on B lies in
             * M = K_(A)^B (the pointwise stabiliser of A, acting on B). Then s' = c_s-lift after s fixes F; K = Stab(F) K_(A)
             * and Stab(F) n K_(A) = K_(A u B), so |Stab(F)| = |K| / |M| (built to that known order, exact). The image
             * Y = E2s n O is reached by h in K_(A) with h = F' o F^-1 on B (F' the map of Y; its fibres must equal F's, else
             * no element maps X to Y); if that permutation is not in M the step does not apply (Luks on O as before).
             * On par: K induces Sym(28) or Sym(56) on B and M = K^B (direct product on A u B), where Luks meets a giant.
             * Returns 1 done, 0 not applicable, -1 no isomorphism.
             */
            fun functionStep(o: List<IntArray>, e2b: Set<Long>): Int {
                val t0 = System.currentTimeMillis()
                val orb = k.orbits()
                if (o.any { orb[it[0]] == orb[it[1]] }) { log("function step declined (${o.size}): pairs inside one K-orbit"); return 0 }
                val cls = HashSet<Int>(); for (pe in o) { cls.add(orb[pe[0]]); cls.add(orb[pe[1]]) }
                if (cls.size != 2) { log("function step declined (${o.size}): ${cls.size} point orbits"); return 0 }
                val (c1, c2) = cls.toList()
                val X = o.filter { key(it[0], it[1]) in e1Keys }; val Y = o.filter { key(it[0], it[1]) in e2b }
                // both orientations (a bijection is a map either way; the giant side can be A or B)
                fun core(gK: PermGroup, NN: Int, A: IntArray, B: IntArray, F: IntArray, Fp: IntArray, label: String): Int {
                    val fibRep = IntArray(NN) { -1 }; for (a in A) if (fibRep[F[a]] < 0) fibRep[F[a]] = a
                    // beta_s per generator; the fibre partition of F must be K-invariant (checked first: the "no map"
                    // answers below rely on it)
                    fun betaOf(s: IntArray): IntArray? { val r = IntArray(NN) { it }
                        for (b in B) r[b] = F[s[fibRep[b]]]
                        for (a in A) if (F[s[a]] != r[F[a]]) return null
                        return r }
                    val gl = gK.generators
                    val betas = ArrayList<IntArray>(gl.size); for (s in gl) betas.add(betaOf(s) ?: run { log("function step declined (${o.size}): fibres of F not K-invariant"); return 0 })
                    // beta = F' o F^-1 on B (F' constant on F's fibres and bijective on B, else no map)
                    val beta = IntArray(NN) { it }; val seenB = BooleanArray(NN)
                    for (a in A) { val b = F[a]; val t = Fp[fibRep[b]]; if (Fp[a] != t) return -1; beta[b] = t }
                    for (b in B) { if (seenB[beta[b]]) return -1; seenB[beta[b]] = true }
                    // M = K_(A)^B
                    val memOn = System.getenv("LUKS_FUNC_MEM") == "1"
                    fun mem(tag: String) { if (memOn) { System.gc(); val r = Runtime.getRuntime()
                        System.err.println("FUNCMEM $tag used=${(r.totalMemory() - r.freeMemory()) shr 20}MB gens=${gl.size} NN=$NN |A|=${A.size} |B|=${B.size} levels=${gK.levels.size} trans=${gK.levels.sumOf { it.orbit.size }}") } }
                    mem("start")
                    val locB = IntArray(NN) { -1 }; for (i in B.indices) locB[B[i]] = i
                    /*
                     * Small window (2026-11-25, Z3 m96: |A| = |B| = 3 with K on 7014 points, 5883 generators; the three
                     * chains below cost ~750 MB and the step ran out of heap). If K^(A u B) has at most smallUMax elements,
                     * enumerate it with one explicit preimage in K per element (breadth-first over the generators): M is
                     * read off it and liftB returns a preimage (in K_(A), since it fixes A pointwise). K_(A u B) is not
                     * built: commit completes Stab(F) from adjusted random elements (uniform in Stab(F)). LUKS_FUNC_SMALLU=0
                     * disables; exact either way (commit builds Stab(F) to its known order).
                     */
                    val small: HashMap<List<Int>, IntArray>? = run {
                        val cap = smallUMax; if (cap <= 0 || A.size + B.size > smallUPts) return@run null
                        val U = A + B; val uIdx = HashMap<Int, Int>(); for ((i, q) in U.withIndex()) uIdx[q] = i
                        val id = List(U.size) { it }; val pre = HashMap<List<Int>, IntArray>(); pre[id] = Perms.id(NN)
                        val queue = ArrayDeque<List<Int>>(); queue.add(id)
                        while (queue.isNotEmpty()) { val e = queue.removeFirst(); val pe = pre.getValue(e)
                            for (g in gl) { val e2 = List(U.size) { j -> uIdx[g[U[e[j]]]] ?: return@run null }
                                if (e2 !in pre) { if (pre.size >= cap) return@run null; pre[e2] = Perms.mul(pe, g); queue.add(e2) } } }
                        pre }
                    val mKeys: HashMap<List<Int>, List<Int>>? = small?.let { sm -> HashMap<List<Int>, List<Int>>().also { mk ->
                        for (e in sm.keys) if ((0 until A.size).all { e[it] == it }) mk[List(B.size) { e[A.size + it] - A.size }] = e } }
                    var wcA0: WindowChain? = null
                    val wcB: WindowChain? = if (small != null) null else {
                        val wcA = WindowChain.of(gK, A); wcA0 = wcA
                        mem("wcA kb.levels=${wcA.kb.levels.size} kb.gens=${wcA.kb.generators.size}")
                        // (2026-11-26) K_(A) = wcA's kernel (its chain as is; was a randomised rebuild from the same generators)
                        val kA = if (funcExactOn) wcA.kernel else { val (kaGens, kaOrder) = wcA.liftGens(PermGroup.of(A.size, emptyList()))
                            PermGroup.ofOrder(NN, kaGens.filter { !Perms.isId(it) }, kaOrder) }
                        mem("kA gens=${kA.perms.size} levels=${kA.levels.size}")
                        WindowChain.of(kA, B).also { mem("wcB kb.levels=${it.kb.levels.size}") } }
                    val mOrder: java.math.BigInteger = wcB?.kw?.order ?: java.math.BigInteger.valueOf(mKeys!!.size.toLong())
                    if (small != null) { smallUHits++; mem("small |K^U|=${small.size} |M|=$mOrder") }
                    // K_(A u B): from wcB (old path), or one base change of K to A u B (small path; Stab(F) = <K_(A u B),
                    // adjusted elements>, index |K^U| / |M|; without these strong generators commit rebuilt a 2635-level
                    // chain from random elements, pcon-K4-m40 4 -> 4 steps 0.3 s -> 17 s)
                    fun kerAB0(): List<IntArray> = (wcB?.liftGens(PermGroup.of(B.size, emptyList()))?.first
                        ?: WindowChain.of(gK, A + B).let { wu -> wu.liftGens(PermGroup.of(A.size + B.size, emptyList())).first }
                        ).filter { !Perms.isId(it) }
                    fun liftB(p: IntArray): IntArray? { val pl = IntArray(B.size) { locB[p[B[it]]] }
                        if (wcB == null) return mKeys!![pl.toList()]?.let { small!!.getValue(it) }
                        return if (pl in wcB.kw) wcB.lift(pl) else null }
                    val Xk = X.map { key(it[0], it[1]) }.toHashSet()
                    fun fixesX(g: IntArray) = Xk.all { kk -> key(g[(kk / nu).toInt()], g[(kk % nu).toInt()]) in Xk }
                    /** build Stab(F) to [target] from [gens] (+ adjusted random elements), set sigma := rep * sigma, check */
                    fun commit(gens0: List<IntArray>, target: java.math.BigInteger, rep: IntArray, adj: (IntArray) -> IntArray?, what: String, extra0: Int = 0, built: PermGroup? = null): Int {
                        // block mode (label non-empty): Stab of the block map, checked on F (X itself is solved later)
                        check((gens0 + (built?.generators ?: emptyList())).all { g -> if (label.isEmpty()) fixesX(g) else A.all { a -> F[g[a]] == g[F[a]] } }) { "function step ($what): a generator moves X" }
                        val rnd = java.util.Random(7L * nu + A.size)
                        var newK: PermGroup? = built; var extra = extra0
                        if (built != null) check(built.order == target) { "function step ($what): assembled order ${built.order} != $target" }
                        while (newK == null) {
                            val gens = gens0 + List(extra) { adj(gK.randomElement(rnd)) ?: error("function step ($what): random element not adjustable") }
                            newK = try { PermGroup.ofOrder(NN, gens, target, maxRounds = 20 * nu + 2000) } catch (e: IllegalStateException) { null }
                            extra = if (extra == 0) 20 else extra * 4; if (extra > 20000) error("function step ($what): Stab(F) not reached")
                        }
                        val sigma0 = sigma
                        for (r in listOf(rep, Perms.inv(rep))) {
                            sigma = Perms.mul(r.copyOf(nu), sigma0)
                            val ok = if (label.isEmpty()) { val e2n = e2sKeys(); o.all { pe -> val kk = key(pe[0], pe[1]); (kk in e1Keys) == (kk in e2n) } }
                                     else A.all { a -> Fp[r[a]] == r[F[a]] }
                            if (ok) {
                                k = if (NN == nu) newK!! else PermGroup.ofOrder(nu, newK!!.generators.map { it.copyOf(nu) }.filter { !Perms.isId(it) }, newK!!.order); funcHits++; if (what.startsWith("fibre action")) funcCase3Hits++
                                log("function orbit ${o.size} pairs ($label${A.size} -> ${B.size}, $what): |K| = ${k.order} (${(System.currentTimeMillis() - t0) / 1000.0}s)")
                                return 1 }
                        }
                        sigma = sigma0; error("function step ($what): representative check failed")
                    }
                    /*
                     * Case (iii) (2026-11-24, par): the fibre action beta(K) (on B via F) is larger than K^B, M = K^B (so
                     * K acts on (fibres, B) as beta(K) x K^B), and K^B <= beta(K). Stab(F) = preimage of the diagonal of
                     * K^B, order |K| / |beta(K)|: for each generator s, lift t = s|B through the fibre action and correct
                     * its B-part in K_(A); the kernel of the fibre action, B-part corrected. Representative: g_B = id and
                     * fibre action beta^-1 (fibre F^-1(b) -> F'^-1(b)); if that is not in beta(K), no element maps X to Y.
                     */
                    fun case3(): Int {
                        val kBord = WindowChain.of(gK, B).orderW
                        if (kBord != mOrder) { log("function step declined (${o.size}): M < K^B"); return 0 }
                        val nB = B.size
                        val kExt = gK.extendedAction(NN + nB) { g -> IntArray(NN + nB) { i -> if (i < NN) g[i] else NN + locB[F[g[fibRep[B[i - NN]]]]] } }
                        mem("case3 kExt")
                        val wcF = WindowChain.of(kExt, IntArray(nB) { NN + it }); val bK = wcF.kw
                        mem("case3 wcF levels=${wcF.kb.levels.size}")
                        fun loc(p: IntArray) = IntArray(nB) { locB[p[B[it]]] }
                        fun fixB(g: IntArray): IntArray? { val gi = Perms.inv(g); val c = IntArray(NN) { it }; for (b in B) c[b] = gi[b]; return liftB(c)?.let { Perms.mul(g, it) } }
                        fun adj3(sg: IntArray): IntArray? { val t = loc(sg); if (t !in bK) return null
                            val gt = wcF.lift(t).copyOf(NN); val gti = Perms.inv(gt)
                            val c = IntArray(NN) { it }; for (b in B) c[b] = sg[gti[b]]          // c_B = t o rho^-1
                            return liftB(c)?.let { Perms.mul(gt, it) } }
                        val gens = ArrayList<IntArray>()
                        // every generator must be adjustable; only funcKeepAdj adjusted ones are kept (2026-11-25, Z3 m96:
                        // keeping all doubled K's generators, 5865 -> 11158, and the next step ran out of heap)
                        val keep3 = funcKeepAdj; var kept3 = 0
                        for ((i, sg) in gl.withIndex()) { val a = adj3(sg) ?: run { log("function step declined (${o.size}): K^B not inside beta(K) (generator $i)"); return 0 }
                            if (!Perms.isId(a) && (keep3 <= 0 || kept3 < keep3)) { gens.add(a); kept3++ } }
                        val thinned3 = keep3 > 0 && gl.size > keep3
                        for (k0 in wcF.liftGens(PermGroup.of(nB, emptyList())).first) { val a = fixB(k0.copyOf(NN)) ?: error("function step (iii): kernel element B-part not in M"); if (!Perms.isId(a)) gens.add(a) }
                        val betaInv = Perms.inv(beta); val pi0 = loc(betaInv)
                        if (pi0 !in bK) return -1
                        val rep = fixB(wcF.lift(pi0).copyOf(NN)) ?: error("function step (iii): representative B-part not in M")
                        /*
                         * Exact assembly (2026-11-26, Z3 m96: the randomised build took ~110 s per case (iii) step). Stab(F)
                         * = {g : beta_g = g|B}. Its restriction to B is K^B (adj3 reaches every t in K^B <= beta(K)), and its
                         * pointwise stabiliser of B is K_(B) n ker beta = (ker beta)_(B) (wcF's kernel, base-changed to B,
                         * restricted to the NN points). Chain: K^B's levels (strong generators lifted, adj3) then that kernel;
                         * order |K^B| |(ker beta)_(B)|, checked against |K| / |beta(K)| in commit.
                         */
                        if (funcExactOn) {
                            val wcBk = WindowChain.of(gK, B)
                            val kerFB = PermGroup.restrictTo(WindowChain.of(wcF.kernel, B).kernel, NN)
                            val memo = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
                            val sLevels = wcBk.kw.levels.map { lv -> B[lv.point] to PermGroup.distinctGens(listOf(lv)).map { (hh, _) -> memo.getOrPut(hh) {
                                val q = Perm.of(adj3(wcBk.lift(hh.toArray())) ?: error("function step (iii): lifted generator not adjustable")); q to q.inverse() } } }
                            funcExactHits++
                            return commit(emptyList(), gK.order.divide(bK.order), rep, { null }, "fibre action |beta(K)| = ${bK.order}, |K^B| = $kBord, exact",
                                built = PermGroup.extendByKernel(NN, sLevels, kerFB))
                        }
                        return commit(gens + kerAB0(), gK.order.divide(bK.order), rep, ::adj3, "fibre action |beta(K)| = ${bK.order}, |K^B| = $kBord", if (thinned3) 20 else 0)
                    }
                    /*
                     * Direct small window (2026-11-25, Z3 m96; LUKS_FUNC_DIRECT=0 disables). U = A u B, K^U enumerated above
                     * with a preimage per element. g in K maps graph(F) to graph(F') iff its restriction e = g|U does, so
                     *   Stab_K(F) = < K_(U), preimages of Stab_{K^U}(F) >, order |K| / |K^U| * |Stab_{K^U}(F)|,
                     * a representative is the preimage of any e with e(F) = F', and if there is none no element maps X to Y.
                     * Covers cases (i)-(iii) at once; one base change (K_(U)), no adjusted generators, no fibre chain. The
                     * generators of the new K are K_(U)'s strong generators plus |Stab_{K^U}(F)| preimages (no doubling).
                     */
                    if (small != null && funcDirectOn) {
                        val U = A + B; val uIdx = HashMap<Int, Int>(); for ((i, q) in U.withIndex()) uIdx[q] = i
                        fun maps(e: List<Int>, G: IntArray) = A.indices.all { i -> G[U[e[i]]] == U[e[uIdx.getValue(F[A[i]])]] }
                        val stab = small.keys.filter { maps(it, F) }
                        val e0 = small.keys.firstOrNull { maps(it, Fp) } ?: run { log("function orbit ${o.size} pairs (${A.size} -> ${B.size}, small window): no element maps X to Y"); return -1 }
                        val wu = WindowChain.of(gK, U)
                        val kerU = wu.liftGens(PermGroup.of(U.size, emptyList())).first.filter { !Perms.isId(it) }
                        mem("direct |K^U|=${small.size} |Stab^U|=${stab.size} kerU=${kerU.size}")
                        val target = gK.order.divide(java.math.BigInteger.valueOf(small.size.toLong())).multiply(java.math.BigInteger.valueOf(stab.size.toLong()))
                        val stabPre = stab.map { small.getValue(it) }
                        // (2026-11-26) exact assembly: Stab(F) = lift of Stab_{K^U}(F) through K_(U)'s chain (liftCoset, no
                        // randomised rebuild of K's chain; Z3 m96 ~6.6 s per step). LUKS_FUNC_EXACT=0: the ofOrder build below.
                        if (funcExactOn) {
                            val hw = PermGroup.of(U.size, stab.map { it.toIntArray() }.filter { !Perms.isId(it) })
                            val stabK = if (hw.order == java.math.BigInteger.ONE) wu.kernel else wu.liftCoset(hw, Perms.id(U.size)).group
                            funcDirectHits++; funcExactHits++
                            return commit(emptyList(), target, wu.lift(e0.toIntArray()), { null }, "small window |K^U| = ${small.size}, |Stab^U| = ${stab.size}, exact", built = stabK)
                        }
                        val rr = java.util.Random(31L * NN + A.size)
                        fun adjD(r: IntArray): IntArray? { val e = List(U.size) { j -> uIdx[r[U[j]]] ?: return null }
                            val pe = small[e] ?: return null
                            return Perms.mul(Perms.mul(r, Perms.inv(pe)), stabPre[rr.nextInt(stabPre.size)]) }
                        funcDirectHits++
                        return commit(kerU + stabPre.filter { !Perms.isId(it) }, target, small.getValue(e0), ::adjD,
                            "small window |K^U| = ${small.size}, |Stab^U| = ${stab.size}")
                    }
                    val h = liftB(beta) ?: run { log("function step: F' o F^-1 not in M (|M| = $mOrder), trying case (iii)"); return case3() }
                    // (2026-11-25) every generator must be adjustable (condition (ii)), but only a few adjusted ones are kept
                    // (Z3 m96: 5883 adjusted generators held ~165 MB and made Stab(F) a 5883-generator group); commit gets
                    // adjusted random elements as well, uniform in Stab(F), and builds it to its known order
                    val keepAdj = funcKeepAdj; val adjusted = ArrayList<IntArray>(minOf(gl.size, maxOf(keepAdj, 0) + 1))
                    fun adjust(s: IntArray, bs: IntArray): IntArray? { val si = Perms.inv(s); val cs = IntArray(NN) { it }; for (b in B) cs[b] = bs[si[b]]
                        return liftB(cs)?.let { Perms.mul(s, it) } }
                    for ((i, s) in gl.withIndex()) { if (memOn && i % 200 == 0) mem("adjust $i"); val a = adjust(s, betas[i]) ?: run {
                        if (System.getenv("LUKS_FUNC_DIAG") == "1") {
                            val wcBk = WindowChain.of(gK, B); val kB = wcBk.kw
                            val inKB = betas.count { bs -> IntArray(B.size) { locB[bs[B[it]]] } in kB }
                            val nAdj = gl.indices.count { adjust(gl[it], betas[it]) != null }
                            System.err.println("FUNCDIAG |O|=${o.size} |K^A|=${WindowChain.of(gK, A).orderW} |K^B|=${kB.order} |M|=$mOrder index=${kB.order.divide(mOrder)} betas in K^B: $inKB/${gl.size}; adjustable: $nAdj/${gl.size}")
                        }
                        log("function step: generator $i not adjustable, |M| = $mOrder, trying case (iii)"); return case3() }; if (!Perms.isId(a) && (keepAdj <= 0 || adjusted.size < keepAdj)) adjusted.add(a) }
                    val thinned = keepAdj > 0 && gl.size > keepAdj || small != null
                    /*
                     * Exact assembly (2026-11-26, Z3 m96: the randomised build in commit took 20-200 s per large orbit).
                     * K = Stab(F) K_(A) gives Stab(F)^A = K^A, and Stab(F) n K_(A) = K_(A u B). So Stab(F) has the A-levels
                     * of K^A (each strong generator lifted to K and adjusted to fix F; the adjustment lies in K_(A), so the
                     * level orbits are those of K^A) followed by the chain of K_(A u B) (wcB's kernel), order |K| / |M|.
                     */
                    val wcA = wcA0
                    if (funcExactOn && wcA != null && wcB != null && wcA.kw.levels.isNotEmpty()) {
                        val memo = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
                        val sLevels = wcA.kw.levels.map { lv -> A[lv.point] to PermGroup.distinctGens(listOf(lv)).map { (hh, _) -> memo.getOrPut(hh) {
                            val r = wcA.lift(hh.toArray()); val q = Perm.of(adjust(r, betaOf(r)!!) ?: error("function step: lifted generator not adjustable")); q to q.inverse() } } }
                        val stabK = PermGroup.extendByKernel(NN, sLevels, wcB.kernel)
                        funcExactHits++
                        return commit(emptyList(), gK.order.divide(mOrder), h, { null }, "|M| = $mOrder, exact", built = stabK)
                    }
                    return commit(adjusted + kerAB0(), gK.order.divide(mOrder), h, { r -> adjust(r, betaOf(r)!!) }, "|M| = $mOrder", if (thinned) 20 else 0)
                }
                fun orient(ca: Int, cb: Int): Int {
                    val A = (0 until nu).filter { orb[it] == ca }.toIntArray(); val B = (0 until nu).filter { orb[it] == cb }.toIntArray()
                    fun fn(S: List<IntArray>): IntArray? { val f = IntArray(nu) { -1 }
                        for (pe in S) { val a = if (orb[pe[0]] == ca) pe[0] else pe[1]; val b = if (a == pe[0]) pe[1] else pe[0]; if (f[a] >= 0) return null; f[a] = b }
                        if (A.any { f[it] < 0 }) return null
                        val hit = BooleanArray(nu); for (a in A) hit[f[a]] = true; if (B.any { !hit[it] }) return null
                        return f }
                    val F = fn(X) ?: return 0
                    val Fp = fn(Y) ?: return -1
                    return core(k, nu, A, B, F, Fp, "")
                }
                /*
                 * Block-level map (2026-11-24, par: X = disjoint 8-cycles joining a 4-block of A to a 4-block of B, the two
                 * block systems permuted independently by K). The components of X cut A and B into parts; if the B-parts
                 * form a K-invariant partition, X induces a map F from A onto the B-parts (block points of an extended
                 * action of K); the function step (core) on that map couples the two block systems. X itself is then
                 * left to the next pass (component step). Skipped when K already preserves the block map.
                 */
                fun blockOrient(ca: Int, cb: Int): Int {
                    val nbr = HashMap<Int, ArrayList<Int>>(); for (pe in X) { nbr.getOrPut(pe[0]) { ArrayList() }.add(pe[1]); nbr.getOrPut(pe[1]) { ArrayList() }.add(pe[0]) }
                    fun compsOf(S: List<IntArray>): IntArray { val c = IntArray(nu) { -1 }; val nb2 = HashMap<Int, ArrayList<Int>>()
                        for (pe in S) { nb2.getOrPut(pe[0]) { ArrayList() }.add(pe[1]); nb2.getOrPut(pe[1]) { ArrayList() }.add(pe[0]) }
                        var id = 0; for (v0 in nb2.keys.sorted()) if (c[v0] < 0) { c[v0] = id; val st = ArrayDeque<Int>(); st.add(v0)
                            while (st.isNotEmpty()) { val v = st.removeFirst(); for (w in nb2[v]!!) if (c[w] < 0) { c[w] = id; st.add(w) } }; id++ }
                        return c }
                    val A = (0 until nu).filter { orb[it] == ca }.toIntArray(); val B = (0 until nu).filter { orb[it] == cb }.toIntArray()
                    val cx = compsOf(X); val cy = compsOf(Y)
                    if (A.any { cx[it] < 0 } || B.any { cx[it] < 0 }) return 0
                    // B-parts as blocks (ids by X's components); Y must cut B the same way
                    val bid = HashMap<Int, Int>(); val bOf = IntArray(nu) { -1 }; for (b in B) bOf[b] = bid.getOrPut(cx[b]) { bid.size }
                    val nbB = bid.size; if (nbB < 2 || nbB == B.size) return 0
                    val bMem = Array(nbB) { ArrayList<Int>() }; for (b in B) bMem[bOf[b]].add(b)
                    if (bMem.any { it.size != bMem[0].size }) return 0
                    for (g in k.generators) for (m in bMem) { val t = bOf[g[m[0]]]; if (m.any { bOf[g[it]] != t }) return 0 }
                    run { val mp = HashMap<Int, Int>(); for (b in B) { val q = mp.getOrPut(cy[b]) { bOf[b] }; if (q != bOf[b]) return -1 } }
                    val NN = nu + nbB
                    val F = IntArray(NN) { -1 }; val Fp = IntArray(NN) { -1 }
                    val compB = HashMap<Int, Int>(); for (b in B) compB[cx[b]] = bOf[b]
                    val compBy = HashMap<Int, Int>(); for (b in B) compBy[cy[b]] = bOf[b]
                    for (a in A) { F[a] = nu + (compB[cx[a]] ?: return 0); Fp[a] = nu + (compBy[cy[a]] ?: return -1) }
                    val kExt = k.extendedAction(NN) { g -> IntArray(NN) { i -> if (i < nu) g[i] else nu + bOf[g[bMem[i - nu][0]]] } }
                    if (A.all { F[it] == Fp[it] } && kExt.generators.all { g -> A.all { a -> F[g[a]] == g[F[a]] } }) return 0   // already coupled
                    return core(kExt, NN, A, IntArray(nbB) { nu + it }, F, Fp, "blocks ${bMem[0].size}: ")
                }
                var r = orient(c1, c2); if (r == 0) r = orient(c2, c1)
                if (r == 0 && LuksIso.compOn) { r = blockOrient(c1, c2); if (r == 0) r = blockOrient(c2, c1) }
                if (r == 0) log("function step declined (${o.size}) in both orientations (|X| = ${X.size})")
                if (r == 0 && System.getenv("LUKS_FUNC_DIAG") == "1") {
                    val nbr = HashMap<Int, MutableSet<Int>>(); for (pe in X) { nbr.getOrPut(pe[0]) { HashSet() }.add(pe[1]); nbr.getOrPut(pe[1]) { HashSet() }.add(pe[0]) }
                    val degs = nbr.values.groupingBy { it.size }.eachCount()
                    // classes of equal neighbourhoods; K2,2-type if every class of size d has a neighbourhood that is a class
                    val cls2 = nbr.keys.groupBy { nbr[it]!! }
                    val isBlocks = cls2.all { (nb, mem) -> cls2[mem.toSet()]?.toSet() == nb }
                    val part = HashMap<Int, Int>(); cls2.values.forEachIndexed { i, mem -> for (v in mem) part[v] = i }
                    val inv = k.generators.all { g -> cls2.values.all { mem -> mem.map { part[g[it]] }.toSet().size == 1 } }
                    val seenC = HashSet<Int>(); val lens = ArrayList<Int>()
                    for (v0 in nbr.keys) if (seenC.add(v0)) { var len = 1; val st = ArrayDeque<Int>(); st.add(v0)
                        while (st.isNotEmpty()) { val v = st.removeFirst(); for (w in nbr[v]!!) if (seenC.add(w)) { len++; st.add(w) } }; lens.add(len) }
                    val orbK = k.orbits()
                    // A-side K-blocks of size 2? pairs (a, a') swapped together: neighbours of a and the block partner
                    System.err.println("FUNCDIAG3 cycle vertex counts ${lens.groupingBy { it }.eachCount()}; point orbits ${nbr.keys.map { orbK[it] }.toSet().size}")
                    System.err.println("FUNCDIAG2 |O|=${o.size} |X|=${X.size} degrees=$degs neighbourhood classes=${cls2.size} sizes=${cls2.values.groupingBy { it.size }.eachCount()} blockBijection=$isBlocks K-invariant=$inv")
                }
                return r
            }
            /*
             * Component step (2026-11-24, par: X = 28 disjoint 8-cycles, K = Sym(28) on them; LUKS_COMP=0 disables).
             * Target orbit O; the connected components of X = E1 n O (as a graph on points) have equal size s <= 64, cover
             * the points of the K-orbits X meets, and their vertex sets form a K-invariant partition on which K acts as
             * Sym(r) (r = number of components, order checked = r!). N = kernel of that action (built exactly from the
             * extended action on component points); N's orbits on the component-local pairs lie inside components, so
             * Luks on N is cheap (no giant). Then:
             *  - types: T(i, j) = some element of K mapping C_i to C_j maps X_i to Y_j (orbit of X_i under
             *    Stab_K(C_i) restricted to C_i, transported by a lift of the transposition (i j));
             *  - representative: a perfect matching pi of T, its lift g_pi, then n in N with n then g_pi mapping X to Y
             *    (Luks on N^W); if that fails, pi composed with one transposition of same-type components; else declined;
             *  - stabiliser: all X_i of one type (else declined); Stab_N(X) plus witnesses of the transpositions (0 i)
             *    (Sym) or, if (0 1) has none, the 3-cycles (0 1 i) (Alt); any other failure: declined. Order
             *    |Stab_N(X)| * |Sym or Alt(r)|, built to that known order (exact); generators and representative checked.
             * Returns 1 done, 0 not applicable, -1 no isomorphism (only from the invariant-partition test).
             */
            fun componentStep(o: List<IntArray>, e2b: Set<Long>): Int {
                val t0 = System.currentTimeMillis()
                fun decline(why: String): Int { log("component step declined (${o.size}): $why"); return 0 }
                val X = o.filter { key(it[0], it[1]) in e1Keys }; val Y = o.filter { key(it[0], it[1]) in e2b }
                fun comps(S: List<IntArray>): IntArray { val c = IntArray(nu) { -1 }
                    val nbr = HashMap<Int, ArrayList<Int>>(); for (pe in S) { nbr.getOrPut(pe[0]) { ArrayList() }.add(pe[1]); nbr.getOrPut(pe[1]) { ArrayList() }.add(pe[0]) }
                    var id = 0
                    for (v0 in nbr.keys.sorted()) if (c[v0] < 0) { c[v0] = id; val st = ArrayDeque<Int>(); st.add(v0)
                        while (st.isNotEmpty()) { val v = st.removeFirst(); for (w in nbr[v]!!) if (c[w] < 0) { c[w] = id; st.add(w) } }; id++ }
                    return c }
                val cx = comps(X); val r = cx.max() + 1
                if (r < 2) return decline("one component")
                val members = Array(r) { ArrayList<Int>() }; for (v in 0 until nu) if (cx[v] >= 0) members[cx[v]].add(v)
                val sz = members[0].size; if (members.any { it.size != sz } || sz > 64) return decline("component sizes ${members.map { it.size }.toSet()}")
                val orb = k.orbits(); val orbSet = (0 until nu).filter { cx[it] >= 0 }.map { orb[it] }.toSet()
                if ((0 until nu).any { orb[it] in orbSet && cx[it] < 0 }) return decline("components do not cover their point orbits")
                val gl = k.generators
                for (g in gl) for (m in members) { val c0 = cx[g[m[0]]]; if (m.any { cx[g[it]] != c0 }) return decline("component partition not K-invariant") }
                val cy = comps(Y)
                // Y's partition must be the same (K-invariant partition): else no element maps X to Y
                run { val map = HashMap<Int, Int>(); for (v in 0 until nu) { if ((cx[v] < 0) != (cy[v] < 0)) return -1; if (cx[v] >= 0) { val q = map.getOrPut(cx[v]) { cy[v] }; if (q != cy[v]) return -1 } } }
                // Y's components named by X's component ids (same vertex sets)
                // component action
                val kExt = k.extendedAction(nu + r) { g -> IntArray(nu + r) { i -> if (i < nu) g[i] else nu + cx[g[members[i - nu][0]]] } }
                val wcC = WindowChain.of(kExt, IntArray(r) { nu + it })
                var fact = java.math.BigInteger.ONE; for (i in 2..r) fact = fact.multiply(java.math.BigInteger.valueOf(i.toLong()))
                if (wcC.kw.order != fact) return decline("K on components has order ${wcC.kw.order} < $r!")
                fun liftC(pi: IntArray): IntArray = wcC.lift(pi).copyOf(nu)
                val (nGens0, nOrder) = wcC.liftGens(PermGroup.of(r, emptyList()))
                val nG = PermGroup.ofOrder(nu, nGens0.map { it.copyOf(nu) }.filter { !Perms.isId(it) }, nOrder)
                // local pairs (inside one component) and N's extended action on them
                val local = o.filter { cx[it[0]] >= 0 && cx[it[0]] == cx[it[1]] }; val L = local.size
                val lid = HashMap<Long, Int>(L * 2); for ((j, pe) in local.withIndex()) lid[key(pe[0], pe[1])] = j
                fun extOf(g: IntArray) = IntArray(nu + L) { i -> if (i < nu) g[i] else nu + lid.getValue(key(g[local[i - nu][0]], g[local[i - nu][1]])) }
                val nExt = nG.extendedAction(nu + L) { extOf(it) }
                val wcN = WindowChain.of(nExt, IntArray(L) { nu + it }); val kwN = wcN.kw
                val xW = IntArray(L) { if (key(local[it][0], local[it][1]) in e1Keys) 1 else 0 }
                val e2bl = IntArray(L) { if (key(local[it][0], local[it][1]) in e2b) 1 else 0 }
                val allL = IntArray(L) { it }
                /** n in N with (n then g) mapping X to the target string tgt (on local pairs): the element, or null */
                fun solve(g: IntArray, tgt: IntArray): IntArray? { val ge = extOf(g)
                    val yW = IntArray(L) { tgt[ge[nu + it] - nu] }
                    val c = LuksIso(maxCosets).iso(Coset(kwN, Perms.id(L)), allL, xW, yW) ?: return null
                    return Perms.mul(wcN.lift(c.rep), ge).copyOf(nu) }
                // types: orbit of X_i under Stab_K(C_i)^{C_i}
                val compPts = members.map { it.toIntArray() }
                fun localSet(S: List<IntArray>, c: Int) = S.filter { cx[it[0]] == c }.map { key(it[0], it[1]) }.toHashSet()
                fun stabGens(i: Int): List<IntArray> { // lifts of generators of Stab_Sym(r)(i) and N's generators
                    val others = (0 until r).filter { it != i }
                    val gens = ArrayList<IntArray>()
                    if (others.size >= 2) { gens.add(liftC(IntArray(r) { it }.also { p -> p[others[0]] = others[1]; p[others[1]] = others[0] }))
                        gens.add(liftC(IntArray(r) { it }.also { p -> for (q in others.indices) p[others[q]] = others[(q + 1) % others.size] })) }
                    gens.addAll(nG.generators); return gens }
                fun imgSet(g: IntArray, S: Set<Long>) = S.map { kk -> key(g[(kk / nu).toInt()], g[(kk % nu).toInt()]) }.toHashSet()
                var work = 0L   // set-image work of this component step (pair images computed); over the budget: decline
                fun orbitOfLocal(i: Int, S: Set<Long>): List<Set<Long>> {
                    val gens = stabGens(i); val seen = HashSet<Set<Long>>(); val q = ArrayList<Set<Long>>(); seen.add(S); q.add(S); var h = 0
                    while (h < q.size) { val cur = q[h++]; for (g in gens) { work += cur.size; if (work > compWorkMax) return emptyList()
                        val im = imgSet(g, cur); if (seen.add(im)) { q.add(im); if (q.size > compOrbitMax) return emptyList() } } }
                    return q }
                val xLoc = Array(r) { localSet(X, it) }; val yLoc = Array(r) { localSet(Y, it) }
                val orbs = Array(r) { orbitOfLocal(it, xLoc[it]).toHashSet() }
                if (orbs.any { it.isEmpty() }) return decline("local orbit too large")
                fun transp(i: Int, j: Int) = IntArray(r) { it }.also { if (i != j) { it[i] = j; it[j] = i } }
                val tIJ = Array(r) { i -> val o0 = orbs[i]; BooleanArray(r) { j -> val g = liftC(transp(i, j)); o0.any { imgSet(g, it) == yLoc[j] } } }
                val tXX = Array(r) { i -> val o0 = orbs[i]; BooleanArray(r) { j -> val g = liftC(transp(i, j)); o0.any { imgSet(g, it) == xLoc[j] } } }
                if ((0 until r).any { !tXX[0][it] }) return decline("components of X of more than one type")
                // perfect matching i -> pi(i) in T (augmenting paths)
                val matchJ = IntArray(r) { -1 }
                fun aug(i: Int, seen: BooleanArray): Boolean { for (j in 0 until r) if (tIJ[i][j] && !seen[j]) { seen[j] = true; if (matchJ[j] < 0 || aug(matchJ[j], seen)) { matchJ[j] = i; return true } }; return false }
                for (i in 0 until r) if (!aug(i, BooleanArray(r))) return -1.also { log("component step: no type-preserving matching of components (${o.size}): no isomorphism") }
                val pi = IntArray(r); for (j in 0 until r) pi[matchJ[j]] = j
                // representative
                var rep: IntArray? = null
                for (alt in listOf(pi, Perms.mul(transp(0, 1), pi))) { rep = solve(liftC(alt), e2bl); if (rep != null) break }
                if (rep == null) return decline("matched block permutation not completed in N")
                // stabiliser
                val c0 = LuksIso(maxCosets).iso(Coset(kwN, Perms.id(L)), allL, xW, xW)!!
                val (hGens, hOrder) = wcN.liftGens(c0.group)
                val witnesses = ArrayList<IntArray>()
                var mode = "Sym"
                val w01 = solve(liftC(transp(0, 1)), xW)
                if (w01 != null) { witnesses.add(w01); for (i in 2 until r) witnesses.add(solve(liftC(transp(0, i)), xW) ?: return decline("transposition (0 $i) has no witness")) }
                else { mode = "Alt"; for (i in 2 until r) witnesses.add(solve(liftC(IntArray(r) { it }.also { p -> p[0] = 1; p[1] = i; p[i] = 0 }), xW) ?: return decline("3-cycle (0 1 $i) has no witness")) }
                val imgOrder = if (mode == "Sym") fact else fact.shiftRight(1)
                val target = hOrder.multiply(imgOrder)
                val Xk = X.map { key(it[0], it[1]) }.toHashSet()
                val gens = (hGens.map { it.copyOf(nu) } + witnesses).filter { !Perms.isId(it) }
                check(gens.all { g -> imgSet(g, Xk) == Xk }) { "component step: a generator moves X" }
                val newK = PermGroup.ofOrder(nu, gens, target)
                val sigma0 = sigma; sigma = Perms.mul(rep!!, sigma0)
                val e2n = e2sKeys()
                if (!o.all { pe -> val kk = key(pe[0], pe[1]); (kk in e1Keys) == (kk in e2n) }) { sigma = sigma0; error("component step: representative check failed") }
                k = newK; funcHits++; compHits++
                log("component orbit ${o.size} pairs: $r components of $sz points, $mode($r) x |Stab_N| = $hOrder: |K| = ${k.order} (${(System.currentTimeMillis() - t0) / 1000.0}s)")
                return 1
            }
            // per-Omega-orbit driver: a K-orbit O of pairs meeting E1 or E2s and not inside both; K sigma := the part
            // mapping E1 n O onto E2s n O, by Luks on U u O (degree |U| + |O|); refine again
            while (true) {
                val e2s = e2sKeys()
                val idOf = HashSet<Long>(); var target: ArrayList<IntArray>? = null
                // LUKS_PAIR_BATCH (default on, 2026-11-23): every orbit with pairs not inside both is processed in this pass,
                // smallest first, without recomputing the orbit partition: a K-orbit stays invariant under every subgroup
                // K' that the earlier orbits leave, and Luks' string step needs only an invariant window. E2s is recomputed
                // (sigma moves) before each orbit. Off: one orbit per pass (the old driver).
                val batch = dialysis.util.Flags.on("LUKS_PAIR_BATCH"); val targets = ArrayList<ArrayList<IntArray>>()
                // 2026-11-23: movers[x] = generators moving x; a pair (a, b) is fixed by every generator outside
                // movers[a] u movers[b], so only those are applied (same orbits; on par K has 4359 generators, most of
                // them order-2 factors with tiny support)
                val gl = k.generators
                val movers = Array(nu) { ArrayList<Int>(2) }; for ((gi, g) in gl.withIndex()) for (x in 0 until nu) if (g[x] != x) movers[x].add(gi)
                for (pk in e1Keys + e2s) {
                    if (pk in idOf) continue
                    val o = ArrayList<IntArray>(); o.add(intArrayOf((pk / nu).toInt(), (pk % nu).toInt())); idOf.add(pk); var i = 0
                    while (i < o.size) {
                        val pe = o[i++]
                        fun app(gi: Int) { val g = gl[gi]; val kk = key(g[pe[0]], g[pe[1]]); if (idOf.add(kk)) o.add(intArrayOf(g[pe[0]], g[pe[1]])) }
                        for (gi in movers[pe[0]]) app(gi)
                        for (gi in movers[pe[1]]) app(gi)
                    }
                    if (System.getenv("LUKS_PAIR_DIAG") == "1" && o.size >= 5000) System.err.println("PAIRDIAG orbit of ${o.size} pairs, ${k.generators.size} generators, |K| bits ${k.order.bitLength()}")
                    val in1 = o.count { key(it[0], it[1]) in e1Keys }; val in2 = o.count { key(it[0], it[1]) in e2s }
                    if (in1 != in2) return null to l
                    if (in1 < o.size && (target == null || o.size < target.size)) target = o
                    if (in1 < o.size) targets.add(o)
                }
                if (target == null) break
                var todo = if (batch) targets.sortedBy { it.size } else listOf(target!!)
                // GF(2) batch step (2026-11-23, Christos: "go ahead with the GF(2) batch step"; LUKS_GF2=0 disables): the
                // target orbits on which K induces a group of order 2 (every generator acts on O as the identity or as one
                // involution tau_O) are solved together. chi_O(g) = [g acts as tau_O] is a homomorphism K -> Z2, so the
                // word value is the sum of its generators' values: the coset representative is one GF(2) linear solve,
                // the new K = ker of all chi_O, order |K| / 2^rank, built to that known order (exact on return).
                if (batch && dialysis.util.Flags.on("LUKS_GF2")) {
                    // qualifying orbit: X = E1 n O has exactly two images {X, X'} under K (checked on the generators: each maps
                    // X to X or X' and X' to X' or X correspondingly); the action on {X, X'} is chi_O: K -> Z2
                    val z2 = ArrayList<ArrayList<IntArray>>(); val xSet = ArrayList<Set<Long>>(); val xPrime = ArrayList<Set<Long>>(); val rest = ArrayList<ArrayList<IntArray>>()
                    val chiCols = ArrayList<java.util.BitSet>()      // per orbit: the generators with chi_O = 1
                    for (o in todo) {
                        val X = o.map { key(it[0], it[1]) }.filter { it in e1Keys }.toHashSet()
                        fun img(g: IntArray, S: Set<Long>): Set<Long> = S.map { kk -> val a0 = (kk / nu).toInt(); val b0 = (kk % nu).toInt(); key(g[a0], g[b0]) }.toHashSet()
                        var Xp: Set<Long>? = null; var ok = X.isNotEmpty(); val col = java.util.BitSet()
                        val touched = HashSet<Int>(); for (pe in o) { touched.addAll(movers[pe[0]]); touched.addAll(movers[pe[1]]) }
                        for (gi in touched) {
                            if (!ok) break
                            val g = gl[gi]; val gx = img(g, X)
                            if (gx == X) { val xp = Xp; if (xp != null && img(g, xp) != xp) ok = false; continue }
                            if (Xp == null) Xp = gx else if (gx != Xp) { ok = false; break }
                            if (img(g, Xp!!) != X) { ok = false; break }
                            col.set(gi)
                        }
                        // generators examined before X' was known: re-check that they fix X'
                        val xp = Xp
                        if (ok && xp != null) for (gi in touched) if (!col.get(gi) && img(gl[gi], xp) != xp) { ok = false; break }
                        if (!ok || xp == null) { rest.add(o); continue }
                        z2.add(o); xSet.add(X); xPrime.add(xp); chiCols.add(col)
                    }
                    if (System.getenv("LUKS_REST_DIAG") == "1" && rest.isNotEmpty()) {
                        // diagnostic: the action of K on the orbit of X = E1 n O (set images), per non-Z2 target orbit
                        val hist = HashMap<String, Int>()
                        for (o in rest) {
                            val X = o.map { key(it[0], it[1]) }.filter { it in e1Keys }.sorted()
                            val touched = HashSet<Int>(); for (pe in o) { touched.addAll(movers[pe[0]]); touched.addAll(movers[pe[1]]) }
                            val tl = touched.toList()
                            val idx = HashMap<List<Long>, Int>(); val sets = ArrayList<List<Long>>(); idx[X] = 0; sets.add(X)
                            var i = 0; var capped = false
                            val acts = Array(tl.size) { ArrayList<Int>() }
                            while (i < sets.size) { val s0 = sets[i]
                                for ((t, gi) in tl.withIndex()) { val g = gl[gi]
                                    val im = s0.map { kk -> key(g[(kk / nu).toInt()], g[(kk % nu).toInt()]) }.sorted()
                                    val j = idx.getOrPut(im) { sets.add(im); sets.size - 1 }; acts[t].add(j) }
                                i++; if (sets.size > 3000) { capped = true; break } }
                            val sig = if (capped) "|O|=${o.size} |X|=${X.size} images>3000" else {
                                val m = sets.size; val perms = acts.map { it.toIntArray() }.filter { !Perms.isId(it) }.distinctBy { it.toList() }
                                val ab = perms.all { a -> perms.all { b -> Perms.mul(a, b).contentEquals(Perms.mul(b, a)) } }
                                val ord = if (perms.isEmpty()) java.math.BigInteger.ONE else PermGroup.of(m, perms).order
                                "|O|=${o.size} |X|=${X.size} images=$m induced=$ord abelian=$ab" }
                            hist.merge(sig, 1, Int::plus)
                        }
                        System.err.println("RESTDIAG ${rest.size} non-Z2 orbits (z2 ${z2.size}): " + hist.entries.sortedByDescending { it.value }.joinToString("; ") { "${it.value}x ${it.key}" })
                        for (o in rest.sortedBy { it.size }.take(3)) {
                            val pts = o.flatMap { listOf(it[0], it[1]) }.toSortedSet().toIntArray()
                            val pOrb = Perms.orbits(nu, gl); val classes = pts.groupBy { pOrb[it] }.values.map { it.toIntArray() }
                            val X = o.filter { key(it[0], it[1]) in e1Keys }
                            fun restr(w: IntArray): PermGroup { val lw = HashMap<Int, Int>(); w.forEachIndexed { i, v -> lw[v] = i }
                                return PermGroup.of(w.size, gl.map { g -> IntArray(w.size) { i -> lw.getValue(g[w[i]]) } }.filter { !Perms.isId(it) }.distinctBy { it.toList() }) }
                            val parts = classes.map { c -> val r = restr(c); "${c.size}pts |K^C|=${r.order} (2^${r.order.bitLength() - 1}${if (r.order.bitCount() == 1) " 2-group" else ""}) minblocks=${l.primitiveBlockSystem(r, IntArray(c.size) { it }).values.toSet().size}" }
                            val deg = HashMap<Int, Int>(); for (pe in X) { deg.merge(pe[0], 1, Int::plus); deg.merge(pe[1], 1, Int::plus) }
                            System.err.println("RESTDIAG2 |O|=${o.size} |X|=${X.size} classes=${classes.size}: ${parts.joinToString(" | ")}; |K^(AuB)|=${restr(pts).order}; X degrees ${deg.values.groupingBy { it }.eachCount()}")
                        }
                    }
                    if (z2.size >= 2) {
                        val t0 = System.currentTimeMillis()
                        val nb = z2.size; val ng = gl.size
                        // rows = generators: chi vector over the nb orbits
                        val rows = Array(ng) { java.util.BitSet(nb) }
                        for ((b, col) in chiCols.withIndex()) { var gi = col.nextSetBit(0); while (gi >= 0) { rows[gi].set(b); gi = col.nextSetBit(gi + 1) } }
                        // incremental basis: pivot column -> (reduced vector, generator combination)
                        val pivVec = HashMap<Int, java.util.BitSet>(); val pivComb = HashMap<Int, java.util.BitSet>(); val pivots = ArrayList<Int>()
                        fun reduce(v0: java.util.BitSet): Pair<java.util.BitSet, java.util.BitSet> {
                            val v = v0.clone() as java.util.BitSet; val comb = java.util.BitSet()
                            for (pc in pivots) if (v.get(pc)) { v.xor(pivVec[pc]!!); comb.xor(pivComb[pc]!!) }
                            return v to comb
                        }
                        val pivotGen = ArrayList<Int>()
                        for (gi in 0 until ng) {
                            if (rows[gi].isEmpty) continue
                            val (v, comb) = reduce(rows[gi]); if (v.isEmpty) continue
                            comb.set(gi); val pc = v.nextSetBit(0)
                            // keep the basis reduced at pc: clear pc from the earlier pivots
                            for (q in pivots) if (pivVec[q]!!.get(pc)) { pivVec[q]!!.xor(v); pivComb[q]!!.xor(comb) }
                            pivVec[pc] = v; pivComb[pc] = comb; pivots.add(pc); pivotGen.add(gi)
                        }
                        val rank = pivots.size
                        // required bits: t_O = 0 if E2s n O = E1 n O, 1 if tau_O(E2s n O) = E1 n O, else no isomorphism
                        val e2c = e2sKeys(); val need = java.util.BitSet(nb)
                        for ((b, o) in z2.withIndex()) {
                            // sigma' = h sigma: E2s' = h^-1(E2s). E2s n O = X: bit 0; = X': bit 1 (h swaps X and X'); else no map
                            val y = o.map { key(it[0], it[1]) }.filter { it in e2c }.toHashSet()
                            if (y == xSet[b]) continue
                            if (y == xPrime[b]) need.set(b) else return null to l
                        }
                        val (resid, comb) = reduce(need); if (!resid.isEmpty) return null to l
                        var r = Perms.id(nu); var gi = comb.nextSetBit(0); while (gi >= 0) { r = Perms.mul(r, gl[gi]); gi = comb.nextSetBit(gi + 1) }
                        sigma = Perms.mul(r, sigma)
                        // check: every Z2 orbit now has E2s n O = E1 n O
                        val e2n = e2sKeys()
                        for (o in z2) for (pe in o) { val kk = key(pe[0], pe[1]); if ((kk in e1Keys) != (kk in e2n)) error("GF(2) batch: representative check failed") }
                        // kernel: adjusted generators (h * w(chi(h))^-1), squares of pivots, adjusted uniform random elements
                        fun chiOf(h: IntArray): java.util.BitSet { val v = java.util.BitSet(nb)
                            for (b in 0 until nb) { val X = xSet[b]; val hx = X.map { kk -> key(h[(kk / nu).toInt()], h[(kk % nu).toInt()]) }.toHashSet()
                                if (hx != X) { check(hx == xPrime[b]) { "GF(2) batch: an element maps X outside {X, X'}" }; v.set(b) } }; return v }
                        fun adjust(h: IntArray): IntArray { val (rv, cb) = reduce(chiOf(h)); check(rv.isEmpty) { "GF(2) batch: chi outside the row space" }
                            var w = Perms.id(nu); var q = cb.nextSetBit(0); while (q >= 0) { w = Perms.mul(w, gl[q]); q = cb.nextSetBit(q + 1) }; return Perms.mul(h, Perms.inv(w)) }
                        val kerGens = ArrayList<IntArray>()
                        val pivSet = pivotGen.toHashSet()
                        for ((i, g) in gl.withIndex()) if (i !in pivSet) { val a = if (rows[i].isEmpty) g else adjust(g); if (!Perms.isId(a)) kerGens.add(a) }
                        for (pg in pivotGen) { val sq = Perms.mul(gl[pg], gl[pg]); if (!Perms.isId(sq)) kerGens.add(sq) }
                        val rnd = java.util.Random(31L * nb + rank)
                        val target = k.order.shiftRight(rank)
                        var newK: PermGroup? = null; var extra = 20
                        while (newK == null) {
                            val gens = kerGens + List(extra) { adjust(k.randomElement(rnd)) }
                            newK = try { PermGroup.ofOrder(nu, gens, target, maxRounds = 20 * nu + 2000) } catch (e: IllegalStateException) { null }
                            extra *= 4; if (extra > 20000) error("GF(2) batch: kernel not reached")
                        }
                        k = newK!!
                        log("GF(2) batch: ${nb} orbits of order 2, rank $rank, ${need.cardinality()} flips: |K| = ${k.order} (${(System.currentTimeMillis() - t0) / 1000.0}s)")
                        todo = rest
                        if (!refine()) return null to l
                        continue
                    }
                }
                // 2026-11-24: function steps first over all orbits of the pass; declined orbits are deferred. If any step
                // applied, the next pass (refine, GF(2), function steps) runs before Luks sees a deferred orbit, since
                // the smaller K may make it a function orbit; Luks gets the deferred orbits (smallest first) of a pass
                // without progress.
                var funcApplied = 0; val deferred = ArrayList<ArrayList<IntArray>>()
                if (LuksIso.funcOn) {
                    /*
                     * Function batch (2026-11-26, Z3 m96: 4.3 s per function step, all of it the base change of K, 7014
                     * points and 2600 levels, to the step's 6 points). The orbits of this pass whose two point orbits have
                     * at most smallUPts points together are solved in one inner edgeSetIso call on W = the union of their
                     * point orbits (K-invariant): g in K maps E1 n O to E2s n O for these O iff g|W does, so the call
                     * returns exactly that coset of K (one base change to W, steps on K^W, exact lift by liftCoset).
                     * Inside the call W is all of its U, so it does not batch again. LUKS_FUNC_BATCH=0 disables.
                     */
                    if (funcBatchOn && todo.size >= 2) {
                        val orbP = k.orbits(); val osz = HashMap<Int, Int>(); for (q in 0 until nu) osz.merge(orbP[q], 1, Int::plus)
                        fun ptsOf(o: List<IntArray>): Int { val a = orbP[o[0][0]]; val b = orbP[o[0][1]]; return if (a == b) osz.getValue(a) else osz.getValue(a) + osz.getValue(b) }
                        val bat = todo.filter { ptsOf(it) <= smallUPts }
                        val wOrb = HashSet<Int>(); for (o in bat) { wOrb.add(orbP[o[0][0]]); wOrb.add(orbP[o[0][1]]) }
                        val wSize = wOrb.sumOf { osz.getValue(it) }
                        if (bat.size >= 2 && wSize < nu) {
                            val tb = System.currentTimeMillis(); val e2b = e2sKeys()
                            val e1p = ArrayList<IntArray>(); val e2p = ArrayList<IntArray>()
                            for (o in bat) for (pe in o) { val kk = key(pe[0], pe[1]); if (kk in e1Keys) e1p.add(pe); if (kk in e2b) e2p.add(pe) }
                            if (e1p.size != e2p.size) return null to l
                            val f0 = funcHits
                            val c = edgeSetIso(k, e1p, e2p, maxCosets).first ?: run { log("function batch: ${bat.size} orbits on $wSize points: no element maps X to Y"); return null to l }
                            k = c.group; sigma = Perms.mul(c.rep, sigma); funcBatchHits++; funcApplied++
                            log("function batch: ${bat.size} orbits on $wSize points (${funcHits - f0} steps inside): |K| = ${k.order} (${(System.currentTimeMillis() - tb) / 1000.0}s)")
                            val inBat = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<List<IntArray>, Boolean>()); inBat.addAll(bat)
                            todo = todo.filter { it !in inBat }
                        }
                    }
                    for (o in todo) {
                        val e2b = e2sKeys()
                        val in1b = o.count { key(it[0], it[1]) in e1Keys }; val in2b = o.count { key(it[0], it[1]) in e2b }
                        if (in1b != in2b) return null to l
                        if (in1b == o.size) continue
                        var fs = functionStep(o, e2b)
                        if (fs == 0 && LuksIso.compOn) fs = componentStep(o, e2b)
                        when (fs) { -1 -> return null to l; 1 -> funcApplied++; else -> deferred.add(o) }
                    }
                    todo = if (funcApplied > 0) emptyList() else deferred
                }
                for (o in todo) {
                val e2b = e2sKeys()
                val in1b = o.count { key(it[0], it[1]) in e1Keys }; val in2b = o.count { key(it[0], it[1]) in e2b }
                if (in1b != in2b) return null to l
                if (in1b == o.size) continue
                val m = o.size; val dn = nu + m
                val oid = HashMap<Long, Int>(m * 2); for ((j, pe) in o.withIndex()) oid[key(pe[0], pe[1])] = j
                val ke = k.extendedAction(dn) { g -> IntArray(dn) { i -> if (i < nu) g[i] else nu + oid.getValue(key(g[o[i - nu][0]], g[o[i - nu][1]])) } }
                val x = IntArray(dn); val y = IntArray(dn)
                for ((j, pe) in o.withIndex()) { val kk = key(pe[0], pe[1]); if (kk in e1Keys) x[nu + j] = 1; if (kk in e2b) y[nu + j] = 1 }
                val c = l.iso(Coset(ke, Perms.id(dn)), IntArray(m) { nu + it }, x, y) ?: return null to l
                k = PermGroup.ofOrder(nu, c.group.generators.map { it.copyOf(nu) }, c.group.order); sigma = Perms.mul(c.rep.copyOf(nu), sigma)
                log("orbit of ${m} pairs (${x.count { it == 1 }} in E1): |K| = ${k.order}")
                }
                if (!refine()) return null to l
            }
            log("|K| = ${k.order} on U; lifting")
            // needGroup = false: only the coset representative is wanted (the caller already has the stabiliser) -- skips a
            // Schreier-Sims of the lifted group on all of P's points
            if (needGroup) return uc.liftCoset(k, sigma) to l
            val (lg, lo) = uc.liftGens(k)
            return Coset(PermGroup.of(n, emptyList()), uc.lift(sigma)).also { it.lazyGens = lg; it.lazyOrder = lo } to l
        }

        /** Aut_P(x) on the window W: the elements of P preserving x on W. */
        fun stringAut(p: PermGroup, w: IntArray, x: IntArray, maxCosets: Long = 100_000): Pair<PermGroup, LuksIso> {
            val l = LuksIso(maxCosets)
            val c = l.iso(Coset(p, Perms.id(p.n)), w, x, x) ?: error("the identity always preserves x")
            return c.group to l
        }
    }
}

/**
 * K restricted to a K-invariant window [w], without a blind Schreier-Sims on K^W: K is rebuilt once with KNOWN order
 * (exact randomised ofOrder) on a base that starts with every point of W. The leading levels then have their points in
 * W, the product of their orbit sizes is |K^W|, and the stabiliser after them is the kernel K_(W). K^W itself is built
 * with that known order; elements of K^W lift to K by sifting along the leading levels.
 */
class WindowChain(val k: PermGroup, val w: IntArray) {
    companion object { @JvmField var liftExactOn: Boolean = dialysis.util.Flags.on("LUKS_LIFT_EXACT")
        @JvmField var compSplitOn: Boolean = System.getenv("LUKS_WINDOW_COMP") == "1"   // 2026-11-24: default off (parz-m40 out of heap)
        @JvmField var compSplitHits: Long = 0
        // (2026-11-26) default OFF: on Z3 m96 one base change took > 20 min this way (each uniform element costs ~2600 coset
        // products, and as many sifts are needed) against seconds with product replacement
        @JvmField var wcLog: Boolean = System.getenv("LUKS_WC_LOG") == "1"
        @JvmField var fewGensMB: Int = System.getenv("LUKS_WC_FEWGENS_MB")?.toIntOrNull() ?: 256
        @JvmField var fewGensHits: Long = 0
        @JvmField var baseUniformOn: Boolean = System.getenv("LUKS_BASE_UNIFORM") == "1"
        @JvmField var prefixOn: Boolean = dialysis.util.Flags.on("LUKS_WINDOW_PREFIX")
        /** (2026-11-24) WindowChain per (group, window): the same kernel group and window recur across the coset branches of
         *  one Luks step (pcon-K4-m200: the same 4186-point base change ~325 times). Weak in the group, soft in the chain. */
        @JvmField var cacheOn: Boolean = dialysis.util.Flags.on("LUKS_WINDOW_CACHE")
        // bounded LRU (LUKS_WINDOW_CACHE_N entries, soft values); the key holds only the group's identity hash (a strong
        // reference to the group kept up to 64 large ambients alive: pcon-K4-m40 ran out of heap), the identity itself
        // is checked against the cached chain's group
        private class Key(val gh: Int, val w: List<Int>) {
            override fun equals(other: Any?) = other is Key && other.gh == gh && other.w == w
            override fun hashCode() = gh * 31 + w.hashCode() }
        private val cacheN = System.getenv("LUKS_WINDOW_CACHE_N")?.toIntOrNull() ?: 4   // repeats are consecutive; 64 slowed pcon-K4-m40 2.7x (soft-reference GC pressure)
        private val cache = object : LinkedHashMap<Key, java.lang.ref.SoftReference<WindowChain>>(64, 0.75f, true) {
            override fun removeEldestEntry(e: MutableMap.MutableEntry<Key, java.lang.ref.SoftReference<WindowChain>>?) = size > cacheN }
        @JvmField var cacheHits: Long = 0
        fun of(k: PermGroup, w: IntArray): WindowChain {
            if (!cacheOn) return WindowChain(k, w)
            val key = Key(System.identityHashCode(k), w.toList())
            synchronized(cache) { cache[key]?.get()?.let { if (it.k === k) { cacheHits++; return it } } }
            val wc = WindowChain(k, w)
            synchronized(cache) { cache[key] = java.lang.ref.SoftReference(wc) }
            return wc
        } }
    private val n = k.n; private val m = w.size
    private val loc = IntArray(n) { -1 }.also { for (i in w.indices) it[w[i]] = i }
    // 2026-11-23 (playbook S2c): if K moves no point outside W and its base lies in W, K is already a chain of the
    // required shape (every level in W, trivial kernel) and K^W is K relabelled (PermGroup.transport): no Schreier-Sims
    private val tw: PermGroup? = if (!dialysis.util.Flags.on("LUKS_WINDOW_TRANSPORT")) null else PermGroup.transport(k, w)
    // 2026-11-23: window split (base change by reordering when K = K^W-part x outside-part), see PermGroup.windowSplit
    // 2026-11-24: W-prefix: k's own chain already has its W-points first and the stabiliser after them fixes W (pcon-K4-m200:
    // windows with 0 inversions); then kb = k, K^W = the prefix restricted to W, no base change
    private val pre: PermGroup? = if (tw != null || !prefixOn) null else PermGroup.windowPrefix(k, w)
    private val ws: PermGroup.Companion.WindowSplit? = if (tw != null || pre != null || !dialysis.util.Flags.on("LUKS_WINDOW_SPLIT")) null else PermGroup.windowSplit(k, w)
    // 2026-11-24: component-wise base change (PermGroup.windowSplitComponents) before the global randomised one; its lifts
    // may move points outside W, so liftCoset's pure-split shortcut stays tied to [ws] only
    private val wsc: PermGroup.Companion.WindowSplit? = if (tw != null || pre != null || ws != null || !compSplitOn) null else PermGroup.windowSplitComponents(k, w)
    init { if (wcLog && tw == null && pre == null && ws == null && wsc == null) System.err.println("WCBUILD n=$n gens=${k.perms.size} levels=${k.levels.size} |w|=$m orderBits=${k.order.bitLength()} heapMB=${Runtime.getRuntime().let { (it.totalMemory() - it.freeMemory()) shr 20 }}") }
    // (2026-11-26) base change from uniformly random elements of k's own chain (LUKS_BASE_UNIFORM=0: product replacement)
    // (2026-11-26, Z4 m96: K with 7026 generators on 10855 points, 3718 levels; the dense generator list, its Perm copy and
    // a 7026-element product-replacement pool ran out of heap at 2.5 and 4.5 GB, for a window of 2 points). When the dense
    // generator list would exceed fewGensMB, the rebuild starts from 24 uniformly random elements of k (its chain) instead;
    // exact by the order check; if they do not reach |K| (they generate a proper subgroup), the full list is used.
    // LUKS_WC_FEWGENS_MB=0 disables.
    val kb = if (tw != null || pre != null) k else ws?.kb ?: wsc?.kb ?: run {
        val unif: ((java.util.Random) -> IntArray)? = if (baseUniformOn && k.levels.isNotEmpty()) { r -> k.randomElement(r) } else null
        val few = k.levels.isNotEmpty() && (fewGensMB < 0 || fewGensMB > 0 && k.perms.size.toLong() * n * 4 > fewGensMB.toLong() shl 20)   // < 0: always (tests)
        if (few) {
            val rr = java.util.Random(17L * n + k.perms.size)
            val gens = List(24) { k.randomElement(rr) }
            try { PermGroup.ofOrder(n, gens, k.order, w, dropTrivial = true, maxRounds = 200_000).also { fewGensHits++ } }
            catch (e: IllegalStateException) { PermGroup.ofOrder(n, k.generators, k.order, w, dropTrivial = true, uniform = unif) }
        } else PermGroup.ofOrder(n, k.generators, k.order, w, dropTrivial = true, uniform = unif)
    }
    val nl = kb.levels.takeWhile { loc[it.point] >= 0 }.size
    /** The kernel K_(W) on n points: kb's levels after the W-levels (2026-11-24, per-factor windows in STAR_MERGE). */
    val kernel: PermGroup get() = PermGroup.suffix(kb, nl)
    val orderW: java.math.BigInteger = kb.levels.take(nl).fold(java.math.BigInteger.ONE) { a, l -> a.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong())) }
    val kw: PermGroup = tw ?: pre ?: ws?.kw ?: wsc?.kw ?: PermGroup.ofOrder(m, k.generators.map { g -> IntArray(m) { i -> loc[g[w[i]]] } }, orderW,
        IntArray(nl) { loc[kb.levels[it].point] })
    init { WindowStats.record(tw != null, ws != null); if (wsc != null) compSplitHits++ }

    fun lift(gw: IntArray): IntArray {
        var r = gw; val us = ArrayList<IntArray>(nl)
        for (i in 0 until nl) {
            val l = kb.levels[i]; val beta = w[r[loc[l.point]]]
            if (beta == l.point) continue
            val u = l.repCached(beta); us.add(u)
            val uw = IntArray(m) { j -> loc[u[w[j]]] }
            r = Perms.mul(r, Perms.inv(uw))
        }
        var h = Perms.id(n); for (i in us.indices.reversed()) h = Perms.mul(h, us[i]); return h
    }

    /** Generators and exact order of the lift of [hw] <= K^W to K (= <lifts, kernel>), without building the group. */
    fun liftGens(hw: PermGroup): Pair<List<IntArray>, java.math.BigInteger> =
        (hw.generators.map { lift(it) } + kb.stabiliserGens(nl)) to hw.order.multiply(k.order.divide(orderW))

    /** The coset [hw]*[rw] of K^W lifted to K: <lifts, kernel> * lift(rw), exact order |hw| * |K_(W)|. */
    fun liftCoset(hw: PermGroup, rw: IntArray): Coset {
        // split case: lift(h) is supported in W (labels of W points come from W-generators), so <lifts, kernel> is the
        // direct product of hw (on W) and the kernel K_(W): built from both chains, exact
        if (ws != null && hw.levels.isNotEmpty() || ws != null && hw.order == java.math.BigInteger.ONE) {
            val a = PermGroup.directProduct(n, listOf(hw to w, ws!!.kernel to IntArray(n) { it }))
            if (a.order == hw.order.multiply(ws.kernel.order)) return Coset(a, lift(rw))
        }
        // (2026-11-24) exact assembly instead of randomised Schreier-Sims: the preimage of hw has the W-levels of hw (strong
        // generators lifted; the kernel K_(W) fixes W, so it joins every W-level as a non-scanned tail) followed by the
        // kernel's levels of kb; order |hw| |K_(W)|. LUKS_LIFT_EXACT=0: the old ofOrder build.
        if (liftExactOn && hw.levels.isNotEmpty()) {
            val memo = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
            val sLevels = hw.levels.map { lv -> w[lv.point] to PermGroup.distinctGens(listOf(lv)).map { (h, _) -> memo.getOrPut(h) { val q = Perm.of(lift(h.toArray())); q to q.inverse() } } }
            val a = PermGroup.extendByKernel(n, sLevels, PermGroup.suffix(kb, nl))
            check(a.order == hw.order.multiply(k.order.divide(orderW))) { "liftCoset: assembled order ${a.order} != ${hw.order} * ${k.order.divide(orderW)}" }
            return Coset(a, lift(rw))
        }
        val aGens = hw.generators.map { lift(it) } + kb.stabiliserGens(nl)
        val a = PermGroup.ofOrder(n, aGens, hw.order.multiply(k.order.divide(orderW)))
        return Coset(a.withFewGenerators(), lift(rw))
    }
}

/** Per-JVM totals of LUKS_GIANT_CLASS=1 (Question G2*): printed once at exit as "GIANTCLASS SUMMARY ...". A giant violates
 *  the second clause of (D_G*) only if it is loose AND non-split AND of degree > m_1 = floor(L^{3/2}); maxDeg* say which. */
object GiantClassStats {
    /** LUKS_GIANT_M1 = m_1 = floor(L^{3/2}) of the instance: only giants of degree > m_1 can violate (D_G*). */
    private val m1 = System.getenv("LUKS_GIANT_M1")?.toIntOrNull() ?: 0
    val m1Value: Int get() = m1
    @Volatile var abelianCovered = 0L
    @Volatile var tstarRuns = 0L
    private val tstarHist = java.util.TreeMap<Int, Long>(); private var tstarMaxDegAbove = 0
    @Synchronized fun recordTstar(nb: Int, ts: Int) { tstarRuns++; tstarHist.merge(ts, 1L, Long::plus); if (nb > m1) tstarMaxDegAbove = maxOf(tstarMaxDegAbove, nb) }
    @Volatile var events = 0L; private set
    var nonSplitLogged = 0L; var revLogged = 0L; var origLogged = 0L
    private var split = 0L; private var genuine = 0L; private var loose = 0L; private var noiso = 0L
    private var looseNonSplit = 0L; private var maxDeg = 0; private var maxDegLooseNonSplit = 0; private var maxDegNonSplit = 0
    private var origViol = 0L; private var revViol = 0L; private var maxDegOrigViol = 0; private var maxDegRevViol = 0
    private var hooked = false
    @Volatile var totalCalls = 0L
    private var lastBeat = System.currentTimeMillis(); private val t0 = System.currentTimeMillis()
    /** Every 60 s (checked every 65,536 Luks calls and at every giant): one PROGRESS line with the counts so far. */
    @Synchronized fun heartbeat() {
        val now = System.currentTimeMillis(); if (now - lastBeat < 60_000) return; lastBeat = now
        System.err.println("GIANTCLASS PROGRESS t=${(now - t0) / 1000}s lukscalls=$totalCalls " + summary().removePrefix("GIANTCLASS SUMMARY "))
    }
    /** Returns 0 (no violation), 1 (violates (D_G*) as written, covered by the diagonal lemma), 2 (violates the revised
     *  clause too). A violation: degree > m_1, not split, not shown genuine ("noiso" counts, conservatively). */
    @Synchronized fun record(nb: Int, isSplit: Boolean, gen: String, covered: Boolean): Int {
        if (!hooked) { hooked = true; Runtime.getRuntime().addShutdownHook(Thread { System.err.println(summary()); System.out.println(summary()) }) }
        heartbeat(); events++; if (isSplit) split++; when (gen) { "genuine" -> genuine++; "loose" -> loose++; else -> noiso++ }
        maxDeg = maxOf(maxDeg, nb); if (!isSplit) maxDegNonSplit = maxOf(maxDegNonSplit, nb)
        if (!isSplit && gen == "loose") { looseNonSplit++; maxDegLooseNonSplit = maxOf(maxDegLooseNonSplit, nb) }
        if (nb <= m1 || isSplit || gen == "genuine") return 0
        origViol++; maxDegOrigViol = maxOf(maxDegOrigViol, nb)
        if (covered) return 1
        revViol++; maxDegRevViol = maxOf(maxDegRevViol, nb); return 2
    }
    @Synchronized fun summary() = "GIANTCLASS SUMMARY m1=$m1 giants=$events split=$split genuine=$genuine loose=$loose noiso=$noiso " +
        "looseNonSplit=$looseNonSplit maxDeg=$maxDeg maxDegNonSplit=$maxDegNonSplit maxDegLooseNonSplit=$maxDegLooseNonSplit " +
        "origViol=$origViol maxDegOrigViol=$maxDegOrigViol revViol=$revViol maxDegRevViol=$maxDegRevViol abelianCovered=$abelianCovered tstar=${tstarHist.entries.joinToString(",") { (if (it.key < 0) ">cap" else it.key.toString()) + ":" + it.value }}"
}


/** Per-JVM counts of how WindowChain built its chain (2026-11-23): transport / window split / randomised rebuild. */
object WindowStats {
    @Volatile var transport = 0L; @Volatile var split = 0L; @Volatile var rebuild = 0L
    @Synchronized fun record(t: Boolean, s: Boolean) { if (t) transport++ else if (s) split++ else rebuild++
        val tot = transport + split + rebuild
        if (System.getenv("LUKS_WINDOW_STATS") == "1" && (tot and (tot - 1)) == 0L) System.err.println("WINDOWSTATS transport=$transport split=$split rebuild=$rebuild") }
}


/** LUKS_TRANS_STATS=1 (2026-11-23): histogram of transitive Luks bodies by (window size bucket, nb, branches), printed at
 *  every power of two of the call count. */
object TransStats {
    private val on = System.getenv("LUKS_TRANS_STATS") == "1"
    private val hist = HashMap<String, Long>(); private var calls = 0L
    private var explored = 0L; private var total = 0L
    @Synchronized fun pruned(skipped: Int, all: Int) { total += all; explored += all - skipped }
    @Synchronized fun record(w: Int, nb: Int, reps: Int) { if (!on) return
        val wb = Integer.highestOneBit(maxOf(1, w)); hist.merge("w~$wb nb=$nb br=$reps", 1L, Long::plus); calls++
        if ((calls and (calls - 1)) == 0L && calls >= 64) System.err.println("TRANSSTATS calls=$calls branches=$total " + hist.entries.sortedByDescending { it.value }.take(8).joinToString("; ") { "${it.key}: ${it.value}" }) }
}
