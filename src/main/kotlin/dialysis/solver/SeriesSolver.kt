package dialysis.solver

import dialysis.cl.TracesJni
import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.group.PermGroup
import dialysis.group.Perms
import dialysis.luks.*
import dialysis.refinement.colorRefine1WL
import dialysis.refinement.dispatchColouring
import dialysis.util.GraphIO
import java.io.File

/**
 * The algebraic series solver (paper 1, Section "The algebraic solver") with its work meter, the two-sided
 * solve used by the stabiliser chain, and the IR fallback. Candidate sets: [candidateRestrictions] (CandidateSets.kt);
 * the Luks routes: dialysis.luks; the older single-field solvers: OlderSolvers.kt. `open` only so that the campaign
 * drivers (dialysis.campaign.SeriesCampaign) can run with the solver's state as their own.
 */
open class SeriesSolver {
    internal val traces = TracesJni()

    /** Base colouring PI of G: [dialysis.refinement.initialPhase] on G itself, for every graph. */
    internal fun piProjected(g: Graph): Array<Content> {
        return dialysis.refinement.initialPhase(g, dialysis.refinement.uniformSeed(g.n)).color
    }

    internal fun loadForTrace(path: String): Graph {
        return GraphIO.loadDimacs(File(path).toPath())
    }

    // ─────────────────────────── parity equations over GF(p), p in {2, 3} ───────────────────────────

    /** Exactly [rounds] rounds of the same canonical hash-1-WL as [hashWl] (neighbour hashes mixed
     *  once per vertex per round -- identical values, n mixes instead of 2m). */
    internal fun hashWlRounds(g: Graph, seed: LongArray, rounds: Int): LongArray {
        work += rounds.toLong() * (g.n + adjTotal(g))
        var col = seed.copyOf()
        val mixed = LongArray(g.n)
        repeat(rounds) {
            for (v in 0 until g.n) mixed[v] = mix64(col[v])
            val next = LongArray(g.n)
            for (v in 0 until g.n) { var sum = 0L; for (w in g.adj[v]) sum += mixed[w]; next[v] = mix64(col[v] * 0x9E3779B97F4A7C15uL.toLong() + sum) }
            col = next
        }
        return col
    }

    /** Round at which the partition of [hashWlRounds] stops changing (first r with #classes(r) == #classes(r-1)). */
    internal fun hashWlStableRound(g: Graph, seed: LongArray, cap: Int): Int {
        val perRound = g.n + adjTotal(g)
        var col = seed.copyOf()
        var classes = col.toHashSet().size
        val mixed = LongArray(g.n)
        for (r in 1..cap) {
            work += perRound
            for (v in 0 until g.n) mixed[v] = mix64(col[v])
            val next = LongArray(g.n)
            for (v in 0 until g.n) { var sum = 0L; for (w in g.adj[v]) sum += mixed[w]; next[v] = mix64(col[v] * 0x9E3779B97F4A7C15uL.toLong() + sum) }
            col = next
            val c = col.toHashSet().size
            if (c == classes) return r
            classes = c
        }
        return cap
    }

    /**
     * General layered parity solver (Christos, 2026-09-26). Per class, [buildSeries] with global primes
     * 2,3,2,3,2,3; top-down per level l: with the digits of all levels < l fixed (a node), each pair's
     * allowed element pairs that match the fixed prefix, projected to level-l digits, must be a COSET ->
     * affine GF(q_l) equations; enumerate the level's solutions and descend; at the last level count
     * q^dim. Every automorphism is a leaf, every leaf is an edge-preserving permutation -> exact.
     */
    /** COLOUR=auto (2026-10-02): the PI colouring already computed for the class-count comparison, reused by the second
     *  solve instead of being computed again (it is the expensive step; tnn(23)_598 spent > 50 min computing it twice). */
    internal var piOverride: Array<Content>? = null

    internal fun parityEquationsSeries(path: String, aIn: Int?, bIn: Int?, quiet: Boolean = false, crossCheck: Boolean = true, maxBase: Int = 12, maxNodes: Int = 200_000, usePi: Boolean = false, computeOrbits: Boolean = false, piCanonicalCopy: Boolean = false,
                                      maxCandidates: Int = 5000, maxPairTable: Long = 3_000_000L, deadlineMs: Long = Long.MAX_VALUE,
                                      generalPrimes: Boolean = false, cosetMode: Boolean = false, irFallback: Boolean = false,
                                      solveOnOriginal: Boolean = false, nonSolvableStage: Boolean = false): ParityResult {
        val res = ParityResult()
        val say: (String) -> Unit = { if (!quiet) println(it) }
        val t0 = System.currentTimeMillis()
        val el = { "${(System.currentTimeMillis() - t0) / 1000.0}s" }
        fun stop(status: String): ParityResult { res.status = status; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; say("-> $status"); return res }
        // solveOnOriginal (Christos, 2026-09-27): solve on G itself, never on sd(G). The parity solver does not need
        // bipartiteness; only the PI colouring benefits from sd(G), and dispatchColouring(G) already takes care of that
        // (non-bipartite G: PI on sd(G) projected back to G's own vertices, or 1-WL(G) if finer). This avoids the
        // n+m blowup on dense families and the Aut(sd G) != Aut(G) caveat for graphs with degree-2 vertices.
        val g = if (solveOnOriginal) GraphIO.loadDimacs(File(path).toPath()) else loadForTrace(path)
        // Base partition: by default our own hash-1-WL from a uniform seed (canonical BY CONSTRUCTION, so
        // Aut-invariant regardless of JVM history); PI only if [usePi] (PI was seen to depend on earlier
        // calls in the same JVM, 2026-09-26).
        val baseline: Array<Content> = if (piCanonicalCopy) initialPhaseCopy(g, dialysis.refinement.uniformSeed(g.n), canonicalKey = true)
            else if (usePi && solveOnOriginal) (piOverride ?: piProjected(g))
            else if (usePi) dispatchColouring(g).colouring else {
            val uni = LongArray(g.n) { 0x1234567L }
            val tw = hashWlStableRound(g, uni, g.n + 2); val col = hashWlRounds(g, uni, tw)
            Array(g.n) { Content.Num(col[it]) }
        }
        // Optional extra Aut-invariant vertex invariant (e.g. the dialysis slice invariant of SliceGroupTest), one Long per
        // vertex in $SLICE_COL/<name>.col: combined with PI and re-refined by the canonical hash-1-WL (still Aut-invariant).
        val sliceCol = System.getenv("SLICE_COL")?.let { File(it, File(path).name + ".col") }?.takeIf { it.exists() }
        val baselineUsed: Array<Content> = if (sliceCol == null) baseline else {
            val extra = sliceCol.readLines().map { it.trim().toLong() }
            check(extra.size == g.n) { "slice colouring size ${extra.size} != n ${g.n}" }
            val seed = LongArray(g.n) { mix64(sha64(baseline[it].serialize()) xor extra[it]) }
            val tw = hashWlStableRound(g, seed, g.n + 2); val col = hashWlRounds(g, seed, tw)
            say("   base colouring: PI + slice invariant (${sliceCol.path}), re-refined")
            Array(g.n) { Content.Num(col[it]) }
        }
        // 2026-10-01: the deadline is the SOLVER's budget; the colouring time is added to it (still counted in res.seconds).
        // Before, PI used up the budget on large non-bipartite graphs (cfi-rigid-t2-2880-01-1: PI on sd(G) 280 s, solve 2 s,
        // reported STOP_TIME at 300 s).
        val colourMs = System.currentTimeMillis() - t0
        val solverDeadlineMs = if (deadlineMs == Long.MAX_VALUE) Long.MAX_VALUE else deadlineMs + colourMs
        val r = parityEquationsSeriesBody(path, g, baselineUsed, aIn, bIn, quiet, maxBase, maxNodes, usePi, computeOrbits, maxCandidates, maxPairTable, solverDeadlineMs,
            generalPrimes, cosetMode, irFallback, nonSolvableStage, res, say, t0, el, crossCheck)
        // only after a STOP (2026-10-17): COND_EXACT is an answer (conditional on Conjecture 11.1), not a failure
        return if (!r.status.startsWith("STOP") || System.getenv("SERIES_LUKS") != "1") r else luksFallback(g, baselineUsed, r, say)
    }

    /** The campaign's `seriesfull` configuration (general primes, coset mode, non-abelian stage, no fallback) on an
     *  in-memory coloured graph -- for solving small derived graphs (pieces, piece quotients), 2026-09-29. */
    internal fun parityAutFull(g: Graph, baseline: Array<Content>, deadlineMs: Long = 60_000, maxCandidates: Int = 20_000): ParityResult {
        val res = ParityResult(); val t0 = System.currentTimeMillis()
        return parityEquationsSeriesBody("", g, baseline, null, null, true, 12, 200_000, false, false, maxCandidates, 3_000_000L, deadlineMs,
            true, true, false, true, res, {}, t0, { "" }, false)
    }

    /** [parityAutFull] for a small piece or component (star route, piece types), 2026-11-25 (ATTACK_R, S3 gadget pieces):
     *  when the candidate listing hits its cap (STOP_TOO_MANY_CANDIDATES / STOP_CANDIDATE_NODES) or the candidate sets are not groups (STOP_NOT_A_GROUP) the piece is handed to
     *  [irAutomorphisms] -- our exhaustive individualise-and-refine search; every generator is checked as an automorphism
     *  preserving the colouring, and |Aut| is the product of the basic orbit lengths. COMPONENT_IR=0 restores the old stop. */
    internal fun pieceAut(g: Graph, baseline: Array<Content>, deadlineMs: Long): ParityResult {
        val res = parityAutFull(g, baseline, deadlineMs = deadlineMs)
        if (res.status == "EXACT" && res.generators != null) return res
        if (!dialysis.util.Flags.on("COMPONENT_IR") || (res.status != "STOP_TOO_MANY_CANDIDATES" && res.status != "STOP_CANDIDATE_NODES" && !res.status.startsWith("STOP_NOT_A_GROUP"))) return res
        val ir = ParityResult(); val t0 = System.currentTimeMillis()
        return try { irAutomorphisms(g, baseline, ir, null, null, if (deadlineMs == Long.MAX_VALUE) Long.MAX_VALUE else t0 + deadlineMs, say = {})
                         .also { it.stopDetail = "piece IR after [${res.status}]"; println("PIECEIR n=${g.n} after=${res.status} |Aut|=${it.autStr} gens=${it.generators?.size} ${(System.currentTimeMillis() - t0) / 1000.0}s") } }
               catch (e: StopReason) { println("PIECEIR n=${g.n} after=${res.status} FAILED ${e.status} ${(System.currentTimeMillis() - t0) / 1000.0}s"); res.stopDetail = "${res.stopDetail}; piece IR: ${e.detail}"; res }
    }

    /** Coloured isomorphism (g, A) -> (g, B) by exhaustive individualise-and-refine (2026-11-25, ATTACK_R: symbolic-giant
     *  queries on non-abelian blocks): phi with B[phi(v)] = A[v], checked as an automorphism of g; null if none exists.
     *  The base is built on the A side as in [irAutomorphisms]; on the B side every tuple whose refined colour multiset
     *  matches at each depth is tried, so "null" is exact. StopReason on budget/deadline (deadline absolute). */
    internal fun irIso(g: Graph, A: Array<Content>, B: Array<Content>, deadline: Long, maxBaseLen: Int = 600, searchBudget: Int = 200_000): IntArray? {
        val sa = LongArray(g.n) { sha64(A[it].serialize()) }; val sb = LongArray(g.n) { sha64(B[it].serialize()) }
        fun seedFor(s0: LongArray, tuple: List<Int>) = s0.copyOf().also { x -> tuple.forEachIndexed { i, v -> x[v] = mix64(x[v] xor (0x5EED0000L + i)) } }
        val base = mutableListOf<Int>(); val prefT = mutableListOf<Int>(); val prefCol = mutableListOf<LongArray>()
        while (true) {
            if (System.currentTimeMillis() > deadline) throw StopReason("STOP_TIME", "irIso: time budget exceeded while building the base")
            val sd = seedFor(sa, base); val t = hashWlStableRound(g, sd, g.n + 2); val col = hashWlRounds(g, sd, t)
            prefT.add(t); prefCol.add(col)
            val cells = (0 until g.n).groupBy { col[it] }.values.filter { it.size > 1 }
            if (cells.isEmpty()) break
            if (base.size >= maxBaseLen) throw StopReason("STOP_BASE_TOO_LONG", "irIso: base longer than $maxBaseLen")
            base.add(cells.minWith(compareBy({ it.size }, { it.min() })).min())
        }
        val lenB = base.size; val sortedPref = prefCol.map { it.copyOf().also { a -> a.sort() } }
        var nodes = 0
        fun search(tuple: MutableList<Int>): IntArray? {
            if (++nodes > searchBudget) throw StopReason("STOP_SEARCH_BUDGET", "irIso: more than $searchBudget refinement nodes")
            if (System.currentTimeMillis() > deadline) throw StopReason("STOP_TIME", "irIso: time budget exceeded in the search")
            val j = tuple.size; val col = hashWlRounds(g, seedFor(sb, tuple), prefT[j])
            if (!col.copyOf().also { it.sort() }.contentEquals(sortedPref[j])) return null
            if (j == lenB) {
                val where = HashMap<Long, Int>(g.n * 2).apply { col.forEachIndexed { v, x -> put(x, v) } }
                val phi = IntArray(g.n) { v -> where.getValue(prefCol[lenB][v]) }
                val ok = (0 until g.n).all { u -> B[phi[u]] == A[u] && g.adj[u].all { x -> java.util.Arrays.binarySearch(g.adj[phi[u]], phi[x]) >= 0 } }
                return if (ok) phi else null
            }
            val want = prefCol[j][base[j]]
            for (u in 0 until g.n) if (col[u] == want && u !in tuple) { tuple.add(u); val r = search(tuple); tuple.removeAt(tuple.size - 1); if (r != null) return r }
            return null
        }
        return search(mutableListOf())
    }

    /** Invariant mode (set only inside [parityAutOf]): classes in canonical colour order, candidate sets from
     *  [candidateRestrictionsInvariant], no orbit query -- so EXACT vs STOP (and which STOP) depends only on the
     *  coloured graph up to isomorphism, never on vertex numbering. */
    internal var invariantStops = false

    /** The series parity/coset solver on an in-memory coloured graph (no file, no Traces cross-check, no time
     *  deadline -- only the count budgets, so the outcome depends on (g, baseline) alone). Used by SliceGroupTest
     *  as the slice invariant (Christos, 2026-09-28). */
    internal fun parityAutOf(g: Graph, baseline: Array<Content>, cosetMode: Boolean = false, nodeCap: Long = 5000): ParityResult {
        val res = ParityResult(); val t0 = System.currentTimeMillis()
        candidateNodeCap = nodeCap; invariantStops = true
        try {
            return parityEquationsSeriesBody("", g, baseline, null, null, true, 12, 200_000, false, true, 5000, 3_000_000L, Long.MAX_VALUE,
                false, cosetMode, false, false, res, {}, t0, { "" }, false)
        } finally { candidateNodeCap = Long.MAX_VALUE; invariantStops = false }
    }

    /** Base length of the last candidate construction (complexity bookkeeping). */
    internal var lastBaseLen = 0

    internal var lastBase: List<Int> = emptyList()

    /** Two-sided (coset) mode, set only inside [parityIsoCount]: the IMAGE colouring H'. The solver then counts the
     *  isomorphisms H -> H' instead of |Aut(H)| (see [crossCandidates] and the twist in the pair constraints). */
    internal var twistImage: Array<Content>? = null

    /** Batch two-sided mode (2026-09-29 speed-up): H is solved ONCE, then image colourings are pulled from this supplier one
     *  at a time; it receives the previous answer (true / false / null = stopped) and witness, and returns the next image or
     *  null to finish. */
    internal var twistSupplier: ((Boolean?, IntArray?) -> Array<Content>?)? = null

    internal var twistOnGroup: ((ParityResult) -> Unit)? = null

    internal var twistQueryBudgetMs = 3_600_000L

    /** SC_ENFORCE_B2=1 (2026-11-01, paper 5 (B2)): each query of [parityIsoBatch] gets the batch's work budget (overBudget
     *  and the cross-candidate DFS check it); 0 = off. */
    internal var queryWorkCap = 0L

    /** Deterministic budget (2026-09-30): when set, the GROUP phase stops on accumulated work instead of wall-clock time,
     *  so the outcome -- e.g. which depth the stabiliser chain takes -- is the same on every machine and every run.
     *  Units: vertex + adjacency visits of the canonical refinement, plus class-size-weighted search and pair-table
     *  steps. The query phase of [parityIsoBatch] keeps its own wall-clock budget. */
    internal var workBudget = Long.MAX_VALUE

    internal var work = 0L

    /** Weight of one allowed-pair / relation step of the coset search relative to one refinement unit: those steps go through
     *  boxed hash sets and digit lookups (~50 ns) where a refinement unit is an array visit (~2.5 ns). Measured 2026-10-01 on
     *  hypercube-8 depth 2 (4.5e9 unweighted units took 215 s, i.e. ~2e7/s against the calibrated ~4e8/s). */
    internal val SEARCH_W = 20L

    /** work spent in the group phase of the last [parityIsoBatch] call (before its query phase) */
    internal var groupWork = 0L

    internal fun overBudget(deadline: Long) = if (workBudget != Long.MAX_VALUE) work > workBudget else System.currentTimeMillis() > deadline

    /** Solve H = (g, [dom]) once, then answer "is there an isomorphism H -> (g, img)?" for every image [next] supplies.
     *  Result: the ParityResult of H (autOrder = |Aut(H)|); answers go back through [next]. */
    internal fun parityIsoBatch(g: Graph, dom: Array<Content>, next: (Boolean?, IntArray?) -> Array<Content>?, deadlineMs: Long = 60_000,
                                queryBudgetMs: Long = 3_600_000, onGroup: ((ParityResult) -> Unit)? = null, maxCandidates: Int = 20_000,
                                workBudget: Long = Long.MAX_VALUE): ParityResult {
        val res = ParityResult(); val t0 = System.currentTimeMillis()
        twistSupplier = next; twistOnGroup = onGroup; twistQueryBudgetMs = queryBudgetMs
        this.workBudget = workBudget; work = 0L; groupWork = -1L
        queryWorkCap = if (System.getenv("SC_ENFORCE_B2") == "1" && workBudget != Long.MAX_VALUE) workBudget else 0L
        // SERIES_SAY=1 (2026-10-11, diagnostics): print the series solver's progress for the group phase; SC_QUERY_MS caps
        // the query phase (default 1 h)
        System.getenv("SC_QUERY_MS")?.toLongOrNull()?.let { twistQueryBudgetMs = it }
        val quietGroup = System.getenv("SERIES_SAY") != "1"
        try {
            return parityEquationsSeriesBody("", g, dom, null, null, quietGroup, 12, (System.getenv("SERIES_MAX_NODES")?.toIntOrNull() ?: 200_000), false, false, maxCandidates, 3_000_000L, deadlineMs,
                true, true, false, true, res, {}, t0, { "" }, false)
        } finally { twistSupplier = null; twistOnGroup = null; twistImage = null; this.workBudget = Long.MAX_VALUE; queryWorkCap = 0L; if (groupWork < 0) groupWork = work }
    }

    /** Maps C -> C' (positions) induced by [base] (members of C, H side) and image tuples in C' on the H' side. */
    internal fun crossCandidates(g: Graph, c: IntArray, cImg: IntArray, seedDom: (List<Int>) -> LongArray, seedImg: (List<Int>) -> LongArray,
                                posIn: IntArray, cap: Int, base: List<Int>, maxCandidates: Int): List<List<Int>> {
        val prefT = ArrayList<Int>(); val prefCol = ArrayList<LongArray>()
        for (k in 1..base.size) { val sd = seedDom(base.subList(0, k)); val t = hashWlStableRound(g, sd, cap); val col = hashWlRounds(g, sd, t); prefT.add(t); prefCol.add(LongArray(c.size) { col[c[it]] }) }
        val depth = base.size; val sortedPref = prefCol.map { it.copyOf().also { a -> a.sort() } }
        val perms = mutableListOf<List<Int>>(); var nodes = 0L
        fun dfs(tuple: MutableList<Int>) {
            if (++nodes > 5_000_000L) throw StopReason("STOP_CANDIDATE_NODES", "cross candidates: more than 5M partial maps")
            work += g.n.toLong() + cImg.size   // the seed copy and the sorted image colours (hashWlRounds charges only its rounds)
            if (workBudget != Long.MAX_VALUE && work > workBudget) throw StopReason("STOP_QUERY_WORK", "cross candidates: query over its work budget")
            if (perms.size > maxCandidates) throw StopReason("STOP_TOO_MANY_CANDIDATES", "cross candidates: more than $maxCandidates")
            val d = tuple.size
            if (d > 0) {
                val col = hashWlRounds(g, seedImg(tuple), prefT[d - 1]); val on = LongArray(cImg.size) { col[cImg[it]] }
                if (!on.copyOf().also { it.sort() }.contentEquals(sortedPref[d - 1])) return
                if (d == depth) { val where = HashMap<Long, Int>().apply { on.forEachIndexed { i, x -> put(x, i) } }
                    perms.add(List(c.size) { i -> where.getValue(prefCol[depth - 1][i]) }); return }
                val want = prefCol[d - 1][posIn[base[d]]]
                for (i in cImg.indices) if (on[i] == want && cImg[i] !in tuple) { tuple.add(cImg[i]); dfs(tuple); tuple.removeAt(tuple.size - 1) }
            } else for (s0 in cImg) { tuple.add(s0); dfs(tuple); tuple.removeAt(tuple.size - 1) }
        }
        dfs(mutableListOf())
        return perms.distinct()
    }

    /** Node budget for [candidateRestrictions]' DFS over partial maps; unbounded except inside [parityAutOf]. Nets (slice
     *  graphs of projective planes) give that DFS no pruning at all, so without a count budget it never returns. */
    // SERIES_AUTPRUNE counters (diagnostic)
    var autPruneGens = 0L; var autPruneSkipped = 0L

    internal val sharedAutGens = ArrayList<IntArray>()

    internal var lastFullMaps: List<IntArray>? = null   // SERIES_DERIVE: full maps of the last candidateRestrictions result

    internal var lastGenAutOk = false                   // SERIES_GENAUT: last enumeration had leaves discrete on V

    internal var lastTcGens: List<IntArray>? = null     // SERIES_TCGROUP: generators of <T_C> (positions of C), last class

    internal var lastTcConditional = false              // SERIES_TCGROUP: <T_C> from TCPRUNE (conditional on Conjecture 11.1)

    internal var lastTcKStop = false                    // SERIES_TCGROUP: Aut = <verified automorphisms> after this class

    internal var sharedAutGraph: Graph? = null; internal var sharedAutSeed: LongArray? = null   // what sharedAutGens is valid for

    internal var candidateNodeCap = Long.MAX_VALUE

    internal fun parityEquationsSeriesBody(path: String, g: Graph, baseline: Array<Content>, aIn: Int?, bIn: Int?, quiet: Boolean, maxBase: Int, maxNodes: Int, usePi: Boolean,
                                          computeOrbits: Boolean, maxCandidates: Int, maxPairTable: Long, deadlineMs: Long, generalPrimes: Boolean, cosetMode: Boolean,
                                          irFallback: Boolean, nonSolvableStage: Boolean, res: ParityResult, say: (String) -> Unit, t0: Long, el: () -> String,
                                          crossCheck: Boolean): ParityResult {
        fun stop(status: String): ParityResult { res.status = status; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; say("-> $status"); return res }
        sharedAutGens.clear(); sharedAutGraph = null   // SERIES_AUTPRUNE: generators are valid only for this graph and this baseline colouring
        val classes = (0 until g.n).groupBy { baseline[it] }.values.map { it.sorted().toIntArray() }.filter { it.size > 1 }
            .let { cl -> if (invariantStops) cl.sortedBy { baseline[it[0]].serialize() } else cl }
        res.n = g.n; res.m = g.m; res.piClasses = baseline.toHashSet().size; res.nonSingleton = classes.size
        res.classSizes = classes.groupingBy { it.size }.eachCount().toSortedMap().toString()
        say("==== $path -- SERIES PARITY EQUATIONS (n=${g.n} m=${g.m}, base partition ${if (usePi) "PI" else "canonical hash-1-WL"}) ====")
        say("[${el()}] PI: ${res.piClasses} classes, non-singleton ${classes.size}, sizes ${res.classSizes}")
        var a = aIn; var b = bIn
        if (a == null && b == null) {
            val (sub0, _) = g.induced(IntArray(g.n) { it })
            val r = dialysis.decomposition.defaultRootRule(sub0, baseline)
            val mate = (0 until g.n).firstOrNull { it != r && baseline[it] == baseline[r] }
            if (mate != null) { a = r; b = mate } else classes.minByOrNull { it.min() }?.let { a = it[0]; b = it[1] }
        }
        if (invariantStops || twistImage != null || twistSupplier != null) { a = null; b = null }
        val classBases = ArrayList<List<Int>>()
        val seedBase = LongArray(g.n) { sha64(baseline[it].serialize()) }
        val seedFor = { tuple: List<Int> -> seedBase.copyOf().also { s0 -> tuple.forEachIndexed { i, v -> s0[v] = mix64(s0[v] xor (0x5EED0000L + i)) } } }
        val classOf = IntArray(g.n) { -1 }; classes.forEachIndexed { i, c -> for (v in c) classOf[v] = i }
        val posIn = IntArray(g.n) { -1 }; classes.forEach { c -> c.forEachIndexed { i, v -> posIn[v] = i } }
        val excl = IntArray(1)
        var primesAll = listOf(2, 3, 2, 3, 2, 3)
        val ser = ArrayList<Series>()
        var deadline = if (deadlineMs == Long.MAX_VALUE) Long.MAX_VALUE else t0 + deadlineMs   // var: batch mode resets it for the query phase
        val details = mutableListOf<String>()
        // With generalPrimes: first collect every class's candidate set, then take the primes dividing any |T_C|.
        val candidateSets = ArrayList<Set<List<Int>>>()
        // SERIES_DERIVE=1 (2026-10-06, plain stage-1 solves only): classes are processed smallest first; once a class's
        // candidates come with full maps of V (leaves discrete on V), every later class gets T_C2 = {phi|C2 : phi a full map of
        // an element of T_C1} without enumeration. It contains Aut|C2: an automorphism restricts into T_C1, and by
        // equivariance its leaf's full map is that automorphism. Default off.
        val tcGroup = System.getenv("SERIES_TCGROUP") == "1" && System.getenv("SERIES_AUTPRUNE") == "1" && twistImage == null && twistSupplier == null && !invariantStops
        val tcGensArr = arrayOfNulls<List<IntArray>>(classes.size); var tcCond = false
        val derive = !tcGroup && System.getenv("SERIES_DERIVE") == "1" && twistImage == null && twistSupplier == null && !invariantStops
        val setArr = arrayOfNulls<Set<List<Int>>>(classes.size); val baseArr = arrayOfNulls<List<Int>>(classes.size)
        var derivedMaps: List<IntArray>? = null; var derivedBase: List<Int>? = null
        val order = if (derive || tcGroup || System.getenv("SERIES_GENAUT") == "1") classes.indices.sortedBy { classes[it].size } else classes.indices.toList()
        for (ci0 in order) {
            val c = classes[ci0]
            if (derivedMaps != null) {
                val dm = derivedMaps
                val dp = dm.map { phi -> List(c.size) { i -> posIn[phi[c[i]]] } }.distinct()
                say("   class of size ${c.size}: candidates derived from full maps (${dp.size})"); println("DERIVE class=${c.size} |T_C|=${dp.size} from ${dm.size} full maps")
                setArr[ci0] = dp.toSet(); baseArr[ci0] = derivedBase; res.maxT = maxOf(res.maxT, dp.size); continue
            }
            // with the fallback enabled, candidate listing gets a third of the budget; running out hands over to the fallback
            val candDeadline = if (irFallback && deadline != Long.MAX_VALUE) t0 + deadlineMs / 3 else deadline
            // 2026-10-12 (paper 4, "series stage waste"): on PI-blind uniform classes (hidden-STS covers of J(19,2) / J(31,2))
            // the candidate DFS ran into the time share above (~400 s) and the IR fallback then finished in 9 / 152 s. With the
            // fallback enabled, cap the DFS deterministically by work: one node costs about one refinement (~ n + m units), so
            // at most max(20,000, SERIES_CAND_WORK / (n + m)) nodes; the cap hands over like the others. OPT-IN here (off unless
            // SERIES_CAND_WORK is set; 2e9 used in the second paper) so the first paper's results reproduce from the defaults.
            val savedCap = candidateNodeCap
            val candWork = System.getenv("SERIES_CAND_WORK")?.toLongOrNull()
            if (irFallback && !invariantStops && candWork != null) {
                val w = candWork
                candidateNodeCap = minOf(candidateNodeCap, maxOf(20_000L, w / maxOf(1L, g.n.toLong() + adjTotal(g) / 2)))
            }
            val perms = try { if (invariantStops) candidateRestrictionsInvariant(g, c, seedFor, posIn, g.n + 2, excl, maxBase, maxCandidates) else candidateRestrictions(g, c, seedFor, posIn, g.n + 2, excl, maxBase, maxCandidates, candDeadline)
                                  ?: candidateRestrictions(g, c, seedFor, posIn, g.n + 2, excl, maxBase, maxCandidates, candDeadline, baseRule = 1)
                                      ?.also { say("   class of size ${c.size}: default base too long, largest-cell base used") }
                                  ?: candidateRestrictions(g, c, seedFor, posIn, g.n + 2, excl, maxBase, maxCandidates, candDeadline, baseRule = 2)
                                      ?.also { say("   class of size ${c.size}: default base too long, smallest-cell base used") } }
                        catch (e: StopReason) {
                            candidateNodeCap = savedCap
                            if (irFallback && (e.status == "STOP_TOO_MANY_CANDIDATES" || e.status == "STOP_TIME" || e.status == "STOP_CANDIDATE_NODES")) {
                                say("   candidate list too large (${e.detail}) -> generator-based IR fallback")
                                return try { irAutomorphisms(g, baseline, res, a, b, deadline, say = say).also { it.seconds = (System.currentTimeMillis() - t0) / 1000.0; it.stopDetail = "fallback: ${e.detail}" } }
                                       catch (e2: StopReason) { res.stopDetail = "fallback after [${e.detail}] failed: ${e2.detail}"; stop(e2.status) }
                            }
                            res.stopDetail = e.detail; return stop(e.status)
                        }
            candidateNodeCap = savedCap
            if (perms == null) {
                if (irFallback) {
                    say("   base too long for class of size ${c.size} -> generator-based IR fallback")
                    return try { irAutomorphisms(g, baseline, res, a, b, deadline, say = say).also { it.seconds = (System.currentTimeMillis() - t0) / 1000.0; it.stopDetail = "fallback: class of size ${c.size} needs a base > $maxBase" } }
                           catch (e2: StopReason) { res.stopDetail = "fallback failed: ${e2.detail}"; stop(e2.status) }
                }
                res.stopDetail = "class of size ${c.size}: individualising $maxBase base vertices does not split it into singletons"; return stop("STOP_BASE_TOO_LONG(>$maxBase)")
            }
            setArr[ci0] = perms.toSet(); baseArr[ci0] = lastBase; res.maxT = maxOf(res.maxT, perms.size); res.maxBaseLen = maxOf(res.maxBaseLen, lastBaseLen)
            if (derive && lastFullMaps != null) { derivedMaps = lastFullMaps; derivedBase = lastBase }
            if (tcGroup) { tcGensArr[ci0] = lastTcGens ?: emptyList(); tcCond = tcCond || lastTcConditional }
            if (tcGroup && lastTcKStop) {
                val kGens = sharedAutGens.toList()
                val onC = kGens.map { h -> IntArray(c.size) { j -> posIn[h[c[j]]] } }
                val ord = PermGroup.of(c.size, onC.filter { !Perms.isId(it) }).order
                res.autOrder = ord.toDouble(); res.autStr = "%.6g".format(res.autOrder); res.generators = kGens
                res.stopDetail = "TCGROUP early stop: Aut = <${kGens.size} verified automorphisms>, |<K|_C>| = |<T_C>| on a class of size ${c.size} with leaves discrete on V (unconditional: every pruning element is the restriction of a verified automorphism, TCCERTK)"
                println("TCGROUP |Aut| = $ord (early stop) EXACT")
                res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res
            }
            // SERIES_GENAUT=1 (2026-10-06): the class's leaves are discrete on V, so every automorphism of (G, baseline) is
            // determined by the image of the base; the pruned enumeration visits, for every automorphism a, either a's leaf
            // (verified, a joins K) or a K-image of an explored leaf l with a = k l, and then l = k^-1 a is an automorphism in K.
            // Hence Aut(G, baseline) = K = <verified leaf automorphisms>; |K| by nauty's schreier.c. Plain stage-1 solves only.
            if (System.getenv("SERIES_GENAUT") == "1" && lastGenAutOk && twistImage == null && twistSupplier == null && !invariantStops) {
                val kGens = sharedAutGens.toList()
                // |K| on the restriction to this class (faithful: the base, inside the class, fixes all of V).
                // Default since 2026-12-07: deterministic, by PermGroup's Schreier-Sims after reducing the generator list by
                // membership sifting (at most log2|K| kept). SERIES_GENAUT_DET=0 restores the releases' nauty schreier.c
                // (TracesJni.groupOrderFromGenerators): randomised and one-sided; with many generators its random elements can be
                // far from uniform (on cfiJ6_3, 16,755 generators, class 360, it returned 1.70e24 instead of 3.40e24 in one run,
                // the correct value in another).
                val genautDet = System.getenv("SERIES_GENAUT_DET") != "0"
                val onC = kGens.map { h -> IntArray(c.size) { j -> posIn[h[c[j]]] } }.let { l -> if (genautDet) l.filter { !Perms.isId(it) } else l }
                val order = if (genautDet) {
                    val reduced = PermGroup.reduceGenerators(c.size, onC)
                    val ordBig = PermGroup.of(c.size, reduced).order
                    println("GENAUT deterministic Schreier-Sims: ${onC.size} generators reduced to ${reduced.size}, |K| = $ordBig")
                    ordBig.toDouble()
                } else if (kGens.isEmpty()) 1.0 else traces.groupOrderFromGenerators(c.size, onC)
                res.autOrder = order; res.autStr = "%.6g".format(order); res.generators = kGens
                res.stopDetail = "generator shortcut: Aut = <${kGens.size} verified automorphisms>, leaves of a class of size ${c.size} discrete on V (base ${lastBaseLen})"
                say("[${el()}] ${res.stopDetail}; |Aut| = ${res.autStr}"); println("GENAUT |Aut| = ${res.autStr} from ${kGens.size} generators")
                res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res
            }
        }
        if (tcGroup) {
            // Aut(G, baseline) = Stab_P(E), P = prod_C <T_C> lifted to V: P contains Aut(G, baseline) (see candidateRestrictions),
            // and every element of P preserving the edge set is an automorphism (P preserves the baseline classes). Luks.
            val pGens = ArrayList<IntArray>(); var pOrder = java.math.BigInteger.ONE
            for ((ci, c) in classes.withIndex()) { val gl = tcGensArr[ci] ?: continue; if (gl.isEmpty()) continue
                pOrder = pOrder.multiply(PermGroup.of(c.size, gl).order)
                for (h in gl) { val q = IntArray(g.n) { it }; for (i in c.indices) q[c[i]] = c[h[i]]; pGens.add(q) } }
            say("[${el()}] TCGROUP: |P| = prod |<T_C>| = $pOrder over ${classes.size} classes")
            val edges = ArrayList<IntArray>(); for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) edges.add(intArrayOf(u, w))
            // 2026-10-18: Stab_P(E) obeys the series deadline (checked at every progress line). Before, it ran past it: on
            // S3-rc64 (Xeon) it was still at the orbits of P after 1,800 s, while the Luks fallback solves it in 24 s.
            val aut = if (pGens.isEmpty()) PermGroup.of(g.n, emptyList()) else try {
                val (cs, l) = dialysis.group.LuksIso.edgeSetIso(PermGroup.ofOrder(g.n, pGens, pOrder), edges, edges) {
                    say("    [${el()}] $it")
                    if (overBudget(deadline)) throw StopReason("STOP_TIME", "time budget exceeded in Stab_P(E) (TCGROUP), |P| = $pOrder") }
                println("TCGROUP Luks calls=${l.calls} maxBranch=${l.maxBranch} giants=${l.giants} maxGiantDeg=${l.giantMaxDegree}")
                cs!!.group } catch (e: StopReason) { res.stopDetail = e.detail; return stop(e.status) }
            res.autOrder = aut.order.toDouble(); res.autStr = "%.6g".format(res.autOrder); res.generators = aut.generators
            res.stopDetail = "TCGROUP: Aut = Stab_P(E), |P| = $pOrder" + (if (tcCond) " (CONDITIONAL on Conjecture 11.1: pruned with the leaf group)" else "")
            println("TCGROUP |Aut| = ${aut.order} |P| = $pOrder${if (tcCond) " CONDITIONAL" else ""}")
            res.status = if (tcCond) "COND_EXACT" else "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res
        }
        for (i in classes.indices) { candidateSets.add(setArr[i]!!); classBases.add(baseArr[i]!!) }
        val maxCycles = 8
        val primeCycle = if (generalPrimes) candidateSets.flatMap { primeFactors(it.size) }.toSortedSet().toList().ifEmpty { listOf(2) } else listOf(2, 3)
        val mixed = nonSolvableStage && generalPrimes && cosetMode   // non-abelian levels exist only in coset mode
        if (generalPrimes) primesAll = if (mixed) List(maxCycles) { primeCycle + 0 }.flatten() else List(maxCycles) { primeCycle }.flatten()
        for ((ci, c) in classes.withIndex()) {
            val tset = candidateSets[ci]
            val (srG, whyG) = if (mixed) buildSeriesMixed(tset, c.size, primeCycle, maxCycles)
                else if (generalPrimes) buildSeriesGeneral(tset, c.size, primeCycle, maxCycles) else (buildSeries(tset, c.size, primesAll) to "")
            val sr = srG
            if (sr == null) {
                res.notGroup++
                val id = Perm.id(c.size)
                val isGroup = Perm.isGroup(tset, c.size)
                val why = if (generalPrimes && whyG.isNotEmpty()) whyG else if (!isGroup) "candidate set T_C (|T|=${tset.size}) is NOT a group (not closed under composition)" else {
                    fun order(x: List<Int>): Int { var r = x; var k = 1; while (r != id) { r = Perm.comp(x, r); k++ }; return k }
                    var m = tset.size; var e2 = 0; var e3 = 0; while (m % 2 == 0) { m /= 2; e2++ }; while (m % 3 == 0) { m /= 3; e3++ }
                    "T_C is a group of order ${tset.size} = 2^$e2*3^$e3*$m with element orders ${tset.groupingBy { order(it) }.eachCount().toSortedMap()}, " +
                        "but has no normal series with elementary-abelian factors along primes $primesAll" + if (m > 1) " (order has a prime factor > 3)" else ""
                }
                details.add("class of size ${c.size}: $why")
                say("   class size ${c.size}: $why")
                continue
            }
            ser.add(sr)
        }
        res.excluded = excl[0]
        if (res.notGroup > 0) {
            res.stopDetail = "${res.notGroup} class(es) failed: " + details.groupingBy { it.replace(Regex("class of size \\d+: "), "") }.eachCount().entries.joinToString(" ; ") { (k, v) -> "${v}x [$k]" }
            if (irFallback) {   // the generator-based engine needs neither solvability nor a series
                val why = res.stopDetail
                say("   no layered series (${why.take(80)}) -> generator-based IR fallback")
                return try { irAutomorphisms(g, baseline, res, a, b, deadline, say = say).also { it.seconds = (System.currentTimeMillis() - t0) / 1000.0; it.stopDetail = "fallback: $why" } }
                       catch (e2: StopReason) { res.stopDetail = "fallback after [$why] failed: ${e2.detail}"; stop(e2.status) }
            }
            return stop(when {
                details.any { it.contains("is NOT a group") } -> "STOP_NOT_A_GROUP"
                details.any { it.contains("NOT solvable") } -> "STOP_NOT_SOLVABLE"
                else -> "STOP_NO_SERIES" })
        }
        val levels = (primesAll.indices).filter { l -> ser.any { it.k[l] > 0 } }
        val primes = levels.map { primesAll[it] }
        say("[${el()}] series levels (prime:total dims) " + levels.joinToString(" ") { l -> if (primesAll[l] == 0) "NA:${ser.count { it.k[l] > 0 }}cls(max ${ser.maxOf { it.na[l]?.size ?: 1 }})" else "${primesAll[l]}:${ser.sumOf { it.k[l] }}" } +
            "; max |T| ${ser.maxOfOrNull { it.elems.size } ?: 1}")
        val off = levels.map { l -> IntArray(classes.size).also { o -> var acc = 0; for (i in classes.indices) { o[i] = acc; acc += ser[i].k[l] } } }
        val nv = levels.map { l -> ser.sumOf { it.k[l] } }
        res.nVars = nv.sum()
        // allowed pairs
        val pairEdges = HashMap<Pair<Int, Int>, MutableList<Pair<Int, Int>>>()
        for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) {
            val cu = classOf[u]; val cw = classOf[w]
            if (cu < 0 && cw < 0) continue
            pairEdges.getOrPut(if (cu <= cw) cu to cw else cw to cu) { mutableListOf() }.add(u to w)
        }
        // two-sided mode: global vertex map xi (cross candidate x0 per class, counterpart per singleton)
        val xi = IntArray(g.n) { it }
        twistImage?.let { imgCol ->
            val imgKey = Array(g.n) { imgCol[it].serialize() }; val domKey = Array(g.n) { baseline[it].serialize() }
            val imgByKey = (0 until g.n).groupBy { imgKey[it] }
            // 2026-11-23 (playbook S2c crash "Key ... is missing in the map"): different colour multisets -> no colour-
            // preserving map exists; answer "not isomorphic" as the empty cross-candidate case below does
            if (imgKey.sorted() != domKey.sorted()) { res.autOrder = 0.0; res.stopDetail = "colour multisets differ"; res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
            val seedImgBase = LongArray(g.n) { sha64(imgKey[it]) }
            val seedImg = { tuple: List<Int> -> seedImgBase.copyOf().also { s0 -> tuple.forEachIndexed { i, v -> s0[v] = mix64(s0[v] xor (0x5EED0000L + i)) } } }
            for (v in 0 until g.n) if (classOf[v] < 0) xi[v] = imgByKey.getValue(domKey[v]).single()
            for ((ci, c) in classes.withIndex()) {
                val cImg = imgByKey.getValue(domKey[c[0]]).sorted().toIntArray()
                val xs = try { crossCandidates(g, c, cImg, seedFor, seedImg, posIn, g.n + 2, classBases[ci], maxCandidates) } catch (e: StopReason) { res.stopDetail = e.detail; return stop(e.status) }
                if (xs.isEmpty()) { res.autOrder = 0.0; res.stopDetail = "no cross candidate for a class of size ${c.size}"; res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
                val x0 = xs[0]; val inv = IntArray(c.size); x0.forEachIndexed { i, j -> inv[j] = i }
                val back = xs.map { x -> List(c.size) { i -> inv[x[i]] } }.toSet()
                if (back != candidateSets[ci]) { res.autOrder = 0.0; res.stopDetail = "cross set is not a coset x0 o T_C for a class of size ${c.size}"; res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
                for ((i, v) in c.withIndex()) xi[v] = cImg[x0[i]]
            }
        }
        val allEdges: HashSet<Pair<Int, Int>>? = if (twistImage == null) null else HashSet<Pair<Int, Int>>().also { h -> for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) h.add(u to w) }
        if (allEdges != null) for (u in 0 until g.n) for (w in g.adj[u]) if (u < w && classOf[u] < 0 && classOf[w] < 0 && (minOf(xi[u], xi[w]) to maxOf(xi[u], xi[w])) !in allEdges) {
            res.autOrder = 0.0; res.stopDetail = "an edge between fixed vertices is not preserved"; res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
        val constraints = mutableListOf<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>()   // (c1, c2 or -1 for unary), allowed
        // two-sided mode builds the constraints twice: untwisted (the stabiliser group, as usual) and twisted through xi
        val constraintsTw: MutableList<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>? = if (twistImage != null) mutableListOf() else null
        val idXi = IntArray(g.n) { it }
        val invPerm = HashMap<List<Int>, List<Int>>()
        for (twPass in (if (twistImage != null) listOf(false, true) else listOf(false))) {
        val xiCur = if (twPass) xi else idXi
        val consCur = if (twPass) constraintsTw!! else constraints
        for ((key, es) in pairEdges) {
            val (c1, c2) = key
            val edgeSet = es.map { (x, y) -> minOf(x, y) to maxOf(x, y) }.toHashSet()
            val l1 = if (c1 >= 0) ser[c1].elems else listOf(emptyList()); val l2 = if (c2 >= 0 && c2 != c1) ser[c2].elems else listOf(emptyList())
            // Large tables between two DIFFERENT classes: derive p2 from p1 via neighbourhood signatures (N(p2 w) ∩ C1 = p1(N(w) ∩ C1))
            // instead of testing all |T1| x |T2| pairs; only above the old cap, so smaller instances keep the original path.
            res.maxPairTable = maxOf(res.maxPairTable, l1.size.toLong() * l2.size)
            val fastPairs = l1.size.toLong() * l2.size > maxPairTable && c1 >= 0 && c2 >= 0 && c2 != c1
            if (!fastPairs && l1.size.toLong() * l2.size > maxPairTable) {
                if (irFallback) {
                    say("   pair table ${l1.size} x ${l2.size} too large -> generator-based IR fallback")
                    return try { irAutomorphisms(g, baseline, res, a, b, deadline, say = say).also { it.seconds = (System.currentTimeMillis() - t0) / 1000.0; it.stopDetail = "fallback: pair table ${l1.size} x ${l2.size}" } }
                           catch (e2: StopReason) { res.stopDetail = "fallback failed: ${e2.detail}"; stop(e2.status) }
                }
                res.stopDetail = "pair constraint table ${l1.size} x ${l2.size} exceeds $maxPairTable"; return stop("STOP_PAIR_TABLE_TOO_LARGE")
            }
            if (overBudget(deadline)) { res.stopDetail = "time budget exceeded while building pair constraints"; return stop("STOP_TIME") }
            work += l1.size.toLong() * (if (fastPairs) 1L else l2.size.toLong()) * (es.size + 1)
            val allowed = mutableListOf<Pair<List<Int>, List<Int>>>()
            fun edgesOk(p1: List<Int>, p2: List<Int>): Boolean {
                // two-sided pass: phi|_C = xi_C o t_C^-1, so the solution set is Aut(H) o a^-1 -- prefix classes are H_l o y,
                // matching the series digits (additive under LEFT composition) that existsFrom's L_l pruning relies on.
                // (phi = xi o t gave a o Aut(H): prefix classes are cosets of a CONJUGATE of H_l -> false "no" on lattice-6.)
                val q1 = if (twPass) invPerm.getOrPut(p1) { val r = IntArray(p1.size); p1.forEachIndexed { i2, j2 -> r[j2] = i2 }; r.toList() } else p1
                val q2 = if (twPass) invPerm.getOrPut(p2) { val r = IntArray(p2.size); p2.forEachIndexed { i2, j2 -> r[j2] = i2 }; r.toList() } else p2
                val img = { x: Int -> val cx = classOf[x]; when { cx < 0 -> x; cx == c1 -> classes[c1][q1[posIn[x]]]; else -> classes[c2][q2[posIn[x]]] } }
                return es.all { (x, y) -> val u2 = xiCur[img(x)]; val w2 = xiCur[img(y)]; (minOf(u2, w2) to maxOf(u2, w2)) in (allEdges ?: edgeSet) }
            }
            if (fastPairs) {
                val n2 = classes[c2].size
                val nb = Array(n2) { mutableListOf<Int>() }
                for ((x, y) in es) { val (u1, w2) = if (classOf[x] == c1) x to y else y to x; nb[posIn[w2]].add(posIn[u1]) }
                val sig = HashMap<List<Int>, MutableList<Int>>()
                if (!twPass) { for (j in 0 until n2) sig.getOrPut(nb[j].sorted()) { mutableListOf() }.add(j) }
                else {
                    // twisted: phi|_C = xi_C o t_C^-1. For each image vertex z = xi(C2[k]) its C1'-neighbourhood, pulled back
                    // through xi to C1 positions, keys position k; the applied map t2^-1 must send j to such a k.
                    val xiInv = IntArray(g.n); for (v in 0 until g.n) xiInv[xiCur[v]] = v
                    val c1Img = classes[c1].map { xiCur[it] }.toHashSet()
                    for (k in 0 until n2) { val z = xiCur[classes[c2][k]]
                        sig.getOrPut(g.adj[z].filter { it in c1Img }.map { posIn[xiInv[it]] }.sorted()) { mutableListOf() }.add(k) }
                }
                // content -> the element object itself: allowed pairs must hold the very lists of [Series.elems], or every later
                // Series.dig falls back to content-hashing a whole permutation (2026-10-01: hypercube-8 spent most of depth 2 there)
                val t2 = HashMap<List<Int>, List<Int>>(l2.size * 2).also { m -> for (x in l2) m[x] = x }
                for (p1 in l1) {
                    work += n2
                    if (overBudget(deadline)) { res.stopDetail = "time budget exceeded while building pair constraints"; return stop("STOP_TIME") }
                    val q1 = if (twPass) invPerm.getOrPut(p1) { val r = IntArray(p1.size); p1.forEachIndexed { i2, j2 -> r[j2] = i2 }; r.toList() } else p1
                    val cand = Array(n2) { j -> sig[nb[j].map { q1[it] }.sorted()] ?: emptyList<Int>() }
                    if (cand.any { it.isEmpty() }) continue
                    fun fromApplied(a: List<Int>): List<Int> = if (!twPass) a else { val r = IntArray(a.size); a.forEachIndexed { i2, j2 -> r[j2] = i2 }; r.toList() }
                    val p2s = if (cand.all { it.size == 1 }) listOfNotNull(t2[fromApplied(List(n2) { cand[it][0] })])
                              else l2.filter { p2 ->
                                  val applied = if (twPass) invPerm.getOrPut(p2) { val r = IntArray(p2.size); p2.forEachIndexed { i2, j2 -> r[j2] = i2 }; r.toList() } else p2
                                  (0 until n2).all { applied[it] in cand[it] } }
                    for (p2 in p2s) if (edgesOk(p1, p2)) allowed.add(p1 to p2)
                }
                if (allowed.size > maxPairTable) { res.stopDetail = "pair constraint ${l1.size} x ${l2.size}: ${allowed.size} allowed pairs exceed $maxPairTable"; return stop("STOP_PAIR_TABLE_TOO_LARGE") }
                say("   pair (${c1},${c2}) ${l1.size} x ${l2.size}: ${allowed.size} allowed pairs via neighbourhood signatures")
            } else for (p1 in l1) for (p2 in l2) if (edgesOk(p1, p2)) allowed.add(p1 to p2)
            if (allowed.isEmpty()) {
                if (twPass) { res.autOrder = 0.0; res.stopDetail = "a pair constraint has no allowed pair"; res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
                return stop("STOP_EMPTY_CONSTRAINT")
            }
            consCur.add(Triple(c1, if (c2 == c1) -1 else c2, allowed))
        }
        }
        fun affineEqs(pr: Int, m: Int, vs: List<IntArray>): List<Pair<IntArray, Int>>? {
            // EXACT coset test in O(|S| m^2) instead of O(|S|^2): D = {v - x0} lies in span(D), and D is a subgroup iff
            // it IS span(D), i.e. iff |D| (distinct) == q^rank(D). Then the equations are the annihilator of a basis.
            val x0 = vs[0]; val d = vs.map { v -> IntArray(m) { ((v[it] - x0[it]) % pr + pr) % pr } }
            val distinct = d.map { it.toList() }.toHashSet().size
            val basis = rowBasis(pr, m, d)
            if (Math.pow(pr.toDouble(), basis.size.toDouble()) != distinct.toDouble()) return null
            return dualBasis(pr, m, basis).map { y -> y to ((0 until m).sumOf { y[it] * x0[it] } % pr) }
        }
        var nodes = 0; var nonCoset = 0; var aborted = false
        // Optional explicit enumeration of Aut(G) (for orbit counts): every leaf's full affine solution space.
        var enumerate = false; val enumLimit = 200_000
        val uf = IntArray(g.n) { it }
        fun find(x: Int): Int { var r = x; while (uf[r] != r) r = uf[r]; var y = x; while (uf[y] != r) { val nx = uf[y]; uf[y] = r; y = nx }; return r }
        var enumCount = 0; var enumAllOk = true
        fun sigmaOf(levelVecs: List<IntArray>): IntArray {
            val sigma = IntArray(g.n) { it }
            for ((ci, c) in classes.withIndex()) {
                val d = primesAll.indices.map { l -> val li = levels.indexOf(l); if (li < 0) IntArray(0) else IntArray(ser[ci].k[l]) { levelVecs[li][off[li][ci] + it] } }
                val perm = ser[ci].byDigits.getValue(Series.key(d))
                for ((i, v) in c.withIndex()) sigma[v] = c[perm[i]]
            }
            return sigma
        }
        /** DFS over levels. [fixed][li] = chosen level-li solution vector (global over classes). Returns count
         *  of leaves (as a Double) and, if [wantWitness], the first full solution. */
        fun dfs(li: Int, fixed: MutableList<IntArray>, cons: List<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>, wantWitness: Boolean, witness: Array<List<IntArray>?>): Double {
            if (aborted) return 0.0
            if (++nodes > maxNodes) { aborted = true; return 0.0 }; if (nodes > res.dfsNodes) res.dfsNodes = nodes.toLong()
            val q = primes[li]; val l = levels[li]
            val sys = ModPSystem(q, maxOf(nv[li], 1))
            fun prefixOk(ci: Int, x: List<Int>): Boolean {
                val d = ser[ci].dig(x)
                for (lj in 0 until li) { val lv = levels[lj]; val kk = ser[ci].k[lv]; for (j in 0 until kk) if (d[lv][j] != fixed[lj][off[lj][ci] + j]) return false }
                return true
            }
            for ((c1, c2, allowed) in cons) {
                val k1 = if (c1 >= 0) ser[c1].k[l] else 0; val k2 = if (c2 >= 0) ser[c2].k[l] else 0
                val vs = allowed.filter { (p1, p2) -> (c1 < 0 || prefixOk(c1, p1)) && (c2 < 0 || prefixOk(c2, p2)) }
                    .map { (p1, p2) -> (if (c1 >= 0) ser[c1].dig(p1)[l] else IntArray(0)) + (if (c2 >= 0) ser[c2].dig(p2)[l] else IntArray(0)) }
                if (vs.isEmpty()) return 0.0
                if (k1 + k2 == 0) continue
                val eqs = affineEqs(q, k1 + k2, vs) ?: run { nonCoset++; aborted = true; return 0.0 }
                for ((y, rhs) in eqs) {
                    val row = IntArray(sys.nVars)
                    for (j in 0 until k1) row[off[li][c1] + j] = y[j]; for (j in 0 until k2) row[off[li][c2] + j] = y[k1 + j]
                    sys.add(row, rhs)
                }
            }
            val (rank, ok, part) = sys.solve()
            if (!ok) return 0.0
            val free = nv[li] - rank
            if (li == levels.size - 1) {
                if (wantWitness && witness[0] == null) witness[0] = fixed.map { it.copyOf() } + listOf(part!!.copyOf())
                if (enumerate) {
                    val nb0 = sys.nullBasis()
                    var sols = listOf(part!!.copyOf())
                    for (v in nb0) { val more = mutableListOf<IntArray>(); for (s0 in sols) for (e in 1 until q) more.add(IntArray(s0.size) { (s0[it] + e * v[it]) % q }); sols = sols + more; if (enumCount + sols.size > enumLimit) { aborted = true; return 0.0 } }
                    for (sol in sols) {
                        val sigma = sigmaOf(fixed + listOf(sol))
                        enumCount++
                        if (!(0 until g.n).all { u -> g.adj[u].all { x -> g.adj[sigma[u]].contains(sigma[x]) } }) enumAllOk = false
                        for (v in 0 until g.n) { val a0 = find(v); val b0 = find(sigma[v]); if (a0 != b0) uf[a0] = b0 }
                    }
                }
                return Math.pow(q.toDouble(), free.toDouble())
            }
            val nb = sys.nullBasis()
            var total = 0.0
            val sols = mutableListOf(part!!.copyOf())
            for (v in nb) { val more = mutableListOf<IntArray>(); for (s0 in sols) for (e in 1 until q) more.add(IntArray(s0.size) { (s0[it] + e * v[it]) % q }); sols.addAll(more); if (sols.size > maxNodes) { aborted = true; return 0.0 } }
            for (sol in sols) {
                fixed.add(sol); total += dfs(li + 1, fixed, cons, wantWitness, witness); fixed.removeAt(fixed.size - 1)
                if (aborted) return 0.0
                if (wantWitness && witness[0] != null) return total
            }
            return total
        }
        if (cosetMode) {
            // ── COSET MODE: no enumeration. H_l = automorphisms trivial on levels < l; L_l = their level-l digits
            // (a subspace); |Aut| = prod q_l^dim(L_l). For ANY prefix P the liftable level-l digits form a coset
            // of L_l (digits(h' y0) = digits(h') + digits(y0), h' in H_l normal in Aut), so existence checks
            // only walk cosets of L_l. Generators: one witness per basis vector of every L_l. ──
            val last = levels.size - 1
            fun zeroPrefix(li: Int) = List(li) { IntArray(maxOf(nv[it], 1)) }
            var calls = 0
            /** digits a prefix check on class [ci] compares below level [li] (work units per allowed pair and side) */
            fun prefixLen(ci: Int, li: Int): Long { if (ci < 0) return 0L; var s = 0L; for (lj in 0 until li) s += ser[ci].k[levels[lj]]; return s }
            fun filterWork(li: Int, cons: List<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>) =
                SEARCH_W * cons.sumOf { (c1, c2, a) -> a.size.toLong() * (2 + prefixLen(c1, li) + prefixLen(c2, li)) }
            fun systemAt(li: Int, fixed: List<IntArray>, cons: List<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>): ModPSystem? {
                val q = primes[li]; val l = levels[li]
                val sys = ModPSystem(q, maxOf(nv[li], 1))
                fun prefixOk(ci: Int, x: List<Int>): Boolean {
                    val d = ser[ci].dig(x)
                    for (lj in 0 until li) { val lv = levels[lj]; val kk = ser[ci].k[lv]; for (j in 0 until kk) if (d[lv][j] != fixed[lj][off[lj][ci] + j]) return false }
                    return true
                }
                for ((c1, c2, allowed) in cons) {
                    val k1 = if (c1 >= 0) ser[c1].k[l] else 0; val k2 = if (c2 >= 0) ser[c2].k[l] else 0
                    val vs = allowed.filter { (p1, p2) -> (c1 < 0 || prefixOk(c1, p1)) && (c2 < 0 || prefixOk(c2, p2)) }
                        .map { (p1, p2) -> (if (c1 >= 0) ser[c1].dig(p1)[l] else IntArray(0)) + (if (c2 >= 0) ser[c2].dig(p2)[l] else IntArray(0)) }
                    if (vs.isEmpty()) return null
                    if (k1 + k2 == 0) continue
                    work += SEARCH_W * vs.size * (k1 + k2) * (k1 + k2)   // affineEqs: O(|S| m^2)
                    val eqs = affineEqs(q, k1 + k2, vs) ?: throw StopReason("STOP_NOT_COSET", "a prefix-consistent allowed set is not a coset (layer structure not affine)")
                    for ((y, rhs) in eqs) {
                        val row = IntArray(sys.nVars)
                        for (j in 0 until k1) row[off[li][c1] + j] = y[j]; for (j in 0 until k2) row[off[li][c2] + j] = y[k1 + j]
                        sys.add(row, rhs)
                    }
                }
                return sys
            }
            fun rankOf(q: Int, m: Int, vs: List<IntArray>) = ModPSystem(q, m).also { sys -> vs.forEach { sys.add(it, 0) } }.solve().first
            val isNA = BooleanArray(levels.size) { primes[it] == 0 }
            val naOrder = DoubleArray(levels.size) { 1.0 }
            val naGens = arrayOfNulls<List<List<IntArray>>>(levels.size)
            val lb = arrayOfNulls<List<IntArray>>(levels.size)
            val maxCombos = System.getenv("SERIES_MAX_COMBOS")?.toLongOrNull() ?: 4096L   // 2026-10-07: env-overridable (default as before)
            fun combos(q: Int, k: Int): Sequence<IntArray> = sequence {
                if (maxCombos > 4096L) println("CODIM q=$q k=$k reps=${Math.pow(q.toDouble(), k.toDouble()).toLong()}")
                var total = 1L; repeat(k) { total *= q; if (total > maxCombos) throw StopReason("STOP_CODIM", "more than $maxCombos coset representatives to test at one level (spurious codimension too large)") }
                for (code in 0 until total.toInt()) { val c = IntArray(k); var x = code; for (i in 0 until k) { c[i] = x % q; x /= q }; yield(c) }
            }
            /** A full witness (level vectors li..last) extending [fixed], or null. */
            fun existsFrom(li: Int, fixed: List<IntArray>, cons: List<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>, forced: Map<Int, Int>? = null): List<IntArray>? {
                if (++calls > maxNodes) throw StopReason("STOP_TOO_MANY_NODES", "more than $maxNodes existence checks"); if (calls > res.dfsNodes) res.dfsNodes = calls.toLong()
                work += cons.size + 1L
                if (overBudget(deadline)) throw StopReason("STOP_TIME", "time budget exceeded in coset search")
                if (isNA[li]) {
                    // NON-ABELIAN level: exhaustive forward-checked search over the factor elements of the classes
                    // that have one here; each pair's prefix-consistent allowed set gives a binary relation.
                    val l = levels[li]
                    val naCls = classes.indices.filter { ser[it].k[l] > 0 }
                    fun prefixOk(ci: Int, x: List<Int>): Boolean {
                        val d = ser[ci].dig(x)
                        for (lj in 0 until li) { val lv = levels[lj]; val kk = ser[ci].k[lv]; for (j in 0 until kk) if (d[lv][j] != fixed[lj][off[lj][ci] + j]) return false }
                        return true
                    }
                    val dom = HashMap<Int, Set<Int>>(); for (ci in naCls) dom[ci] = (0 until ser[ci].na.getValue(l).size).toHashSet()
                    val bin = HashMap<Int, MutableList<Pair<Int, Map<Int, Set<Int>>>>>()
                    for ((c1, c2, allowed) in cons) {
                        // 2026-10-01: the prefix filter below touches every allowed pair and compares its prefix digits on both
                        // sides; the surviving pairs then go through two digit maps and two relation tables
                        work += SEARCH_W * allowed.size * (2 + prefixLen(c1, li) + prefixLen(c2, li))
                        val k1 = if (c1 >= 0) ser[c1].k[l] else 0; val k2 = if (c2 >= 0) ser[c2].k[l] else 0
                        val vs = allowed.filter { (p1, p2) -> (c1 < 0 || prefixOk(c1, p1)) && (c2 < 0 || prefixOk(c2, p2)) }
                        if (vs.isEmpty()) return null
                        if (k1 + k2 == 0) continue
                        work += SEARCH_W * 4 * vs.size
                        val d1 = vs.map { (p1, _) -> if (k1 > 0) ser[c1].dig(p1)[l][0] else -1 }
                        val d2 = vs.map { (_, p2) -> if (k2 > 0) ser[c2].dig(p2)[l][0] else -1 }
                        if (k1 > 0) dom[c1] = dom.getValue(c1).intersect(d1.toSet())
                        if (k2 > 0) dom[c2] = dom.getValue(c2).intersect(d2.toSet())
                        if (k1 > 0 && k2 > 0) {
                            val fw = HashMap<Int, MutableSet<Int>>(); val bw = HashMap<Int, MutableSet<Int>>()
                            for (i in vs.indices) { fw.getOrPut(d1[i]) { hashSetOf() }.add(d2[i]); bw.getOrPut(d2[i]) { hashSetOf() }.add(d1[i]) }
                            bin.getOrPut(c1) { mutableListOf() }.add(c2 to fw); bin.getOrPut(c2) { mutableListOf() }.add(c1 to bw)
                        }
                    }
                    forced?.forEach { (ci, v) -> dom[ci]?.let { dom[ci] = if (v in it) setOf(v) else emptySet() } }
                    if (dom.values.any { it.isEmpty() }) return null
                    val assign = HashMap<Int, Int>()
                    fun dfsNA(domains: Map<Int, Set<Int>>): List<IntArray>? {
                        work += naCls.size + 1L
                        if (overBudget(deadline)) throw StopReason("STOP_TIME", "time budget exceeded in the non-abelian stage")
                        if (++calls > maxNodes) throw StopReason("STOP_TOO_MANY_NODES", "more than $maxNodes existence checks (non-abelian stage)"); if (calls > res.dfsNodes) res.dfsNodes = calls.toLong()
                        val open = naCls.filter { it !in assign }
                        if (open.isEmpty()) {
                            val vec = IntArray(maxOf(nv[li], 1)); for (ci in naCls) vec[off[li][ci]] = assign.getValue(ci)
                            if (li == last) return listOf(vec)
                            val w = existsFrom(li + 1, fixed + listOf(vec), cons) ?: return null
                            return listOf(vec) + w
                        }
                        val ci = open.minBy { domains.getValue(it).size }
                        for (v in domains.getValue(ci)) {
                            val nd = HashMap(domains); nd[ci] = setOf(v)
                            var ok = true
                            for ((o, rel) in bin[ci].orEmpty()) if (o !in assign && o != ci) {
                                work += SEARCH_W * nd.getValue(o).size
                                val sNew = nd.getValue(o).intersect(rel[v] ?: emptySet()); if (sNew.isEmpty()) { ok = false; break }; nd[o] = sNew
                            }
                            if (!ok) continue
                            assign[ci] = v
                            val w = dfsNA(nd); assign.remove(ci)
                            if (w != null) return w
                        }
                        return null
                    }
                    return dfsNA(dom)
                }
                work += filterWork(li, cons)   // systemAt filters every allowed set by the fixed prefix (digits on both sides)
                val sys = systemAt(li, fixed, cons) ?: return null
                work += sys.rows.size.toLong() * sys.nVars * minOf(sys.rows.size, sys.nVars).coerceAtLeast(1)   // elimination
                val (_, ok, part) = sys.solve(); if (!ok) return null
                if (li == last) return listOf(part!!)
                val q = primes[li]; val m = maxOf(nv[li], 1)
                val bas = sys.nullBasis(); val lset = lb[li]!!
                if (rankOf(q, m, bas + lset) != bas.size) return null            // L_l not inside this affine space: nothing liftable
                work += (bas.size + 1L) * (bas.size + lset.size + 1L) * m * m   // the rank tests below
                val comp = mutableListOf<IntArray>(); val cur = lset.toMutableList()
                for (bv in bas) if (rankOf(q, m, cur + listOf(bv)) > cur.size) { comp.add(bv); cur.add(bv) }
                for (c in combos(q, comp.size)) {
                    work += m.toLong() * (comp.size + 1)
                    val u = IntArray(m) { i -> var v = part!![i]; for (j in comp.indices) v += c[j] * comp[j][i]; ((v % q) + q) % q }
                    val w = existsFrom(li + 1, fixed + listOf(u), cons) ?: continue
                    return listOf(u) + w
                }
                return null
            }
            try {
                for (li in last downTo 0) {
                    if (isNA[li]) {
                        // L_l <= prod_C P_C (P_C = the perfect factor). Chain over the classes: S_i = level-l components on
                        // class i of liftable elements that are the identity on the classes before i; |L_l| = prod |S_i|.
                        // x not in S_i => the whole coset x*K (K = known part of S_i) is excluded, so only ~[P:S_i] + #gens tests.
                        val l = levels[li]
                        val forced = HashMap<Int, Int>(); var ord = 1.0; val gensW = mutableListOf<List<IntArray>>()
                        val sizes = mutableListOf<String>()
                        for (ci in classes.indices.filter { ser[it].k[l] > 0 }) {
                            val qs = ser[ci].na.getValue(l); val idx = HashMap<List<Int>, Int>(); qs.forEachIndexed { i, x -> idx[x] = i }
                            fun mul(i: Int, j: Int) = idx.getValue(Perm.comp(qs[i], qs[j]))
                            fun inv(i: Int) = idx.getValue(Perm.inv(qs[i]))
                            var kset = hashSetOf(0); val kGens = mutableListOf<Int>(); val excl = mutableListOf<Int>()
                            for (x in qs.indices) {
                                if (x in kset) continue
                                if (excl.any { e -> mul(inv(e), x) in kset }) continue
                                val w = existsFrom(li, zeroPrefix(li), constraints, forced + (ci to x))
                                if (w != null) {
                                    gensW.add(w); kGens.add(x)
                                    val cl = hashSetOf(0); val qd = ArrayDeque(listOf(0))
                                    while (qd.isNotEmpty()) { val y = qd.removeFirst(); for (gx in kGens) { val z = mul(y, gx); if (cl.add(z)) qd.add(z) } }
                                    kset = cl
                                } else excl.add(x)
                            }
                            ord *= kset.size; sizes.add("${kset.size}/${qs.size}"); forced[ci] = 0
                        }
                        naOrder[li] = ord; naGens[li] = gensW
                        say("   non-abelian level $li: |L| = $ord (per class |S_i|/|P_C|: ${sizes.joinToString(" ")})")
                        res.stopDetail = (if (res.stopDetail.isEmpty()) "" else "${res.stopDetail}; ") + "non-abelian stage: |L|=$ord (${sizes.joinToString(" ")})"
                        continue
                    }
                    val q = primes[li]; val m = maxOf(nv[li], 1)
                    val sys0 = systemAt(li, zeroPrefix(li), constraints) ?: throw StopReason("STOP_INTERNAL", "identity prefix infeasible at level $li")
                    val (_, ok0, _) = sys0.solve(); if (!ok0) throw StopReason("STOP_INTERNAL", "identity inconsistent at level $li")
                    val b0 = sys0.nullBasis()
                    if (li == last) { lb[li] = b0; continue }
                    val lbasis = mutableListOf<IntArray>(); val nonLift = mutableListOf<IntArray>()
                    for (bv in b0) {
                        var found = false
                        for (c in combos(q, nonLift.size)) {
                            val v = IntArray(m) { i -> var x = bv[i]; for (j in nonLift.indices) x += c[j] * nonLift[j][i]; ((x % q) + q) % q }
                            if (existsFrom(li + 1, zeroPrefix(li) + listOf(v), constraints) != null) { lbasis.add(v); found = true; break }
                        }
                        if (!found) nonLift.add(bv)
                    }
                    lb[li] = lbasis
                }
                val aut0 = levels.indices.fold(1.0) { acc, li -> acc * (if (isNA[li]) naOrder[li] else Math.pow(primes[li].toDouble(), lb[li]!!.size.toDouble())) }
                res.autOrder = aut0; res.autStr = aut0.toString()
                if (constraintsTw != null) {
                    // two-sided: an isomorphism H -> H' exists iff the twisted system has a witness; then there are |Aut(H)| of them
                    val w = if (levels.isEmpty()) listOf<IntArray>() else existsFrom(0, emptyList(), constraintsTw)
                    if (w != null) {
                        // phi|_C = xi_C o t_C^-1, t from the witness digits; singletons phi = xi. Verified edge by edge before use.
                        val t = if (levels.isEmpty()) IntArray(g.n) { it } else sigmaOf(w)
                        val tInv = IntArray(g.n); for (v in 0 until g.n) tInv[t[v]] = v
                        val phi = IntArray(g.n) { v -> xi[tInv[v]] }
                        val bij = phi.toSet().size == g.n
                        val edgesOk = bij && (0 until g.n).all { u -> g.adj[u].all { x -> g.adj[phi[u]].contains(phi[x]) } }
                        val colOk = bij && (0 until g.n).all { v -> twistImage!![phi[v]] == baseline[v] }
                        if (!edgesOk || !colOk) { res.stopDetail = "witness map failed verification (edges ${edgesOk}, colours ${colOk})"; return stop("STOP_WITNESS_INVALID") }
                        res.witnessMap = phi
                    }
                    res.autOrder = if (w != null) aut0 else 0.0; res.autStr = res.autOrder.toString()
                    res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0
                    return res
                }
                say("[${el()}] COSET MODE |Aut(G)| = ${res.autStr} (L dims ${levels.indices.map { if (isNA[it]) "NA:${naOrder[it]}" else "${primes[it]}^${lb[it]!!.size}" }}, existence checks $calls)")
                // generators: one witness per basis vector of every L_l
                val gens = mutableListOf<IntArray>()
                val witnesses = levels.indices.flatMap { li ->
                    if (isNA[li]) naGens[li]!!.map { w -> zeroPrefix(li) + w }
                    else lb[li]!!.map { v -> zeroPrefix(li) + listOf(v) + (if (li == last) emptyList() else existsFrom(li + 1, zeroPrefix(li) + listOf(v), constraints) ?: throw StopReason("STOP_INTERNAL", "basis vector lost its witness")) }
                }
                for (full in witnesses) {
                    val sigma = sigmaOf(full)
                    // 2026-11-03 (paper 3 audit): a generator that is not an automorphism is a named stop, never a silent drop of
                    // all generators under an EXACT status
                    if (!(0 until g.n).all { u -> g.adj[u].all { x -> g.adj[sigma[u]].contains(sigma[x]) } }) throw StopReason("STOP_GENERATOR_NOT_AUT", "a generator fails the edge check on G")
                    if (!(0 until g.n).all { u -> baseline[sigma[u]] == baseline[u] }) throw StopReason("STOP_BASE_NOT_INVARIANT", "a generator does not preserve the base colouring")
                    gens.add(sigma)
                }
                res.generators = gens.toList()
                for (sigma in gens) for (v in 0 until g.n) { val a0 = find(v); val b0 = find(sigma[v]); if (a0 != b0) uf[a0] = b0 }
                res.orbits = (0 until g.n).map { find(it) }.toSet().size; res.orbitOf = IntArray(g.n) { find(it) }
                val n0 = if (path.isEmpty()) g.n else GraphIO.loadDimacs(File(path).toPath()).n
                res.orbitsOriginal = (0 until n0).map { find(it) }.toSet().size
                res.enumeratedAuts = gens.size; res.enumeratedAllVerified = true   // a generator failing the edge check throws above
                say("[${el()}] ${gens.size} generators (each checked on G) -> ${res.orbits} orbits")
                twistSupplier?.let { sup ->
                    // H is solved (order, generators, orbits): report it, then give the query phase its own time budget
                    twistOnGroup?.invoke(res)
                    deadline = System.currentTimeMillis() + twistQueryBudgetMs; workBudget = Long.MAX_VALUE; groupWork = work
                    val allE = HashSet<Pair<Int, Int>>().also { h -> for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) h.add(u to w) }
                    val inv = HashMap<List<Int>, List<Int>>()
                    fun invOf(p0: List<Int>) = inv.getOrPut(p0) { val r = IntArray(p0.size); p0.forEachIndexed { i2, j2 -> r[j2] = i2 }; r.toList() }
                    /** xi for image [imgCol], or null if no isomorphism is possible (cross set empty / not a coset / fixed edge). */
                    fun xiFor(imgCol: Array<Content>): IntArray? {
                        val xiQ = IntArray(g.n) { it }
                        val imgKey = Array(g.n) { imgCol[it].serialize() }; val domKey = Array(g.n) { baseline[it].serialize() }
                        if (imgKey.sorted() != domKey.sorted()) return null
                        val imgByKey = (0 until g.n).groupBy { imgKey[it] }
                        val seedImgBase = LongArray(g.n) { sha64(imgKey[it]) }
                        val seedImg = { tuple: List<Int> -> seedImgBase.copyOf().also { s0 -> tuple.forEachIndexed { i, v -> s0[v] = mix64(s0[v] xor (0x5EED0000L + i)) } } }
                        for (v in 0 until g.n) if (classOf[v] < 0) xiQ[v] = imgByKey.getValue(domKey[v]).single()
                        for ((ci, c) in classes.withIndex()) {
                            val cImg = imgByKey.getValue(domKey[c[0]]).sorted().toIntArray()
                            val xs = crossCandidates(g, c, cImg, seedFor, seedImg, posIn, g.n + 2, classBases[ci], maxCandidates)
                            if (xs.isEmpty()) return null
                            val x0 = xs[0]; val iv = IntArray(c.size); x0.forEachIndexed { i, j -> iv[j] = i }
                            if (xs.map { x -> List(c.size) { i -> iv[x[i]] } }.toSet() != candidateSets[ci]) return null
                            for ((i, v) in c.withIndex()) xiQ[v] = cImg[x0[i]]
                        }
                        for (u in 0 until g.n) for (w in g.adj[u]) if (u < w && classOf[u] < 0 && classOf[w] < 0 && (minOf(xiQ[u], xiQ[w]) to maxOf(xiQ[u], xiQ[w])) !in allE) return null
                        return xiQ
                    }
                    /** Twisted constraints for phi|_C = xi_C o t_C^-1 (see the lattice-6 note), or null if some pair has no allowed pair. */
                    fun twisted(xiQ: IntArray): List<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>? {
                        val out = mutableListOf<Triple<Int, Int, List<Pair<List<Int>, List<Int>>>>>()
                        for ((key, es) in pairEdges) {
                            val (c1, c2) = key
                            val l1 = if (c1 >= 0) ser[c1].elems else listOf(emptyList()); val l2 = if (c2 >= 0 && c2 != c1) ser[c2].elems else listOf(emptyList())
                            fun ok(p1: List<Int>, p2: List<Int>): Boolean {
                                val q1 = if (c1 >= 0) invOf(p1) else p1; val q2 = if (c2 >= 0 && c2 != c1) invOf(p2) else p2
                                val img = { x: Int -> val cx = classOf[x]; when { cx < 0 -> x; cx == c1 -> classes[c1][q1[posIn[x]]]; else -> classes[c2][q2[posIn[x]]] } }
                                return es.all { (x, y) -> val u2 = xiQ[img(x)]; val w2 = xiQ[img(y)]; (minOf(u2, w2) to maxOf(u2, w2)) in allE }
                            }
                            val allowed = mutableListOf<Pair<List<Int>, List<Int>>>()
                            if (l1.size.toLong() * l2.size > maxPairTable && c1 >= 0 && c2 >= 0 && c2 != c1) {
                                val n2 = classes[c2].size
                                val nb = Array(n2) { mutableListOf<Int>() }
                                for ((x, y) in es) { val (u1, w2) = if (classOf[x] == c1) x to y else y to x; nb[posIn[w2]].add(posIn[u1]) }
                                val xiInv = IntArray(g.n); for (v in 0 until g.n) xiInv[xiQ[v]] = v
                                val c1Img = classes[c1].map { xiQ[it] }.toHashSet()
                                val sig = HashMap<List<Int>, MutableList<Int>>()
                                for (k in 0 until n2) { val z = xiQ[classes[c2][k]]; sig.getOrPut(g.adj[z].filter { it in c1Img }.map { posIn[xiInv[it]] }.sorted()) { mutableListOf() }.add(k) }
                                val t2 = HashMap<List<Int>, List<Int>>(l2.size * 2).also { m -> for (x in l2) m[x] = x }   // canonical objects (see above)
                                for (p1 in l1) {
                                    if (overBudget(deadline)) throw StopReason("STOP_TIME", "time budget exceeded building twisted constraints")
                                    val q1 = invOf(p1)
                                    val cand = Array(n2) { j -> sig[nb[j].map { q1[it] }.sorted()] ?: emptyList<Int>() }
                                    if (cand.any { it.isEmpty() }) continue
                                    val p2s = if (cand.all { it.size == 1 }) listOfNotNull(t2[invOf(List(n2) { cand[it][0] })])
                                              else l2.filter { p2 -> val q2 = invOf(p2); (0 until n2).all { q2[it] in cand[it] } }
                                    for (p2 in p2s) if (ok(p1, p2)) allowed.add(p1 to p2)
                                }
                            } else {
                                if (l1.size.toLong() * l2.size > maxPairTable) throw StopReason("STOP_PAIR_TABLE_TOO_LARGE", "twisted pair table ${l1.size} x ${l2.size}")
                                for (p1 in l1) for (p2 in l2) if (ok(p1, p2)) allowed.add(p1 to p2)
                            }
                            if (allowed.isEmpty()) return null
                            out.add(Triple(c1, if (c2 == c1) -1 else c2, allowed))
                        }
                        return out
                    }
                    var prevAns: Boolean? = null; var prevW: IntArray? = null
                    val sayQ = System.getenv("SERIES_SAY") == "1"; var nQ = 0; var queryStopped = false
                    while (true) {
                        if (System.currentTimeMillis() > deadline) { queryStopped = true; break }   // reported, never EXACT
                        val img = sup(prevAns, prevW) ?: break
                        prevW = null
                        val tq = System.currentTimeMillis()
                        val wq = work
                        if (queryWorkCap > 0) workBudget = work + queryWorkCap   // (B2): this query's work budget
                        prevAns = try {
                            twistImage = img
                            val xiQ = xiFor(img)
                            val cons = xiQ?.let { twisted(it) }
                            if (xiQ == null || cons == null) false else {
                                calls = 0
                                val w = if (levels.isEmpty()) listOf<IntArray>() else existsFrom(0, emptyList(), cons)
                                if (w == null) false else {
                                    val t = if (levels.isEmpty()) IntArray(g.n) { it } else sigmaOf(w)
                                    val tInv = IntArray(g.n); for (v in 0 until g.n) tInv[t[v]] = v
                                    val phi = IntArray(g.n) { v -> xiQ[tInv[v]] }
                                    val good = phi.toSet().size == g.n && (0 until g.n).all { u -> g.adj[u].all { x -> g.adj[phi[u]].contains(phi[x]) } } &&
                                        (0 until g.n).all { v -> img[phi[v]] == baseline[v] }
                                    if (!good) null else { prevW = phi; true }
                                }
                            }
                        } catch (e: StopReason) { null } finally { twistImage = null }
                        nQ++
                        if (sayQ) { System.out.println("   query $nQ: ${prevAns} in ${System.currentTimeMillis() - tq} ms, work ${work - wq}"); System.out.flush() }
                    }
                    res.status = if (queryStopped) "STOP_QUERY_TIME" else "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0
                    return res
                }
                val qa = a; val qb = b
                if (qa != null && qb != null) {
                    val a: Int = qa; val b: Int = qb
                    res.query = "$a->$b"
                    // BFS over generators from a; compose along the path to get an explicit automorphism a -> b
                    val parent = IntArray(g.n) { -2 }; val via = IntArray(g.n) { -1 }; parent[a] = -1
                    val qd = ArrayDeque<Int>(); qd.add(a)
                    while (qd.isNotEmpty()) { val x = qd.removeFirst(); for ((gi, sg) in gens.withIndex()) { val y = sg[x]; if (parent[y] == -2) { parent[y] = x; via[y] = gi; qd.add(y) } } }
                    if (parent[b] == -2) res.queryVerdict = "NOT_ORBIT_MATES" else {
                        res.queryVerdict = "ORBIT_MATES"
                        var sigma = IntArray(g.n) { it }; var y = b
                        val path0 = mutableListOf<Int>(); while (y != a) { path0.add(via[y]); y = parent[y] }
                        for (gi in path0.reversed()) { val sg = gens[gi]; sigma = IntArray(g.n) { sg[sigma[it]] } }
                        res.explicitAutOk = sigma[a] == b && (0 until g.n).all { u -> g.adj[u].all { x -> g.adj[sigma[u]].contains(sigma[x]) } }
                    }
                    say("orbit query ${res.query}: ${res.queryVerdict}${res.explicitAutOk?.let { " (explicit automorphism verified: $it)" } ?: ""}")
                }
            } catch (e: StopReason) { res.stopDetail = e.detail; return stop(e.status) }
            res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0
            return res
        }
        val aut = if (levels.isEmpty()) 1.0 else dfs(0, mutableListOf(), constraints, false, arrayOfNulls(1))
        if (nonCoset > 0) { res.stopDetail = "a prefix-consistent allowed set is not a coset (layer structure not affine)"; return stop("STOP_NOT_COSET") }
        if (aborted) { res.stopDetail = "more than $maxNodes DFS nodes / layer solutions"; return stop("STOP_TOO_MANY_NODES(>$maxNodes)") }
        res.autOrder = aut; res.autStr = "%.6g".format(aut)
        say("[${el()}] |Aut(G)| = ${res.autStr} (DFS nodes $nodes)")
        if (computeOrbits && aut <= enumLimit) {
            enumerate = true; nodes = 0
            if (levels.isEmpty()) enumCount = 1 else dfs(0, mutableListOf(), constraints, false, arrayOfNulls(1))
            enumerate = false
            if (!aborted) {
                res.orbits = (0 until g.n).map { find(it) }.toSet().size; res.orbitOf = IntArray(g.n) { find(it) }
                val n0 = if (path.isEmpty()) g.n else GraphIO.loadDimacs(File(path).toPath()).n
                res.orbitsOriginal = (0 until n0).map { find(it) }.toSet().size
                res.enumeratedAuts = enumCount; res.enumeratedAllVerified = enumAllOk
                say("[${el()}] enumerated $enumCount automorphisms (all verified on G: $enumAllOk; equals |Aut|: ${enumCount.toDouble() == aut}) -> ${res.orbits} orbits")
            }
        }
        if (crossCheck && g.n <= 2500) say("   cross-check: Traces |Aut| = ${"%.6g".format(traces.certifyAll(g, listOf(IntArray(g.n) { it }), getcanon = false).stats.autOrder)}")
        if (a != null && b != null) {
            res.query = "$a->$b"
            val ca = classOf[a]
            if (ca < 0 || classOf[b] != ca) res.queryVerdict = "NOT_SAME_PI_CLASS" else {
                val toB = ser[ca].elems.filter { classes[ca][it[posIn[a]]] == b }
                if (toB.isEmpty()) res.queryVerdict = "NOT_ORBIT_MATES(excluded)" else {
                    val witness = arrayOfNulls<List<IntArray>>(1)
                    nodes = 0
                    val cnt = if (levels.isEmpty()) (if (toB.contains(Perm.id(classes[ca].size))) 1.0 else 0.0)
                              else dfs(0, mutableListOf(), constraints + Triple(ca, -1, toB.map { it to emptyList<Int>() }), true, witness)
                    if (aborted) return stop("STOP_TOO_MANY_NODES_QUERY")
                    res.queryVerdict = if (cnt > 0) "ORBIT_MATES" else "NOT_ORBIT_MATES"
                    val w = witness[0]
                    if (cnt > 0 && w != null) {
                        val sigma = IntArray(g.n) { it }
                        for ((ci, c) in classes.withIndex()) {
                            val d = primesAll.indices.map { l -> val li = levels.indexOf(l); if (li < 0) IntArray(0) else IntArray(ser[ci].k[l]) { w[li][off[li][ci] + it] } }
                            val perm = ser[ci].byDigits.getValue(Series.key(d))
                            for ((i, v) in c.withIndex()) sigma[v] = c[perm[i]]
                        }
                        res.explicitAutOk = sigma[a] == b && (0 until g.n).all { u -> g.adj[u].all { x -> g.adj[sigma[u]].contains(sigma[x]) } }
                    }
                }
            }
            say("orbit query ${res.query}: ${res.queryVerdict}${res.explicitAutOk?.let { " (explicit automorphism verified: $it)" } ?: ""}")
        }
        res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0
        say("[${el()}] ========================================================")
        return res
    }

    /**
     * Generator-based fallback (2026-09-27) for graphs whose local candidate groups are too large to list
     * (cmz: T_C = Aut, |T_C| ~ 2^(2k) k). Classic individualisation-refinement + stabiliser chain
     * (nauty-style; NOT the parity-equation idea): individualise a global base b_1..b_L until refinement is
     * discrete; bottom-up over d, the admissible images O_d of b_d are its colour class after individualising
     * b_1..b_(d-1); every w in O_d not yet in the orbit of the known generators is either realised by an
     * explicit, verified automorphism fixing b_1..b_(d-1) (then added as a generator) or ruled out by an
     * exhaustive search. Orbit-stabiliser: |Aut| = prod_d |orbit_d|, exact. Refinement colours are the
     * canonical hash-1-WL seeded by [baseline], so every automorphism preserves them.
     */
    internal fun irAutomorphisms(g: Graph, baseline: Array<Content>, res: ParityResult, a: Int?, b: Int?, deadline: Long,
                                maxBaseLen: Int = 600, searchBudget: Int = 200_000, say: (String) -> Unit): ParityResult {
        val t0 = System.currentTimeMillis()
        val seedBase = LongArray(g.n) { sha64(baseline[it].serialize()) }
        fun seedFor(tuple: List<Int>) = seedBase.copyOf().also { s0 -> tuple.forEachIndexed { i, v -> s0[v] = mix64(s0[v] xor (0x5EED0000L + i)) } }
        // global base
        val base = mutableListOf<Int>(); val prefT = mutableListOf<Int>(); val prefCol = mutableListOf<LongArray>()
        while (true) {
            if (System.currentTimeMillis() > deadline) throw StopReason("STOP_TIME", "time budget exceeded while building the global base (length ${base.size})")
            val sd = seedFor(base); val t = hashWlStableRound(g, sd, g.n + 2); val col = hashWlRounds(g, sd, t)
            prefT.add(t); prefCol.add(col)
            val cells = (0 until g.n).groupBy { col[it] }.values.filter { it.size > 1 }
            if (cells.isEmpty()) break
            if (base.size >= maxBaseLen) throw StopReason("STOP_BASE_TOO_LONG", "global base longer than $maxBaseLen")
            base.add(cells.minWith(compareBy({ it.size }, { it.min() })).min())
        }
        val lenB = base.size
        val sortedPref = prefCol.map { it.copyOf().also { a -> a.sort() } }
        fun isAut(sg: IntArray) = (0 until g.n).all { u -> g.adj[u].all { x -> g.adj[sg[u]].contains(sg[x]) } }
        var nodes = 0
        /** Explicit automorphism with image tuple extending [tuple] (length = current depth), or null (exhaustive). */
        fun search(tuple: MutableList<Int>): IntArray? {
            if (++nodes > searchBudget) throw StopReason("STOP_SEARCH_BUDGET", "more than $searchBudget refinement nodes in the automorphism search")
            if (System.currentTimeMillis() > deadline) throw StopReason("STOP_TIME", "time budget exceeded in the automorphism search")
            val j = tuple.size
            val col = hashWlRounds(g, seedFor(tuple), prefT[j])
            if (!col.copyOf().also { it.sort() }.contentEquals(sortedPref[j])) return null
            if (j == lenB) {
                val where = HashMap<Long, Int>(g.n * 2).apply { col.forEachIndexed { v, x -> put(x, v) } }
                val sg = IntArray(g.n) { v -> where.getValue(prefCol[lenB][v]) }
                if (!isAut(sg)) return null
                if (!(0 until g.n).all { u -> baseline[sg[u]] == baseline[u] }) throw StopReason("STOP_BASE_NOT_INVARIANT", "an automorphism does not preserve the base colouring")
                return sg
            }
            val want = prefCol[j][base[j]]
            for (u in 0 until g.n) if (col[u] == want && u !in tuple) { tuple.add(u); val r = search(tuple); tuple.removeAt(tuple.size - 1); if (r != null) return r }
            return null
        }
        val gens = mutableListOf<IntArray>()
        var autOrder = 1.0
        val orbitSizes = IntArray(lenB)
        for (d in lenB - 1 downTo 0) {
            val bd = base[d]
            val admissible = (0 until g.n).filter { prefCol[d][it] == prefCol[d][bd] }
            val inOrbit = BooleanArray(g.n)
            fun closeOrbit() {
                val qd = ArrayDeque<Int>(); for (v in 0 until g.n) if (inOrbit[v]) qd.add(v)
                while (qd.isNotEmpty()) { val x = qd.removeFirst(); for (sg in gens) { val y = sg[x]; if (!inOrbit[y]) { inOrbit[y] = true; qd.add(y) } } }
            }
            inOrbit[bd] = true; closeOrbit()
            for (w in admissible) {
                if (inOrbit[w]) continue
                val sg = search((base.subList(0, d) + listOf(w)).toMutableList())
                if (sg != null) { gens.add(sg); inOrbit[w] = true; closeOrbit() }
            }
            orbitSizes[d] = inOrbit.count { it }
            autOrder *= orbitSizes[d]
        }
        res.autOrder = autOrder; res.autStr = autOrder.toString()
        val uf = IntArray(g.n) { it }
        fun find(x: Int): Int { var r = x; while (uf[r] != r) r = uf[r]; return r }
        for (sg in gens) for (v in 0 until g.n) { val a0 = find(v); val b0 = find(sg[v]); if (a0 != b0) uf[a0] = b0 }
        res.orbits = (0 until g.n).map { find(it) }.toSet().size; res.orbitOf = IntArray(g.n) { find(it) }
        res.enumeratedAuts = gens.size; res.enumeratedAllVerified = true   // every generator passed isAut() before being added
        say("   IR fallback: base length $lenB, orbit sizes ${orbitSizes.filter { it > 1 }.size} non-trivial, |Aut| = $autOrder, ${gens.size} generators, ${res.orbits} orbits, $nodes search nodes (${(System.currentTimeMillis() - t0) / 1000.0}s)")
        if (a != null && b != null) {
            res.query = "$a->$b"
            val parent = IntArray(g.n) { -2 }; val via = IntArray(g.n) { -1 }; parent[a] = -1
            val qd = ArrayDeque<Int>(); qd.add(a)
            while (qd.isNotEmpty()) { val x = qd.removeFirst(); for ((gi, sg) in gens.withIndex()) { val y = sg[x]; if (parent[y] == -2) { parent[y] = x; via[y] = gi; qd.add(y) } } }
            if (parent[b] == -2) res.queryVerdict = "NOT_ORBIT_MATES" else {
                res.queryVerdict = "ORBIT_MATES"
                var sigma = IntArray(g.n) { it }; var y: Int = b
                val path0 = mutableListOf<Int>(); while (y != a) { path0.add(via[y]); y = parent[y] }
                for (gi in path0.reversed()) { val sg = gens[gi]; sigma = IntArray(g.n) { sg[sigma[it]] } }
                res.explicitAutOk = sigma[a] == b && isAut(sigma)
            }
        }
        res.generators = gens.toList()
        res.status = "EXACT_IR"
        return res
    }

    // ─────────── PI history-dependence hunt (Christos's colleague, 2026-09-26) ───────────

    /**
     * Test-local copy of [dialysis.refinement.initialPhase] (default parameters, bipartite dispatch
     * path) that differs from the original in ONE place only: Phase 1's anchoring key. [canonicalKey]
     * = false reproduces InitialPhase.kt:139 exactly (AHU raw `rootId`, an intern-pool id whose
     * magnitude depends on pool history); true uses the AHU canonical form STRING instead. Everything
     * else -- Phase 0/1/2/3 structure, anchor() ordering, cost guard, stale-streak guard, Phase 2 cell
     * order -- is a line-by-line copy.
     */
    internal fun initialPhaseCopy(g: Graph, chi: Array<Content>, canonicalKey: Boolean): Array<Content> {
        fun anchorCopy(col: Array<Content>, cls: IntArray, key: (Int) -> String): Int {
            if (cls.size <= 1) return 0
            val groups = cls.groupBy(key).entries.sortedBy { it.key }
            if (groups.size <= 1) return 0
            val originalColor = col[cls[0]]
            groups.forEachIndexed { rank, (_, members) ->
                if (rank == 0) return@forEachIndexed
                val newColor = Content.Tup(listOf(originalColor, Content.Num(rank.toLong())))
                for (v in members) col[v] = newColor
            }
            return groups.size - 1
        }
        val phase2CostGuard = 1_000_000_000L
        val p0 = colorRefine1WL(g, chi)
        if (p0.isDiscrete()) return p0.color
        val needsWork = BooleanArray(g.n)
        for (cell in p0.cells) if (cell.size > 1) for (v in cell) needsWork[v] = true
        val store = dialysis.decomposition.DecompositionStore.build(g, needsWork)
        val treeOrphanKey = arrayOfNulls<Content>(g.n)
        for (v in 0 until g.n) {
            if (!needsWork[v]) continue
            val (treeVerts, orphanCount) = store.treeAndOrphanCount(v)
            val (treeGraph, treeOldToNew) = g.induced(treeVerts)
            val ahuColors = treeVerts.associate { origId -> treeOldToNew[origId] to chi[origId].serialize() }
            val ahuResult = dialysis.ahu.ColoredAHU.compute(treeGraph, ahuColors, root = treeOldToNew[v])
            treeOrphanKey[v] = if (canonicalKey) Content.Tup(listOf(Content.Str(ahuResult.treeCanonicalForm), Content.Num(orphanCount.toLong())))
                               else Content.Tup(listOf(Content.Num(ahuResult.rootId.toLong()), Content.Num(orphanCount.toLong())))
        }
        val chi1 = p0.color.copyOf()
        for (cell in p0.cells) anchorCopy(chi1, cell) { v -> treeOrphanKey[v]!!.serialize() }
        val p1 = colorRefine1WL(g, chi1)
        if (p1.isDiscrete()) return p1.color
        val chi2 = p1.color.copyOf()
        var refined = false
        var phase2CostSoFar = 0L
        for (cell in p1.cells) {
            if (cell.size <= 1) continue
            val representativeRemainderSize = store.remainderComponents(cell[0]).sumOf { it.size }.toLong()
            val estimatedCellCost = cell.size.toLong() * representativeRemainderSize
            if (phase2CostSoFar + estimatedCellCost > phase2CostGuard) break
            phase2CostSoFar += estimatedCellCost
            fun remainderKeyOf(v: Int): String {
                val components = store.remainderComponents(v).map { comp ->
                    val compGraph = g.inducedGraphOnly(comp)
                    val compChi = Array(compGraph.n) { localId -> chi2[comp[localId]] }
                    Content.MSet(dialysis.refinement.colorRefine1WLColors(compGraph, compChi).toList())
                }
                return Content.MSet(components).serialize()
            }
            val keys = cell.associateWith { remainderKeyOf(it) }
            if (anchorCopy(chi2, cell) { v -> keys.getValue(v) } > 0) refined = true
        }
        if (!refined) return p1.color
        return colorRefine1WL(g, chi2).color
    }
}
