package dialysis.luks

import dialysis.content.Content
import dialysis.graph.Graph
import dialysis.group.PermGroup
import dialysis.group.Perms
import dialysis.refinement.colorRefine1WL
import dialysis.solver.SeriesSolver
import java.math.BigInteger

/**
 * Symbolic giant (playbook, 2026-11-23, Christos: "go ahead with the symbolic giant"). The series solver enumerates T_C
 * per class and stops (STOP_BASE_TOO_LONG) on a class C on which Aut(X, col) induces Alt(C) or Sym(C) of degree > 12.
 * Here C is kept symbolic:
 *  1. individualise every point of C (colour = its index): the series solver computes the kernel K = Aut(X, col)_(C)
 *     exactly (group phase of parityIsoBatch);
 *  2. in the same batch, one isomorphism query per permutation pi of C: "does pi extend to an automorphism of (X, col)?"
 *     (image colouring = the indexed colouring moved by pi; a "yes" comes with a witness map, verified on edges and colours):
 *     first the transposition (c0 c1); if it extends, the transpositions (c0 ci), i >= 2 (they generate Sym(C)); if not,
 *     the 3-cycles (c0 c1 ci), i >= 2 (they generate Alt(C));
 *  3. if every query says yes: Aut^C = Sym(C) (all transpositions extend) or Aut^C = Alt(C) (all 3-cycles extend and
 *     (c0 c1) does not; the only proper overgroup of Alt(C) in Sym(C) is Sym(C), which contains (c0 c1)). Then
 *     |Aut(X, col)| = |Aut^C| * |K| exactly, and the group is built by randomised Schreier-Sims to that known order
 *     (PermGroup.ofOrder, exact on return) from the kernel generators and the witnesses.
 *  Any "no" (other than (c0 c1)) or undecided query: C is not a giant class -> null with the reason (never a wrong group).
 * Cost: one kernel solve and |C| queries, each a series solve with C individualised. If the kernel solve itself stops on
 * another giant class, the class is added to the individualised set only through the recursion of the caller (not here):
 * first version returns null then.
 */
internal fun SeriesSolver.giantAwareAut(g: Graph, col: LongArray, deadline: Long, detail: String,
                                        log: (String) -> Unit = {}): Pair<PermGroup?, String> {
    val t0 = System.currentTimeMillis()
    val s = Regex("class of size (\\d+)").find(detail)?.groupValues?.get(1)?.toInt() ?: return null to "giant: no class size in '$detail'"
    val cells = colorRefine1WL(g, Array(g.n) { Content.Num(col[it]) as Content }).cells
    // 2026-11-24 (pcon: Sym(u) on the 2-sets of a u-class): the test below is exact for ANY class D (if every transposition
    // of D extends, Aut^D = Sym(D) and |Aut| = |Sym(D)| |Aut_(D)|). Classes D with C(|D|, k) = s, k = 2, 3, 4 (a Johnson
    // or Cameron action on k-sets of D would make the stop class giant-free but D a natural giant) are tried first, then
    // the classes of size s. Order only changes the cost, never the group.
    fun binom(u: Int, k: Int): Long { var r = 1L; for (i in 0 until k) { r = r * (u - i) / (i + 1); if (r > Int.MAX_VALUE) return -1 }; return r }
    val johnson = cells.filter { c -> c.size in 3 until s && (2..4).any { k -> binom(c.size, k) == s.toLong() } }.sortedWith(compareBy({ it.size }, { it.min() }))
    val cands = johnson + cells.filter { it.size == s }.sortedBy { it.min() }
    if (cands.isEmpty()) return null to "giant: no 1-WL class of size $s"
    if (johnson.isNotEmpty()) log("giant: class of size $s: ${johnson.size} Johnson/Cameron candidate class(es) of size ${johnson.map { it.size }.distinct()}")
    val refined = colorRefine1WL(g, Array(g.n) { Content.Num(col[it]) as Content }).color
    val reasons = ArrayList<String>()
    for (C0 in cands) {
        val Cpts = C0.sorted().toIntArray()
        // Aut-invariant block system on C (2026-11-23, par: Sym(57) on 57 pairs): c ~ d if d is a singleton cell of the
        // refinement with c individualised; blocks = classes of the equivalence generated. Accepted if all blocks have the
        // same size b and there are >= 2 of them; else points (b = 1). Every step is canonical, so the blocks are invariant.
        // 2026-11-24 (parz: Z4 local groups): candidate block systems in order -- the singleton rule above, then
        // c ~ d if d's cell (with c individualised) has at most t points of C, for the distinct cell sizes t (coarser
        // systems: blocks of a wreath-type giant whose local group does not split a block into singletons). Each
        // candidate is canonical (Aut-invariant); a wrong candidate only makes the queries fail, never a wrong group.
        val colC = Array(g.n) { Content.Num(col[it]) as Content }
        val cellSize = HashMap<Int, IntArray>()       // c -> per position in Cpts: size of d's cell within C
        val posC = HashMap<Int, Int>(); Cpts.forEachIndexed { i, v -> posC[v] = i }
        for (c in Cpts) {
            val r = dialysis.chain.refined(g, colC, listOf(c)); val cnt = HashMap<Long, Int>(); for (v in Cpts) cnt[r[v]] = (cnt[r[v]] ?: 0) + 1
            cellSize[c] = IntArray(Cpts.size) { cnt[r[Cpts[it]]]!! }
        }
        fun partition(t: Int): List<List<Int>>? {
            val par = HashMap<Int, Int>(); Cpts.forEach { par[it] = it }
            fun find(x: Int): Int { var y = x; while (par[y] != y) y = par[y]!!; return y }
            for (c in Cpts) { val cs = cellSize[c]!!; for ((j, d) in Cpts.withIndex()) if (d != c && cs[j] <= t) { val a = find(c); val b = find(d); if (a != b) par[maxOf(a, b)] = minOf(a, b) } }
            val bl = Cpts.groupBy { find(it) }.values.map { it.sorted() }.sortedBy { it[0] }
            return if (bl.size >= 2 && bl[0].size >= 2 && bl.all { it.size == bl[0].size }) bl else null
        }
        val sizes = cellSize.values.flatMap { it.toList() }.toSortedSet()
        val candidates = ArrayList<List<List<Int>>>()
        for (t in sizes) { if (t >= Cpts.size / 2) break; val p = partition(t) ?: continue; if (candidates.none { it == p }) candidates.add(p); if (candidates.size >= 4) break }
        candidates.add(Cpts.map { listOf(it) })
        for (blocks in candidates) {
        val bsz = blocks[0].size
        if (bsz > 1) log("giant: class of size $s: invariant blocks ${blocks.size} x $bsz")
        val C = IntArray(blocks.size) { blocks[it][0] }      // block representatives (only used for logging and checks)
        val pos = HashMap<Int, Int>(); blocks.forEachIndexed { i, b -> for (v in b) pos[v] = i }
        val dom = Array<Content>(g.n) { v -> pos[v]?.let { Content.Num(0x6100000L + it) } ?: refined[v] }
        val s = blocks.size
        // queries in order; the supplier walks a list that grows with the answers (transpositions or 3-cycles)
        val plan = ArrayList<IntArray>()      // permutations of C (local indices), pi[i] = image of i
        fun transp(a: Int, b: Int) = IntArray(s) { it }.also { it[a] = b; it[b] = a }
        fun cyc3(a: Int, b: Int, c: Int) = IntArray(s) { it }.also { it[a] = b; it[b] = c; it[c] = a }
        plan.add(if (System.getenv("GIANT_SELFTEST") == "1") IntArray(s) { it } else transp(0, 1))
        var mode = 0                          // 0 = first query pending; 1 = Sym plan; 2 = Alt plan
        val witnesses = ArrayList<IntArray>(); var qi = -1; var failed: String? = null
        var kernel: dialysis.solver.ParityResult? = null
        // both sides refined by the chain's canonical refinement (the series solver compares the image with its baseline
        // key by key, so the image must be refined exactly as the base colouring is)
        fun ref(a: Array<Content>): Array<Content> = dialysis.chain.refined(g, a, emptyList()).let { r -> Array(g.n) { Content.Num(r[it]) as Content } }
        fun image(pi: IntArray): Array<Content> {
            // phi with phi|C = pi: img[phi(v)] = dom[v] -> img[C[pi[i]]] = dom[C[i]]
            val img = dom.copyOf(); for (i in 0 until s) for (v in blocks[pi[i]]) img[v] = dom[C[i]]; return ref(img)
        }
        val next: (Boolean?, IntArray?) -> Array<Content>? = { ans, phi ->
            if (qi >= 0) {
                val pi = plan[qi]
                when {
                    ans == true && phi != null && (0 until s).all { pos[phi[C[it]]] == pi[it] } -> witnesses.add(phi)
                    qi == 0 && ans == false -> { }                                      // (c0 c1) does not extend: Alt plan
                    else -> failed = "query ${qi} (${if (mode == 2) "3-cycle" else "transposition"}) answered $ans"
                }
                if (qi == 0) {
                    mode = if (ans == true) 1 else 2
                    for (i in 2 until s) plan.add(if (mode == 1) transp(0, i) else cyc3(0, 1, i))
                }
            }
            if (failed != null || System.currentTimeMillis() > deadline + t0) null
            else { qi++; if (qi < plan.size) image(plan[qi]) else null }
        }
        // 2026-11-25 (ATTACK_R, S3 blocks): the series queries get GIANT_QUERY_MS (default 300 s) in total; if they or the
        // kernel do not finish, the same plan is answered by [irRoute] (exhaustive IR search; GIANT_IR=0 disables).
        val qms = System.getenv("GIANT_QUERY_MS")?.toLongOrNull() ?: 300_000L
        val res = try { parityIsoBatch(g, ref(dom), next, deadlineMs = deadline, queryBudgetMs = qms, onGroup = { kernel = it }) }
                  catch (e: Throwable) { reasons.add("class@${C[0]}: ${e.javaClass.simpleName} ${e.message ?: ""}"); null }
        val k = kernel
        val seriesDone = res != null && k != null && k.autOrder != null && failed == null && qi >= plan.size && plan.size >= s - 1
        if (!seriesDone && dialysis.util.Flags.on("GIANT_IR") && !(failed?.endsWith("answered false") == true && k != null && k.autOrder != null)) {
            val ir = irRoute(g, col, ref(dom), blocks, k, deadline, ::ref) { pi -> image(pi) }
            if (ir.first != null) {
                log("giant: class@${Cpts[0]} (${blocks.size} blocks of $bsz) by IR: ${ir.second}")
                if (System.getenv("LUKS_GIANT_LOG") == "1") System.err.println("GIANTLOG symbolic-ir ${ir.second} blocks=${blocks.size}x$bsz classSize=${C0.size} n=${g.n}")
                return ir.first to "symbolic (IR) ${ir.second} on ${blocks.size} blocks of $bsz x kernel"
            }
            reasons.add("class@${C[0]}: IR route: ${ir.second}"); continue
        }
        if (res == null) continue
        if (k == null || k.autOrder == null) { reasons.add("class@${C[0]}: kernel not solved (${res.status} ${res.stopDetail.take(120)})"); continue }
        if (failed != null) {
            // GIANT_DIAG=1 (oracle diagnostic only): what Traces says Aut(X, col) induces on C
            if (System.getenv("GIANT_DIAG") == "1") {
                val tg = traces.generators(g, (0 until g.n).groupBy { col[it] }.toSortedMap().values.map { it.toIntArray() }).filter { !Perms.isId(it) }
                val onC = tg.map { h -> IntArray(s) { i -> pos[h[C[i]]] ?: -1 } }.filter { q -> q.all { it >= 0 } && !Perms.isId(q) }
                val leaves = tg.count { h -> C.any { pos[h[it]] == null } }
                val o = if (onC.isEmpty()) BigInteger.ONE else PermGroup.of(s, onC).order
                val orbits = Perms.orbits(s, onC).toSet().size
                log("GIANT_DIAG class@${C[0]}: Traces |Aut^C| = $o, ${orbits} orbits on C, ${leaves} generators move C off itself; ${tg.size} generators; kernel |K| = ${k.autOrder}")
                System.err.println("GIANT_DIAG class@${C[0]} s=$s traces |Aut^C|=$o orbits=$orbits; failed: $failed")
            }
            reasons.add("class@${C[0]}: not a giant: $failed"); continue }
        if (qi < plan.size || plan.size < s - 1) { reasons.add("class@${C[0]}: queries incomplete (${qi}/${plan.size}, ${res.status})"); continue }
        val kGens = (k.generators ?: emptyList()).filter { !Perms.isId(it) }
        val kOrder = if (kGens.isEmpty()) BigInteger.ONE else PermGroup.reduceFast(g.n, kGens).second.order
        var symOrder = BigInteger.ONE; for (i in 2..s) symOrder = symOrder.multiply(BigInteger.valueOf(i.toLong()))
        val cOrder = if (mode == 1) symOrder else symOrder.shiftRight(1)
        val total = kOrder.multiply(cOrder)
        val grp = PermGroup.ofOrder(g.n, kGens + witnesses, total)
        for (h in grp.generators) check((0 until g.n).all { u -> col[h[u]] == col[u] && g.adj[u].all { w -> java.util.Arrays.binarySearch(g.adj[h[u]], h[w]) >= 0 } }) { "giant: a generator is not a coloured automorphism" }
        log("giant: class@${Cpts[0]} (${blocks.size} blocks of $bsz) Aut on blocks = ${if (mode == 1) "Sym" else "Alt"}($s), |kernel| = $kOrder, ${witnesses.size} witnesses, ${(System.currentTimeMillis() - t0) / 1000.0}s")
        if (System.getenv("LUKS_GIANT_LOG") == "1") System.err.println("GIANTLOG symbolic ${if (mode == 1) "Sym" else "Alt"}($s) blocks=${blocks.size}x$bsz classSize=${C0.size} n=${g.n} queries=${witnesses.size + 1}")
        return grp to "symbolic ${if (mode == 1) "Sym" else "Alt"}($s) on ${blocks.size} blocks of $bsz x kernel"
        }
    }
    return null to "giant: ${reasons.joinToString("; ").take(400)}"
}


/** The symbolic-giant plan answered by exhaustive IR searches ([SeriesSolver.irIso]): kernel K = Aut(g, d0) (blocks
 *  individualised; the series kernel if it was solved, else [SeriesSolver.pieceAut]); query (b0 b1) decides Sym vs the
 *  3-cycle (Alt) plan; every further query must succeed, else the class is not a giant (null). |Aut| = |K| |Sym or Alt(s)|,
 *  by the same argument as the series route: every block permutation in the plan extends, the witnesses generate the
 *  giant on the blocks modulo K. Every generator is checked as a coloured automorphism. */
internal fun SeriesSolver.irRoute(g: Graph, col: LongArray, d0: Array<Content>, blocks: List<List<Int>>, kSeries: dialysis.solver.ParityResult?,
                                  deadline: Long, ref: (Array<Content>) -> Array<Content>, image: (IntArray) -> Array<Content>): Pair<PermGroup?, String> {
    val t0 = System.currentTimeMillis(); val abs = t0 + deadline; val s = blocks.size
    val pos = HashMap<Int, Int>(); blocks.forEachIndexed { i, b -> for (v in b) pos[v] = i }
    val kRes = if (kSeries?.autOrder != null && kSeries.generators != null) kSeries else pieceAut(g, d0, deadline)
    if ((kRes.status != "EXACT" && kRes.status != "EXACT_IR" && kSeries !== kRes) || kRes.generators == null) return null to "kernel not solved (${kRes.status})"
    fun ask(pi: IntArray): IntArray? = irIso(g, d0, image(pi), abs)?.takeIf { phi -> (0 until s).all { pos[phi[blocks[it][0]]] == pi[it] } }
    fun transp(a: Int, b: Int) = IntArray(s) { it }.also { it[a] = b; it[b] = a }
    fun cyc3(a: Int, b: Int, c: Int) = IntArray(s) { it }.also { it[a] = b; it[b] = c; it[c] = a }
    val w = ArrayList<IntArray>()
    val mode = try {
        val first = ask(transp(0, 1)); if (first != null) w.add(first)
        val m = if (first != null) 1 else 2
        for (i in 2 until s) { val q = if (m == 1) transp(0, i) else cyc3(0, 1, i); val r = ask(q) ?: return null to "query (0 ${i}) ${if (m == 1) "transposition" else "3-cycle"} answered no"; w.add(r) }
        m
    } catch (e: dialysis.solver.StopReason) { return null to "undecided: ${e.detail}" }
    val kGens = kRes.generators!!.filter { !Perms.isId(it) }
    val kOrder = if (kGens.isEmpty()) BigInteger.ONE else PermGroup.reduceFast(g.n, kGens).second.order
    var symOrder = BigInteger.ONE; for (i in 2..s) symOrder = symOrder.multiply(BigInteger.valueOf(i.toLong()))
    val total = kOrder.multiply(if (mode == 1) symOrder else symOrder.shiftRight(1))
    val grp = PermGroup.ofOrder(g.n, kGens + w, total)
    for (h in grp.generators) check((0 until g.n).all { u -> col[h[u]] == col[u] && g.adj[u].all { x -> java.util.Arrays.binarySearch(g.adj[h[u]], h[x]) >= 0 } }) { "giant IR: a generator is not a coloured automorphism" }
    return grp to "${if (mode == 1) "Sym" else "Alt"}($s), |kernel| = $kOrder, ${w.size} witnesses, ${(System.currentTimeMillis() - t0) / 1000.0}s"
}
