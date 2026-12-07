package dialysis.campaign

import dialysis.chain.*
import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.defaultRootRule
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.refinement.colorRefine1WL
import dialysis.solver.*
import dialysis.util.GraphIO
import java.io.File

/** Entry points of the stabiliser chain (`java -jar dialysis-paper3.jar chain` / `run ChainCampaign <method>`). */
class ChainCampaign : ChainEngine() {
    /**
     * Env SC_FILES, SC_MAXDEPTH (default 6), SC_MINDEPTH (default 0), OUT. Per instance: base r0, r1, ... from the
     * decomposition. At depth k ONE batch solve of H = (G, r0..r_{k-1}): if its group phase is exact, the same solve answers
     * every orbit query of every level ([OrbitPhase]); otherwise go one root deeper. |Aut| = prod |orbit_j| * |Aut(H)|,
     * compared with Traces (oracle only).
     */
    fun stabiliserChain() {
        val files = System.getenv("SC_FILES")?.split(",")?.map { it.trim() }?.filter { it.isNotEmpty() } ?: return
        val maxDepth = (System.getenv("SC_MAXDEPTH") ?: "6").toInt()
        // SC_MINDEPTH >= 1 forces at least one individualised root even where the solver is exact at depth 0: a
        // negative control for the two-sided orbit test (CFI: PI cannot separate twisted pairs, |Aut| = 1).
        val minDepth = (System.getenv("SC_MINDEPTH") ?: "0").toInt()
        // SC_NAIVE=1: CONTROL -- ignore the decomposition entirely; every root = lowest vertex of the smallest non-singleton
        // refined class of the whole graph (plain individualisation base), everything else unchanged.
        val naive = System.getenv("SC_NAIVE") == "1"
        // SC_PLANE=remove (Christos, 2026-09-29): when a root's decomposition has no remainder (planes, affine planes), remove
        // the root from the part and decompose the REST: G - {roots} is no longer homogeneous, so the recursion finds pieces
        // and the next root is chosen decomposition-guided in them. Default: the general-position rule on the whole graph.
        val planeRemove = System.getenv("SC_PLANE") == "remove"
        val out = File(System.getenv("OUT") ?: File(System.getProperty("java.io.tmpdir"), "stab_chain.txt").path)
        // SC_TRACE=1: print each step immediately with heap in use and process RSS (the result block is only written at the
        // end, so a memory kill otherwise leaves no trace of the step it died in)
        val trace = System.getenv("SC_TRACE") == "1"
        // SC_COLOUR=wl1 (2026-09-30): start from plain 1-WL instead of PI. Sound for every graph (the chain needs only an
        // Aut-invariant colouring; PI only makes it faster), and it avoids PI's O(n_sd^2) decomposition store, which is
        // the only thing that runs out of memory on the large triang / lattice / tori / Johnson graphs. On vertex-transitive
        // graphs PI cannot be finer than 1-WL anyway (every invariant colouring is one class).
        val wl1Colour = System.getenv("SC_COLOUR") == "wl1"
        val noTraces = System.getenv("SC_NO_TRACES") == "1"
        val tStart = System.currentTimeMillis()
        fun tr(what: String) { if (!trace) return
            val rt = Runtime.getRuntime(); val heap = (rt.totalMemory() - rt.freeMemory()) shr 20
            val rss = try { File("/proc/self/status").readLines().first { it.startsWith("VmRSS") }.split(Regex("\\s+"))[1].toLong() shr 10 } catch (e: Exception) { -1L }
            System.out.println("TRACE %7.1fs heap=%dM rss=%dM %s".format((System.currentTimeMillis() - tStart) / 1000.0, heap, rss, what)); System.out.flush() }
        for (path in files) {
            val t0 = System.currentTimeMillis()
            tr("load $path")
            val g0 = GraphIO.loadDimacs(File(path).toPath())
            // SC_COMPLEMENT=1 (2026-10-02): complement every dense pair of 1-WL classes first (Aut-preserving), then run the
            // whole chain -- colouring included -- on the sparser graph
            // affine planes (2026-10-02, Aff25): run the chain on the projective completion with the new elements marked, where
            // the frame rule and the net invariants apply (SC_AFFINE=0 disables)
            val affine = if (System.getenv("SC_AFFINE") != "0") affineCompletion(g0) else null
            if (affine != null) tr("affine plane: completed to a projective plane, n ${g0.n} -> ${affine.first.n}")
            // SC_NET=1 (2026-11-07): run the chain on the point-line incidence graph of
            // g's clique geometry (lines marked) when cliqueGeometry certifies one; same |Aut|, ~deg/r times fewer edges
            val net = if (affine == null && System.getenv("SC_NET") == "1") cliqueGeometry(g0) else null
            if (System.getenv("SC_NET") == "1") tr(if (net == null) "clique geometry: none, chain on G" else "clique geometry: ${net.lines} lines of size ${net.s}, r=${net.r}, parallel classes ${net.classes}; incidence n=${net.inc.n} m=${net.inc.m}")
            val chiG = if (affine == null && net == null && System.getenv("SC_COMPLEMENT") == "1") colorRefine1WL(g0, dialysis.refinement.uniformSeed(g0.n)).color else null
            val g = affine?.first ?: net?.inc ?: if (chiG != null) complementDense(g0, chiG, ::tr) else g0
            tr("loaded n=${g.n} m=${g.m}; ${if (wl1Colour) "1-WL" else "PI"}")
            // when the complement was applied, G' is sparse (PI is cheap there) and usually disconnected: PI separates pieces
            // that 1-WL cannot, and from 1-WL the orbit phase has to refute candidates in the wrong pieces one by one
            // (tnn 182: 11 queries and 16 s from PI, > 20 min from 1-WL) -- so PI on G' regardless of SC_COLOUR
            // SC_VCOL=<file> (2026-11-26, class-2 coloured nets): an initial vertex colouring, one integer per vertex in vertex
            // order (whitespace-separated), refined by 1-WL; the chain then computes Aut(G, colours). Only on the graph as
            // loaded (not with SC_NET / affine / complement).
            val vcol: IntArray? = System.getenv("SC_VCOL")?.let { f -> File(f).readText().trim().split(Regex("\\s+")).map { it.toInt() }.toIntArray()
                .also { require(it.size == g0.n) { "SC_VCOL: ${it.size} colours for ${g0.n} vertices" } } }
            require(vcol == null || (net == null && affine == null && chiG == null)) { "SC_VCOL only on the graph as loaded" }
            // SC_ROOT_VCOL=<c> (2026-11-26): roots only among vertices of SC_VCOL colour c (class-2 typed nets: c = 0, cells)
            ChainStats.rootAllowed = System.getenv("SC_ROOT_VCOL")?.toInt()?.let { rc -> requireNotNull(vcol) { "SC_ROOT_VCOL needs SC_VCOL" }; BooleanArray(g0.n) { vcol[it] == rc } }
                // SC_ROOT_BELOW=N (2026-11-26): roots only among vertices 0..N-1 (typed nets with algebra colours: the cells)
                ?: System.getenv("SC_ROOT_BELOW")?.toInt()?.let { nb -> BooleanArray(g0.n) { it < nb } }
            ChainStats.rootReplaced = 0
            val col0 = if (vcol != null) colorRefine1WL(g, Array(g.n) { Content.Num(vcol[it].toLong()) as Content }).color
                      else if (net != null) colorRefine1WL(g, Array(g.n) { Content.Num(net.marker[it].toLong()) as Content }).color
                      else if (wl1Colour && g === g0) colorRefine1WL(g, when (System.getenv("SC_SEED")) { "k4" -> k4Seed(g, ::tr); "cross" -> crossSeed(g, ::tr); else -> dialysis.refinement.uniformSeed(g.n) }).color
                      else dialysis.refinement.dispatchColouring(g).colouring
            // complement mode: Aut(G') = Aut(G) only for permutations that keep G's classes, so the colouring of G' is combined
            // with G's 1-WL classes and refined (G' can be disconnected, and then Aut(G') alone could mix pieces of different classes)
            val col = if (affine != null) colorRefine1WL(g, Array(g.n) { v -> Content.Num(fnv64(col0[v].serialize() + "|m" + affine.second[v])) }).color
                      else if (chiG == null) col0 else colorRefine1WL(g, Array(g.n) { v -> Content.Num(fnv64(col0[v].serialize() + "|" + chiG[v].serialize())) }).color
            tr("colouring done: ${col.map { it.serialize() }.toSet().size} classes")
            val sb = StringBuilder("== ${File(path).name} n=${g.n}${if (wl1Colour) " colour=1-WL" else ""}\n")
            ChainStats.invocations = 0   // per instance
            // a complemented graph that falls apart is solved by combination: the pipeline itself only sees connected graphs
            // SC_SPLIT_FIXED=1 (2026-11-13, GIANT_LEMMA.md Lemma I as an algorithm): vertices in singleton classes of the
            // stable colouring are fixed by Aut(G, col), and in a stable colouring same-coloured vertices agree on adjacency
            // to each of them, so Aut(G, col) = Aut(G - S, col|) extended by the identity on S. If G - S falls apart (a hub
            // holding copies together), solve by components: isomorphism types by union tests, |Aut| = prod |Aut(C)|^k k!.
            // default ON since 2026-11-13 (q37 regression: 26 instances / 20 families, |Aut| identical, times equal, split
            // never triggered there; S3 twisted copies m = 20 linear instead of a timeout at m = 6); SC_SPLIT_FIXED=0 disables
            val fixedSplit: Pair<IntArray, Graph>? = if (dialysis.util.Flags.on("SC_SPLIT_FIXED") && chiG == null) {
                val cnt = HashMap<String, Int>(); for (c in col) { val k = c.serialize(); cnt[k] = (cnt[k] ?: 0) + 1 }
                val keep = (0 until g.n).filter { cnt[col[it].serialize()]!! > 1 }.toIntArray()
                if (keep.size < g.n && keep.isNotEmpty()) { val sub = g.induced(keep).first; if (componentsOf(sub).size > 1) keep to sub else null } else null
            } else null
            if (fixedSplit != null) tr("fixed split: ${g.n - fixedSplit.first.size} singleton vertices removed, ${componentsOf(fixedSplit.second).size} components")
            val res = if (chiG != null && g !== g0 && componentsOf(g).size > 1) solveByComponents(g, chiG, maxDepth, ::tr)
                      else if (fixedSplit != null) {
                          val (keep, sub) = fixedSplit
                          val r = solveByComponents(sub, Array(keep.size) { col[keep[it]] }, maxDepth, ::tr)
                          ChainOutcome(r.total, r.ok, "   fixed split: ${g.n - keep.size} singleton vertices fixed, G - S has ${componentsOf(sub).size} components\n" + r.log,
                                       r.gens.map { p -> IntArray(g.n) { it }.also { q -> for (x in keep.indices) q[keep[x]] = keep[p[x]] } })
                      }
                      else if (System.getenv("SC_RESET") == "1" || System.getenv("SC_RESET") == "adaptive") runChainWithReset(g, col, maxDepth, minDepth, naive, planeRemove, ::tr)
                      else runChain(g, col, maxDepth, minDepth, naive, planeRemove, ::tr)
            sb.append(res.log)
            sb.appendLine("   INVOCATIONS ${ChainStats.invocations}")
            if (chiG != null && g !== g0 && res.total != null) {
                // complement mode: every final generator must also be an automorphism of the ORIGINAL graph and keep its classes
                val edges0 = HashSet<Long>(); for (u in 0 until g0.n) for (v in g0.adj[u]) edges0.add(u.toLong() * g0.n + v)
                val bad = res.gens.count { p -> (0 until g0.n).any { u -> chiG[p[u]] != chiG[u] || g0.adj[u].any { v -> (p[u].toLong() * g0.n + p[v]) !in edges0 } } }
                sb.appendLine("   complement mode: ${res.gens.size - bad} of ${res.gens.size} generators verified on the original graph" + (if (bad > 0) "  ** FAILED **" else ""))
            }
            if (affine != null) {
                sb.appendLine("   affine plane: chain on its projective completion (n ${g0.n} -> ${g.n}), new elements marked")
                if (res.total != null) {
                    val edges0 = HashSet<Long>(); for (u in 0 until g0.n) for (v in g0.adj[u]) edges0.add(u.toLong() * g0.n + v)
                    val bad = res.gens.count { p -> (0 until g0.n).any { u -> p[u] >= g0.n || affine.second[p[u]] != affine.second[u] || g0.adj[u].any { v -> p[v] >= g0.n || (p[u].toLong() * g0.n + p[v]) !in edges0 } } }
                    sb.appendLine("   affine mode: ${res.gens.size - bad} of ${res.gens.size} generators verified on the original graph" + (if (bad > 0) "  ** FAILED **" else ""))
                }
            }
            if (net != null) {
                sb.appendLine("   clique geometry (SC_NET): chain on the incidence graph, ${net.lines} lines of size ${net.s}, r=${net.r}, parallel classes ${net.classes}, n ${g0.n} -> ${g.n}, m ${g0.m} -> ${g.m}")
                if (res.total != null) {
                    val bad = res.gens.count { p -> (0 until g0.n).any { u -> p[u] >= g0.n || g0.adj[u].any { v -> p[v] >= g0.n || java.util.Arrays.binarySearch(g0.adj[p[u]], p[v]) < 0 } } }
                    sb.appendLine("   net mode: ${res.gens.size - bad} of ${res.gens.size} generators verified on the original graph" + (if (bad > 0) "  ** FAILED **" else ""))
                }
            }
            if (ChainStats.rootAllowed != null) sb.appendLine("   roots restricted (SC_ROOT_VCOL ${System.getenv("SC_ROOT_VCOL")}, SC_ROOT_BELOW ${System.getenv("SC_ROOT_BELOW")}): ${ChainStats.rootReplaced} root choices replaced")
            if (vcol != null && res.total != null) {
                val bad = res.gens.count { p -> (0 until g.n).any { u -> vcol[p[u]] != vcol[u] } }
                sb.appendLine("   vertex colours (SC_VCOL): ${res.gens.size - bad} of ${res.gens.size} generators preserve them" + (if (bad > 0) "  ** FAILED **" else ""))
            }
            if (res.total == null) { sb.appendLine("   no exact depth within $maxDepth"); out.appendText(sb.toString()); print(sb); continue }
            val total = res.total; val ok = res.ok
            // our time ends HERE: everything below is checking only (2026-10-01, Christos: keep the oracle separate)
            val ours = (System.currentTimeMillis() - t0) / 1000.0
            // known |Aut| where the file name says what the graph is (johnson-n-k, hypercube-d): a check without Traces
            val known = knownAut(File(path).name)
            val knownTxt = if (known == null) "" else "  formula ${"%.6g".format(known)} agree=${ok && Math.abs(total - known) <= 1e-9 * known}"
            // SC_NO_TRACES=1: no Traces in this run (the oracle is a separate job, uncoloured Traces: run_traces.sh).
            // Otherwise Traces on the UNCOLOURED graph -- an independent check, not one that shares our PI colouring.
            val trTxt = if (noTraces) "" else {
                tr("Traces check")
                val tt = System.currentTimeMillis()
                val trAut = traces.certifyAll(g, listOf(IntArray(g.n) { it }), getcanon = false).stats.autOrder
                "  Traces ${"%.6g".format(trAut)}  agree=${ok && Math.abs(total - trAut) <= 1e-9 * maxOf(1.0, trAut)}  traces ${(System.currentTimeMillis() - tt) / 1000.0}s"
            }
            sb.appendLine("   |Aut| = ${"%.6g".format(total)}${if (!ok) " (incomplete)" else ""}  ours ${ours}s$knownTxt$trTxt")
            out.appendText(sb.toString()); print(sb)
        }
    }

    /** Johnson graph J(n, k): the k-subsets of {0..n-1}, adjacent iff they share k-1 elements. Vertex ids are a seeded
     *  random permutation of the lexicographic order, so the numbering does not hand the structure to the solver. */
    internal fun johnsonGraph(n: Int, k: Int, seed: Long = 1000L * n + k): Graph {
        val subsets = mutableListOf<Int>()
        for (mask in 0 until (1 shl n)) if (Integer.bitCount(mask) == k) subsets.add(mask)
        val perm = subsets.indices.shuffled(java.util.Random(seed))
        val id = HashMap<Int, Int>(); subsets.forEachIndexed { i, s -> id[s] = perm[i] }
        val adj = Array(subsets.size) { mutableListOf<Int>() }
        for (s in subsets) for (a in 0 until n) if (s and (1 shl a) != 0) for (b in 0 until n) if (s and (1 shl b) == 0)
            adj[id.getValue(s)].add(id.getValue(s xor (1 shl a) or (1 shl b)))
        return Graph(subsets.size, Array(subsets.size) { adj[it].sorted().toIntArray() }, Array(subsets.size) { "$it" })
    }

    /** Writes graphs/johnson/johnson-n-k (DIMACS) for the family sweep: k = 3..6, n from 2k up to about 1,000 vertices.
     *  (k = 2 is the triang family: J(m, 2) = line graph of K_m.) Env JOHNSON_DIR (default graphs/johnson). */
    fun johnsonGenerate() {
        val dir = File(System.getenv("JOHNSON_DIR") ?: "graphs/johnson"); dir.mkdirs()
        val specs = (6..18).map { it to 3 } + (8..14).map { it to 4 } + (10..13).map { it to 5 } + (12..13).map { it to 6 }
        for ((n, k) in specs) {
            val g = johnsonGraph(n, k)
            // no comment line: the series campaign reads the 'p edge' header from the FIRST line
            val sb = StringBuilder("p edge ${g.n} ${g.m}\n")
            for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) sb.append("e ${u + 1} ${w + 1}\n")
            File(dir, "johnson-$n-$k").writeText(sb.toString())
            println("johnson-$n-$k n=${g.n} m=${g.m}")
        }
    }

    /** Small Johnson graphs through the chain, checked against the closed form |Aut(J(n,k))| = n! (x2 when n = 2k) --
     *  no Traces anywhere. */
    fun johnsonChainSmall() {
        for ((n, k) in listOf(6 to 3, 7 to 3, 8 to 3, 8 to 4, 9 to 4)) {
            val g = johnsonGraph(n, k)
            val col = dialysis.refinement.dispatchColouring(g).colouring
            val res = runChain(g, col)
            val want = knownAut("johnson-$n-$k")!!
            println("J($n,$k) n=${g.n}: |Aut| = ${res.total} (formula $want) ok=${res.ok}\n${res.log}")
            // plain check(): throws under JUnit and under scripts/TestMethodRunner (no JUnit on that classpath)
            check(res.total != null && res.ok) { "J($n,$k): no exact depth / unresolved orbit queries" }
            check(Math.abs(res.total!! - want) <= 1e-9 * want) { "J($n,$k): |Aut| = ${res.total}, expected $want" }
        }
    }

    /** Small hypercubes Q_3..Q_7 through the chain, checked against |Aut(Q_d)| = 2^d d! -- no Traces anywhere.
     *  (The family files are written by scripts/gen_hypercube.py; this test builds the graphs in memory.) */
    fun hypercubeChainSmall() {
        for (d in 3..7) {
            val n = 1 shl d; val perm = (0 until n).shuffled(java.util.Random(1000L * d + 7))
            val adj = Array(n) { mutableListOf<Int>() }
            for (v in 0 until n) for (b in 0 until d) adj[perm[v]].add(perm[v xor (1 shl b)])
            val g = Graph(n, Array(n) { adj[it].sorted().toIntArray() }, Array(n) { "$it" })
            val col = dialysis.refinement.dispatchColouring(g).colouring
            val res = runChain(g, col)
            val want = knownAut("hypercube-$d")!!
            println("Q_$d n=$n: |Aut| = ${res.total} (formula $want) ok=${res.ok}\n${res.log}")
            check(res.total != null && res.ok) { "Q_$d: no exact depth / unresolved orbit queries" }
            check(Math.abs(res.total!! - want) <= 1e-9 * want) { "Q_$d: |Aut| = ${res.total}, expected $want" }
        }
    }

    /** |Aut| known in closed form from the file name: johnson-n-k -> n! (x2 when n = 2k, complementation);
     *  hypercube-d -> 2^d d! (the hyperoctahedral group). */
    internal fun knownAut(name: String): Double? {
        Regex("""hypercube-(\d+)""").find(name)?.let { h -> val d = h.groupValues[1].toInt()
            var f = Math.pow(2.0, d.toDouble()); for (i in 2..d) f *= i; return f }
        val m = Regex("""johnson-(\d+)-(\d+)""").find(name) ?: return null
        val n = m.groupValues[1].toInt(); val k = m.groupValues[2].toInt()
        var f = 1.0; for (i in 2..n) f *= i
        return if (2 * k == n) 2 * f else f
    }
}

/** SC_SEED=k4 (2026-11-11, srgb 2-WL-blind blocks): seed 1-WL with the number of 4-cliques through each vertex. An
 *  Aut-invariant, so the chain stays sound; 2-WL cannot see it (rook 4x4 and Shrikhande are both srg(16,6,2,2), equal
 *  triangle counts, but every rook vertex lies in 2 K4s and no Shrikhande vertex does). Cost sum_v C(deg v, 3); vertices
 *  of degree > SC_SEED_MAXDEG (64) get -1 -- a function of the degree, so still invariant. On srgb-4-4 the seeded
 *  1-WL classes equal the 18 orbits (plain 1-WL: 3). */
internal fun k4Seed(g: Graph, tr: (String) -> Unit): Array<Content> {
    val maxDeg = System.getenv("SC_SEED_MAXDEG")?.toIntOrNull() ?: 64
    val t0 = System.currentTimeMillis()
    fun adjTo(a: Int, b: Int) = java.util.Arrays.binarySearch(g.adj[a], b) >= 0
    val cnt = LongArray(g.n) { v ->
        val nb = g.adj[v]; if (nb.size > maxDeg) return@LongArray -1L
        var k = 0L
        for (i in nb.indices) for (j in i + 1 until nb.size) { if (!adjTo(nb[i], nb[j])) continue
            for (l in j + 1 until nb.size) if (adjTo(nb[i], nb[l]) && adjTo(nb[j], nb[l])) k++ }
        k
    }
    tr("k4 seed: ${cnt.toSet().size} values in ${System.currentTimeMillis() - t0} ms")
    return Array(g.n) { Content.Num(cnt[it]) as Content }
}

/** SC_SEED=cross (2026-11-11, class-2 loops): the cross invariant of a degree-3 vertex p of a 3-net incidence graph. For an
 *  ordered pair of p's lines (Li, Lj), phi_ij maps x on Li (x != p) to the point of Lj on the unique other line through x
 *  that meets Lj; the composition phi_ki . phi_jk . phi_ij permutes Li - {p}. Value of p = the sorted multiset of the cycle
 *  types over the 6 orderings (a function of the loop's translations at p; constant on group tables, where it is trivial).
 *  Built from structure only: if any step is ambiguous (not exactly one other line meeting Lj, or not exactly one common
 *  point), p gets the constant "undefined" value, so the seed is Aut-invariant on every graph. Other vertices get -1.
 *  On rnd-128 the seeded 1-WL classes equal the 304 Traces orbits (plain 1-WL: 2); cub-128 11 of 33; grp-128 2 = 2. */
internal fun crossSeed(g: Graph, tr: (String) -> Unit): Array<Content> {
    val t0 = System.currentTimeMillis()
    // common degree-3 neighbour of two vertices: key (min, max) -> x, or -2 if more than one
    val common = HashMap<Long, Int>()
    for (x in 0 until g.n) { val nb = g.adj[x]; if (nb.size != 3) continue
        for (i in 0 until 3) for (j in i + 1 until 3) { val a = minOf(nb[i], nb[j]); val b = maxOf(nb[i], nb[j])
            val k = a.toLong() * g.n + b; common[k] = if (common.containsKey(k)) -2 else x } }
    fun meet(a: Int, b: Int): Int { if (a == b) return -1; val k = minOf(a, b).toLong() * g.n + maxOf(a, b); return common[k] ?: -1 }
    val UNDEF = Long.MIN_VALUE + 7
    val seed = LongArray(g.n) { -1L }
    var defined = 0
    for (p in 0 until g.n) { val L = g.adj[p]; if (L.size != 3) continue
        fun phi(li: Int, lj: Int): HashMap<Int, Int>? { val out = HashMap<Int, Int>()
            for (x in g.adj[li]) { if (x == p) continue; if (g.adj[x].size != 3) return null
                var y = -1; var hits = 0
                for (m in g.adj[x]) { if (m == li) continue; val c = meet(m, lj); if (c == -2) return null; if (c >= 0) { hits++; y = c } }
                if (hits != 1) return null; out[x] = y }
            return out }
        val types = ArrayList<String>(); var ok = true
        loop@ for (o in listOf(intArrayOf(0, 1, 2), intArrayOf(0, 2, 1), intArrayOf(1, 0, 2), intArrayOf(1, 2, 0), intArrayOf(2, 0, 1), intArrayOf(2, 1, 0))) {
            val a = phi(L[o[0]], L[o[1]]); val b = phi(L[o[1]], L[o[2]]); val c = phi(L[o[2]], L[o[0]])
            if (a == null || b == null || c == null) { ok = false; break@loop }
            val perm = HashMap<Int, Int>(); for ((x, y) in a) { val z = b[y]; val w = if (z == null) null else c[z]; if (w == null || w !in a) { ok = false; break@loop }; perm[x] = w }
            val seen = HashSet<Int>(); val cyc = ArrayList<Int>()
            for (s in perm.keys) { if (s in seen) continue; var k = 0; var x = s; while (seen.add(x)) { x = perm.getValue(x); k++ }; cyc.add(k) }
            types.add(cyc.sorted().joinToString(","))
        }
        seed[p] = if (ok) { defined++; dialysis.chain.fnv64(types.sorted().joinToString("|")) } else UNDEF
    }
    tr("cross seed: $defined points defined, ${seed.toSet().size} values in ${System.currentTimeMillis() - t0} ms")
    return Array(g.n) { Content.Num(seed[it]) as Content }
}
