package dialysis.chain

import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.defaultRootRule
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.refinement.colorRefine1WL
import dialysis.solver.*
import dialysis.util.GraphIO
import java.io.File

// Pure helpers of the chain: hashing and refinement, root rules, components and complements.

internal fun h64(s: String): Long { var h = -0x3c5a2d1e7b9f4c11L; for (ch in s) { h = (h xor ch.code.toLong()) * 0x100000001b3L; h = h xor (h ushr 29) }; return h }

internal val FP_MARK = h64("fingerprint-mark")

internal fun mix64(x: Long): Long { var z = x + -0x61c8864680b583ebL; z = (z xor (z ushr 30)) * -0x40a7b892e31b1a47L; z = (z xor (z ushr 27)) * -0x6b2fb644ecceee15L; return z xor (z ushr 31) }

// ───────────── Stage 2 (2026-09-29): decomposition-guided stabiliser chain, every level solved by OUR solver ─────────────

/** Canonical hash-1-WL of G from PI colouring [col] with [marks] individualised (mark i -> its own colour). */
internal fun refined(g: Graph, col: Array<Content>, marks: List<Int>): LongArray {
    val c0 = LongArray(g.n) { h64(col[it].serialize()) }
    marks.forEachIndexed { i, v -> c0[v] = h64("mark$i") }
    var c = c0; var k = c.toSet().size
    while (true) {
        val nx = LongArray(g.n) { v -> var s = 0L; val xs = LongArray(g.adj[v].size) { c[g.adj[v][it]] }; xs.sort(); for (x in xs) s = s * 1000003L + x; h64("${c[v]}|$s") }
        val k2 = nx.toSet().size; c = nx; if (k2 == k) return c; k = k2
    }
}

internal fun asContent(c: LongArray) = Array(c.size) { Content.Num(c[it]) as Content }

internal fun fnv64(s: String): Long { var h = -0x340d631b7bdddcdbL; for (ch in s) { h = h xor ch.code.toLong(); h *= 0x100000001b3L }; return h }

/** Next root: lowest vertex of the smallest non-singleton refined class inside the LARGEST remainder part of the
 *  recursion so far (decomposition-guided); falls back to the whole graph's smallest non-singleton class. */
internal fun nextRoot(g: Graph, c: LongArray, part: IntArray, generalPosition: Boolean = false): Int? {
    // generalPosition (the last decomposition had NO remainder: planes, affine planes): the lowest vertex of the LARGEST
    // refined class, so the base points are in general position (the smallest class picks collinear points on planes:
    // pg2-9 needed 12 roots and 845k extension queries). Otherwise decomposition-guided: smallest class in the part.
    val cls = part.toList().groupBy { c[it] }.values.filter { it.size > 1 }.ifEmpty { (0 until g.n).groupBy { c[it] }.values.filter { it.size > 1 } }
    if (cls.isEmpty()) return null
    return if (generalPosition) cls.maxWith(compareBy<List<Int>>({ it.size }, { -it.min() })).min()
           else cls.minWith(compareBy({ it.size }, { it.min() })).min()
}

/** SC_ROOT=split (2026-11-10, loop family: the same cml-243 graph gave tau 69 or 43,760 depending only on which vertex of the
 *  smallest class nextRoot took): try the lowest vertex of each of the SC_SPLIT_TRIES (16) smallest non-singleton classes of
 *  the part, refine with it marked, keep the one giving the most refined classes (ties: smaller largest class, then the
 *  nextRoot order). Any root is sound for |Aut|; this only changes the base. */
internal fun splitRoot(g: Graph, col: Array<Content>, c: LongArray, part: IntArray, roots: List<Int>): Int? {
    val cls = part.toList().groupBy { c[it] }.values.filter { it.size > 1 }.ifEmpty { (0 until g.n).groupBy { c[it] }.values.filter { it.size > 1 } }
    if (cls.isEmpty()) return null
    val tries = System.getenv("SC_SPLIT_TRIES")?.toIntOrNull() ?: 16
    // SC_SPLIT_WITHIN=1: fill the tries with vertices INSIDE the smallest classes (a class is not an orbit: two vertices of
    // one class can split very differently, 247 vs 252 on cml-243); default: the lowest vertex of each class
    val sorted = cls.sortedWith(compareBy({ it.size }, { it.min() }))
    val cand = if (System.getenv("SC_SPLIT_WITHIN") == "1") sorted.flatMap { it.sorted() }.take(tries) else sorted.take(tries).map { it.min() }
    val t0 = System.currentTimeMillis()
    val score = cand.parallelStream().map { v ->
        val r = refined(g, col, roots + v); val sz = HashMap<Long, Int>(); for (x in r) sz.merge(x, 1, Int::plus)
        Triple(v, sz.size, sz.values.max())
    }.toList()
    val best = score.withIndex().maxWith(compareBy({ it.value.second }, { -it.value.third }, { -it.index })).value
    System.err.println("SPLITROOT depth ${roots.size}: ${score.joinToString(" ") { "${it.first}:${it.second}/${it.third}" }} -> ${best.first} (${System.currentTimeMillis() - t0} ms)")
    return best.first
}

/** True iff [g] is the incidence graph of a projective plane: bipartite, sides of equal size N = q^2+q+1, every vertex
 *  of degree q+1, and every two vertices of one side have exactly one common neighbour (checked on the point side:
 *  the lines cover every pair of points exactly once; the dual statement then follows by counting). */
internal fun isProjectivePlane(g: Graph): Boolean {
    val side0 = g.bipartition()?.first ?: return false
    val pts = (0 until g.n).filter { it in side0 }; if (pts.size * 2 != g.n) return false
    val q = g.adj[pts[0]].size - 1
    if (q < 2 || pts.size != q * q + q + 1 || (0 until g.n).any { g.adj[it].size != q + 1 }) return false
    val idx = IntArray(g.n) { -1 }; pts.forEachIndexed { i, v -> idx[v] = i }
    val np = pts.size; val seen = java.util.BitSet(np * np)
    for (l in 0 until g.n) if (l !in side0) { val on = g.adj[l]
        for (a in on.indices) for (b in a + 1 until on.size) { val x = idx[on[a]] * np + idx[on[b]]; if (seen[x]) return false; seen[x] = true } }
    return true
}

/** Join/meet closure of [roots] in a projective plane's incidence graph: the smallest vertex set containing the roots
 *  and, for every two members of one side, their unique common neighbour (the line through two points, the meet of
 *  two lines). Refinement with the roots individualised makes every member of this closure a singleton. */
internal fun planeClosure(g: Graph, roots: List<Int>): BooleanArray {
    val inC = BooleanArray(g.n); val side0 = g.bipartition()!!.first
    val members = arrayOf(ArrayList<Int>(), ArrayList<Int>())
    val queue = ArrayDeque<Int>()
    fun add(v: Int) { if (!inC[v]) { inC[v] = true; queue.add(v) } }
    roots.forEach(::add)
    val mark = IntArray(g.n) { -1 }
    while (queue.isNotEmpty()) {
        val v = queue.removeFirst(); val sd = if (v in side0) 0 else 1
        for (w in g.adj[v]) mark[w] = v
        for (u in members[sd]) { for (w in g.adj[u]) if (mark[w] == v) { add(w); break } }
        members[sd].add(v)
    }
    return inC
}

/** Lowest vertex of the smallest non-singleton class among [vs], or null. */
internal fun smallestClassMin(c: LongArray, vs: Collection<Int>): Int? {
    val size = HashMap<Long, Int>(); for (x in c) size.merge(x, 1, Int::plus)
    return vs.filter { size.getValue(c[it]) > 1 }.groupBy { c[it] }.values.minWithOrNull(compareBy<List<Int>>({ it.size }, { it.min() }))?.min()
}

/** The line (maximum clique) through adjacent u, v in a block graph with 3 lines per vertex: u, v and the common
 *  neighbours with at least |C| - [slack] neighbours inside C = N(u) n N(v) (Lemma 1: slack 3 for Latin square graphs,
 *  Lemma 1': slack 5 for STS block graphs; the off-line common neighbours have at most 1 / 4). */
internal fun lineThrough(g: Graph, u: Int, v: Int, slack: Int): Set<Int> {
    val cn = g.adj[u].filter { java.util.Arrays.binarySearch(g.adj[v], it) >= 0 }.toHashSet()
    return cn.filter { w -> g.adj[w].count { it in cn } >= cn.size - slack }.toHashSet().also { it.add(u); it.add(v) }
}

/** SC_ROOT=lineframe (Theorem (Latin squares), CLOSURE_BOUND_SPEC): r1 a neighbour of r0, r2 a neighbour of r0 off the
 *  line l = l(r0, r1), then non-singleton cells of l. Null when it does not apply (the default rules take over). */
internal fun lineFrameRoot(g: Graph, c: LongArray, roots: List<Int>): Int? {
    if (roots.isEmpty()) return null
    val x = roots[0]
    if (roots.size == 1) return smallestClassMin(c, g.adj[x].toList())
    val l = lineThrough(g, x, roots[1], 3)
    if (roots.size == 2) return smallestClassMin(c, g.adj[x].filter { it !in l })
    return smallestClassMin(c, l)
}

/** SC_ROOT=pointframe (Theorem (STS)): r1 a neighbour of r0 (common point p, pencil P), r2 a common neighbour of r0, r1
 *  off P (pencil A = l(r0, r2)); then alternately t = a non-singleton block of P and t2 = a block of A adjacent to t
 *  (2 candidates: the blocks through the identified point of A and one of t's other points). */
internal fun pointFrameRoot(g: Graph, c: LongArray, roots: List<Int>): Int? {
    if (roots.isEmpty()) return null
    val x = roots[0]
    if (roots.size == 1) return smallestClassMin(c, g.adj[x].toList())
    val pen = lineThrough(g, x, roots[1], 5)
    if (roots.size == 2) return smallestClassMin(c, g.adj[x].filter { it !in pen && java.util.Arrays.binarySearch(g.adj[roots[1]], it) >= 0 })
    val a = lineThrough(g, x, roots[2], 5)
    val t = roots.drop(3).lastOrNull { it in pen }
    if (t != null) smallestClassMin(c, g.adj[t].filter { it in a && it != x })?.let { return it }
    return smallestClassMin(c, pen)
}

/** FRAME root rule for projective planes (2026-10-01, Prop. "start-up" in paper3): the next root is a non-singleton
 *  vertex that is neither in the join/meet closure of the roots nor incident with any member of it -- this gives a
 *  quadrangle within five roots (q >= 4); null if no such vertex (then any vertex outside the closure will do). Among
 *  the admissible vertices: the lowest one of the largest refined class. */
internal fun frameRoot(g: Graph, c: LongArray, roots: List<Int>): Int? {
    val clos = planeClosure(g, roots)
    val size = HashMap<Long, Int>(); for (v in 0 until g.n) size.merge(c[v], 1, Int::plus)
    // incident with no closure member; a singleton is allowed too (individualising it changes no colour but adds it
    // to the closure, which is what the start-up lemma counts) -- non-singletons are preferred
    val ok = (0 until g.n).filter { v -> !clos[v] && g.adj[v].none { clos[it] } }
    if (ok.isEmpty()) return null
    val nonSingle = ok.filter { size.getValue(c[it]) > 1 }
    if (nonSingle.isEmpty()) return ok.min()
    return nonSingle.groupBy { c[it] }.values.maxWith(compareBy<List<Int>>({ it.size }, { -it.min() })).min()
}

/** Vertices admissible after [roots] in the sense of [frameRoot]: outside the closure and incident with no member. */
internal fun frameAdmissible(g: Graph, roots: List<Int>): List<Int> {
    if (roots.isEmpty()) return (0 until g.n).toList()
    val clos = planeClosure(g, roots)
    return (0 until g.n).filter { v -> !clos[v] && g.adj[v].none { clos[it] } }
}

/** Pass-2 root rule: the non-singleton refined class with the FEWEST orbits of the known group K_(roots) (one orbit =
 *  Condition A certified there), ties to the larger class; inside it the lowest vertex of the largest K-orbit. */
internal fun knownGroupRoot(g: Graph, c: LongArray, k: List<IntArray>): Int? {
    val par = IntArray(g.n) { it }
    fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
    for (h in k) for (v in 0 until g.n) { val a = find(v); val bb = find(h[v]); if (a != bb) par[maxOf(a, bb)] = minOf(a, bb) }
    val cls = (0 until g.n).groupBy { c[it] }.values.filter { it.size > 1 }
    if (cls.isEmpty()) return null
    val best = cls.minWith(compareBy<List<Int>>({ cl -> cl.map { find(it) }.toSet().size }, { -it.size }, { it.min() }))
    val orbs = best.groupBy { find(it) }.values
    return orbs.maxWith(compareBy<List<Int>>({ it.size }, { -it.min() })).min()
}

/** One instance of the chain (see [stabiliserChain]): |Aut| = prod |orbit_j| * |Aut(H)| by our solver only, or total = null
 *  when no depth up to [maxDepth] is exact. [col] = PI colouring. No Traces in here. */
/** If [g] is the incidence graph of an affine plane of order q >= 2 (q^2 points of degree q+1, q^2+q lines of degree q,
 *  bipartite, two points on exactly one line), return its projective completion: one new point per parallel class of
 *  lines (ids n..n+q) joined to the lines of its class, and one new line (id n+q+1) through the new points; together with
 *  marker colours 0 = point, 1 = line, 2 = point at infinity, 3 = line at infinity. Every automorphism of the affine plane
 *  extends uniquely to the completion and fixes the line at infinity, and every marker-preserving automorphism of the
 *  completion restricts to one of the affine plane, so |Aut(G)| = |Aut(P, markers)|. Null if [g] is not an affine plane. */
internal fun affineCompletion(g: Graph): Pair<Graph, IntArray>? {
    val deg = IntArray(g.n) { g.adj[it].size }; val ds = deg.toSet()
    if (ds.size != 2) return null
    val q = ds.min(); if (q < 2 || ds.max() != q + 1) return null
    val pts = (0 until g.n).filter { deg[it] == q + 1 }; val lines = (0 until g.n).filter { deg[it] == q }
    if (pts.size != q * q || lines.size != q * q + q) return null
    val isPt = BooleanArray(g.n); for (v in pts) isPt[v] = true
    if ((0 until g.n).any { u -> g.adj[u].any { v -> isPt[u] == isPt[v] } }) return null
    val seen = IntArray(g.n) { -1 }
    for (p in pts) { var c = 0
        for (l in g.adj[p]) for (x in g.adj[l]) if (x != p) { if (seen[x] == p) return null; seen[x] = p; c++ }
        if (c != q * q - 1) return null }                       // every other point exactly once: two points, one line
    val cls = IntArray(g.n) { -1 }; var k = 0
    for (l in lines) { if (cls[l] >= 0) continue
        val meets = HashSet<Int>(); for (x in g.adj[l]) for (m in g.adj[x]) meets.add(m)
        for (m in lines) if (cls[m] < 0 && (m == l || m !in meets)) cls[m] = k
        k++ }
    if (k != q + 1 || (0 until k).any { c -> lines.count { cls[it] == c } != q }) return null
    val n2 = g.n + q + 2; val inf = g.n + q + 1
    val adj = Array(n2) { ArrayList<Int>() }
    for (u in 0 until g.n) for (v in g.adj[u]) adj[u].add(v)
    for (l in lines) { adj[l].add(g.n + cls[l]); adj[g.n + cls[l]].add(l) }
    for (c in 0..q) { adj[g.n + c].add(inf); adj[inf].add(g.n + c) }
    val marker = IntArray(n2) { v -> when { v == inf -> 3; v >= g.n -> 2; isPt[v] -> 0; else -> 1 } }
    return Graph(n2, Array(n2) { adj[it].sorted().toIntArray() }, Array(n2) { if (it < g.n) g.names[it] else "inf$it" }) to marker
}

/** SC_ROOT=gen2 (November 2026, third paper Version 3, loops section): two-root lookahead on 1-WL singletons. On cml-243 the slow base took loop-
 *  DEPENDENT roots (generated sub-loop 1,3,9,27,81,243 instead of 1,3,9,81,243); the two choices look identical one root
 *  later (78 classes, same sizes) and differ only two roots later, where the singletons = the generated sub-net (6,804 =
 *  81^2 + 3*81). Score of a candidate a: max over sampled b of (singletons, classes) of refine(roots + a + b); then the
 *  one-step (singletons, classes). Candidates: SC_GEN_A (24) vertices spread evenly over the non-singleton classes of the
 *  part (a class is not an orbit, so several per class, never just the lowest), SC_GEN_B (12) second roots likewise in the
 *  refined colouring. Any root is sound for |Aut|; only the base changes. */
internal fun genRoot(g: Graph, col: Array<Content>, c: LongArray, part: IntArray, roots: List<Int>, generalPosition: Boolean = false): Int? {
    fun spread(cl: LongArray, within: IntArray?, m: Int): List<Int> {
        val sz = HashMap<Long, Int>(); for (x in cl) sz.merge(x, 1, Int::plus)
        val dom = (within?.toList() ?: (0 until g.n).toList()).filter { sz.getValue(cl[it]) > 1 }
            .ifEmpty { (0 until g.n).filter { sz.getValue(cl[it]) > 1 } }
        if (dom.isEmpty()) return emptyList()
        val byCls = dom.groupBy { cl[it] }.values.sortedWith(compareBy({ it.size }, { it.min() }))
        val per = maxOf(1, m / byCls.size); val out = ArrayList<Int>()
        for (k in byCls) { val s = k.sorted(); val t = minOf(per, s.size); for (i in 0 until t) out.add(s[(i.toLong() * s.size / t).toInt()]) }
        return out.take(m)
    }
    fun stats(r: LongArray): Pair<Int, Int> { val sz = HashMap<Long, Int>(); for (x in r) sz.merge(x, 1, Int::plus); return sz.values.count { it == 1 } to sz.size }
    val ma = System.getenv("SC_GEN_A")?.toIntOrNull() ?: 24; val mb = System.getenv("SC_GEN_B")?.toIntOrNull() ?: 12
    val cand = spread(c, part, ma)
    if (cand.isEmpty()) return null
    val t0 = System.currentTimeMillis()
    val res = cand.parallelStream().map { a ->
        val ra = refined(g, col, roots + a); val one = stats(ra)
        val bs = spread(ra, null, mb)
        val two = if (bs.isEmpty()) one else bs.map { b -> stats(refined(g, col, roots + a + b)) }.maxWith(compareBy({ it.first }, { it.second }))
        Triple(a, two, one)
    }.toList()
    val best = res.withIndex().maxWith(compareBy({ it.value.second.first }, { it.value.second.second }, { it.value.third.first }, { it.value.third.second }, { -it.index })).value
    System.err.println("GENROOT depth ${roots.size}: ${res.size} cand -> ${best.first} two=${best.second} one=${best.third}; two-step singletons seen ${res.map { it.second.first }.toSortedSet()} (${System.currentTimeMillis() - t0} ms)")
    return best.first
}

/** Clique geometry of [g] (SC_NET, 2026-11-07): [inc] = point-line incidence graph
 *  (points 0..n-1, lines n..n+lines-1), [marker] 0 = point, 1 = line; [classes] = parallel classes of lines if "disjoint or
 *  equal" is an equivalence (the S_k these classes carry is the parity data of the lift), else 0. */
internal class CliqueGeometry(val inc: Graph, val marker: IntArray, val s: Int, val r: Int, val lines: Int, val classes: Int)

/** Lines of [g]: from an uncovered edge uv, T = N(u) ∩ N(v), line = {u, v} + the w in T adjacent to at least half of T.
 *  Accepted only if the lines are cliques of one size s that partition the edges, every vertex lies on r = deg/(s-1) lines,
 *  and s >= r^2 + 2. Then a clique not inside a line has at most 1 + r^2 < s vertices (a point z off a line L meets L's
 *  points through distinct lines of z, so <= r per line, and the clique minus z lies on the r lines through z), hence the
 *  lines are exactly the s-cliques of g: an Aut-invariant family whatever the edge order. Two points share at most one line,
 *  so the restriction to points is injective (trivial kernel), Aut(inc, marker) restricted to points = Aut(g), and adjacency
 *  = collinearity. Null when the conditions fail (the chain then runs on g). */
internal fun cliqueGeometry(g: Graph): CliqueGeometry? {
    val n = g.n; if (n == 0 || g.m == 0) return null
    val deg0 = g.adj[0].size; if ((0 until n).any { g.adj[it].size != deg0 }) return null
    val lineAt = Array(n) { IntArray(g.adj[it].size) { -1 } }
    val mark = IntArray(n) { -1 }; val lines = ArrayList<IntArray>()
    fun pos(u: Int, v: Int) = java.util.Arrays.binarySearch(g.adj[u], v)
    for (u in 0 until n) for (iu in g.adj[u].indices) {
        val v = g.adj[u][iu]; if (v < u || lineAt[u][iu] >= 0) continue
        val id = lines.size
        for (x in g.adj[u]) mark[x] = 2 * id
        val t = g.adj[v].filter { mark[it] == 2 * id }; for (x in t) mark[x] = 2 * id + 1
        val k = ArrayList<Int>(); k.add(u); k.add(v)
        for (w in t) if (g.adj[w].count { mark[it] == 2 * id + 1 } * 2 >= t.size) k.add(w)
        val line = k.sorted().toIntArray()
        if (lines.isNotEmpty() && line.size != lines[0].size) return null
        for (a in line.indices) for (b in a + 1 until line.size) {
            val x = line[a]; val y = line[b]; val px = pos(x, y); if (px < 0) return null   // not a clique
            val py = pos(y, x); if (lineAt[x][px] >= 0 || lineAt[y][py] >= 0) return null   // edge on two lines
            lineAt[x][px] = id; lineAt[y][py] = id }
        lines.add(line)
    }
    val s = lines[0].size; if (s < 3 || deg0 % (s - 1) != 0) return null
    val r = deg0 / (s - 1); if (s < r * r + 2) return null
    val nl = lines.size; val adj = Array(n + nl) { ArrayList<Int>() }
    for ((i, l) in lines.withIndex()) for (p in l) { adj[p].add(n + i); adj[n + i].add(p) }
    val inc = Graph(n + nl, Array(n + nl) { adj[it].sorted().toIntArray() }, Array(n + nl) { if (it < n) g.names[it] else "line${it - n}" })
    // parallel classes: lines through no common point; an equivalence iff every class is pairwise disjoint and covers the points
    val cls = IntArray(nl) { -1 }; var nc = 0; var ok = true
    for (i in 0 until nl) { if (cls[i] >= 0) continue
        val meets = HashSet<Int>(); for (p in lines[i]) for (m in adj[p]) meets.add(m - n)
        val members = (0 until nl).filter { cls[it] < 0 && (it == i || it !in meets) }
        val cover = members.sumOf { lines[it].size }; val pts = HashSet<Int>(); for (m in members) for (p in lines[m]) pts.add(p)
        if (pts.size != cover || cover != n) ok = false
        for (m in members) cls[m] = nc; nc++ }
    return CliqueGeometry(inc, IntArray(n + nl) { if (it < n) 0 else 1 }, s, r, nl, if (ok) nc else 0)
}

/** Connected components of [g], each as a sorted vertex array. */
internal fun componentsOf(g: Graph): List<IntArray> {
    val seen = BooleanArray(g.n); val out = ArrayList<IntArray>()
    for (s0 in 0 until g.n) { if (seen[s0]) continue
        val c = ArrayList<Int>(); val st = ArrayDeque(listOf(s0)); seen[s0] = true
        while (st.isNotEmpty()) { val x = st.removeLast(); c.add(x); for (y in g.adj[x]) if (!seen[y]) { seen[y] = true; st.addLast(y) } }
        out.add(c.sorted().toIntArray()) }
    return out
}

/** The colouring a connected piece starts from: its PI colouring combined with the colours [chi] it inherits, refined.
 *  Both parts are canonical, so isomorphic coloured pieces get the same colour histogram. */
internal fun pieceColouring(sub: Graph, chi: Array<Content>): Array<Content> {
    // PB_COLOUR=wl1 (playbook, 2026-11-23): skip PI on pieces too (PI ran out of heap on parz components); chi alone, refined
    if (System.getenv("PB_COLOUR") == "wl1") return colorRefine1WL(sub, chi).color
    val pi = dialysis.refinement.dispatchColouring(sub).colouring
    return colorRefine1WL(sub, Array(sub.n) { v -> Content.Num(fnv64(pi[v].serialize() + "|" + chi[v].serialize())) }).color
}

/** Replace every pair of colour classes of [col] (and every class's internal edges) that is more than half full by its
 *  complement. For an invariant [col], a colour-preserving permutation preserves the edges between (or inside) classes iff
 *  it preserves the non-edges, so Aut(G, col) = Aut(G', col) = Aut(G): the result is an exact, sparser stand-in for G. */
internal fun complementDense(g: Graph, col: Array<Content>, tr: (String) -> Unit = {}): Graph {
    val keyOf = HashMap<Content, Int>(); val cls = IntArray(g.n) { keyOf.getOrPut(col[it]) { keyOf.size } }
    val k = keyOf.size; val size = LongArray(k); for (c in cls) size[c]++
    val members = Array(k) { ArrayList<Int>() }; for (v in 0 until g.n) members[cls[v]].add(v)
    val cnt = HashMap<Long, Long>()
    for (u in 0 until g.n) for (v in g.adj[u]) if (u < v) { val a = minOf(cls[u], cls[v]); val b = maxOf(cls[u], cls[v]); cnt.merge(a.toLong() * k + b, 1L, Long::plus) }
    val flip = HashSet<Long>()
    for ((key, e) in cnt) { val a = (key / k).toInt(); val b = (key % k).toInt()
        val possible = if (a == b) size[a] * (size[a] - 1) / 2 else size[a] * size[b]
        // only between classes of at least two vertices (a pair of singletons carries no symmetry to expose)
        if (size[a] >= 2 && size[b] >= 2 && 2 * e > possible) flip.add(key) }
    if (flip.isEmpty()) { tr("complement: no dense class pair"); return g }
    val adj = Array(g.n) { u ->
        val out = ArrayList<Int>(); val cu = cls[u]
        for (v in g.adj[u]) { val a = minOf(cu, cls[v]).toLong(); val b = maxOf(cu, cls[v]).toLong(); if (a * k + b !in flip) out.add(v) }
        for (b in 0 until k) { val key = minOf(cu, b).toLong() * k + maxOf(cu, b); if (key !in flip) continue
            for (v in members[b]) if (v != u && java.util.Arrays.binarySearch(g.adj[u], v) < 0) out.add(v) }
        out.sort(); out.toIntArray() }
    val g2 = Graph(g.n, adj, g.names)
    // applied only when it removes at least half of the edges (tnn: -96%); a mild sparsification (chh: -22%) did not help
    if (2L * g2.m > g.m) { tr("complement: ${flip.size} dense class pairs, m ${g.m} -> ${g2.m}: less than half removed, not applied"); return g }
    tr("complement: ${flip.size} dense class pairs of ${cnt.size}, m ${g.m} -> ${g2.m}")
    return g2
}

/** SC_NETCLOSE=1 (2026-11-10, loop family cost model): sub-net closure of a vertex tuple in the point-line incidence graph of
 *  a 3-net (Latin square net): points = the side of degree 3, lines = the other side, two lines meet in at most one point.
 *  closure(T): T's lines and the 3 lines of T's points; then repeatedly a point on two closure lines is added with its third
 *  line. Defined from adjacency only, so |closure| is invariant under every automorphism of G carrying one tuple onto the
 *  other: a node whose image tuple has a different closure size than the domain tuple cannot extend to an automorphism.
 *  Why: on cml-243 the fakes survive to the bottom of the base (cut depth = all remaining levels) although the real tuple
 *  generates 81 and a dependent one 27 elements; 1-WL does not see it (no parallel classes). */
internal class NetClosure private constructor(private val g: Graph, private val isPoint: BooleanArray) {
    companion object {
        val pruned = java.util.concurrent.atomic.AtomicLong()
        fun of(g: Graph): NetClosure? {
            val (a, b) = g.bipartition() ?: return null
            val pts = when { a.all { g.adj[it].size == 3 } -> a; b.all { g.adj[it].size == 3 } -> b; else -> return null }
            return NetClosure(g, BooleanArray(g.n) { it in pts })
        }
    }
    /** number of vertices (points + lines) of the sub-net generated by [t] */
    fun size(t: List<Int>): Int {
        val inL = BooleanArray(g.n); val cnt = IntArray(g.n); val inP = BooleanArray(g.n)
        val q = ArrayDeque<Int>(); var size = 0
        fun addLine(l: Int) { if (!inL[l]) { inL[l] = true; size++; q.add(l) } }
        fun addPoint(p: Int) { if (!inP[p]) { inP[p] = true; size++; for (l in g.adj[p]) addLine(l) } }
        for (v in t) if (isPoint[v]) addPoint(v) else addLine(v)
        while (q.isNotEmpty()) { val l = q.removeFirst()
            for (p in g.adj[l]) if (!inP[p]) { cnt[p]++; if (cnt[p] >= 2) addPoint(p) } }
        return size
    }
}
