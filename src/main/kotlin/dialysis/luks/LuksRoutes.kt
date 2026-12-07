package dialysis.luks

import dialysis.cl.TracesJni
import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.group.PermGroup
import dialysis.group.Perms
import dialysis.refinement.colorRefine1WL
import dialysis.refinement.dispatchColouring
import dialysis.solver.*
import dialysis.util.GraphIO
import java.io.File

// The (D) route and the star route of paper 2 (Luks' method over piece groups / star groups), on a SeriesSolver.

/**
 * SERIES_LUKS=1 (Luks integration L3 step 2, 2026-10-10): when the series solver stops (a STOP_* status), compute
 * Aut(G, baseline) by the Luks pipeline [luksAutOf] on the same graph and the same baseline colouring (its 1-WL
 * refinement gives the invariant cut). Success: status EXACT, order, verified generators and orbits from Luks, the
 * series stop kept in stop_detail; failure: the series result unchanged, the Luks reason prepended to stop_detail.
 * LUKS_PIECE_S: solver deadline per piece representative / quotient (default 600).
 */
internal fun SeriesSolver.luksFallback(g: Graph, baseline: Array<Content>, r: ParityResult, say: (String) -> Unit): ParityResult {
    val tl = System.currentTimeMillis()
    val seed = LongArray(g.n) { sha64(baseline[it].serialize()) }
    val deadline = (System.getenv("LUKS_PIECE_S")?.toLongOrNull() ?: 600) * 1000
    // SERIES_LUKS_PLAIN=1 (2026-10-18, Xeon G2): first Luks from the uniform colouring, as luksFullAut does. A finer seed
    // (PI) can make the piece cut worse (S3-rc12: 2 pieces and 123 s against 12 pieces and 2 s; rc64 timed out against
    // 24 s). Sound: if every generator of Aut(G) preserves the baseline, Aut(G) = Aut(G, baseline); otherwise the
    // baseline seed is used as before. Default off: bit-identical.
    var plain: Pair<PermGroup?, String>? = null
    if (System.getenv("SERIES_LUKS_PLAIN") == "1") {
        val pl = try { luksAutOf(g, LongArray(g.n) { 0x1234567L }, deadline) { say("   luks (plain): $it") } }
            catch (e: Throwable) { System.gc(); null to "luks (plain) failed: ${e.javaClass.simpleName} ${e.message ?: ""}".trim() }
        val pg = pl.first
        if (pg != null && pg.generators.all { h -> (0 until g.n).all { baseline[h[it]] == baseline[it] } }) plain = pl
        else say("   luks (plain): ${if (pg == null) pl.second else "a generator moves the baseline colouring"}; Luks on the baseline seed")
    }
    var (aut, detail) = plain ?: try { luksAutOf(g, seed, deadline) { say("   luks: $it") } }
        catch (e: Throwable) { System.gc(); null to "luks failed: ${e.javaClass.simpleName} ${e.message ?: ""}".trim() }
    // SERIES_STAR=1 (FALLBACK_SPEC F2a, 2026-10-12): next in the fallback order, the star route D_d
    if (aut == null && System.getenv("SERIES_STAR") == "1") {
        val (sa, sd) = try { luksStarAutOf(g, seed, deadline) { say("   star: $it") } }
            catch (e: Throwable) { System.gc(); null to "star failed: ${e.javaClass.simpleName} ${e.message ?: ""}".trim() }
        if (sa != null) { aut = sa; detail = sd } else detail = "$detail | $sd"
    }
    // SERIES_MUZ=1 (2026-10-24, paper 4 Theorem M): the affine-fibre route for Muzychuk-CFI graphs, detected from the
    // graph alone; "not applicable" on any other graph. It returns Aut(G); every invariant baseline colouring is
    // preserved by Aut(G), and the check below verifies it anyway.
    if (aut == null && System.getenv("SERIES_MUZ") == "1") {
        val (ma, md) = try { MuzychukRoute.autOf(g, deadline) { say("   muzychuk: $it") } }
            catch (e: Throwable) { System.gc(); null to "muzychuk failed: ${e.javaClass.simpleName} ${e.message ?: ""}".trim() }
        if (ma != null) { aut = ma; detail = md } else detail = "$detail | $md"
    }
    val secs = (System.currentTimeMillis() - tl) / 1000.0
    if (aut == null) { r.stopDetail = "$detail (${secs}s) | ${r.stopDetail}"; r.seconds += secs; return r }
    // the generators preserve G's edges and the baseline: verify before reporting EXACT
    val gens = aut.generators
    for (h in gens) {
        check((0 until g.n).all { u -> g.adj[u].all { x -> java.util.Arrays.binarySearch(g.adj[h[u]], h[x]) >= 0 } }) { "luks: a generator is not an automorphism" }
        check((0 until g.n).all { baseline[h[it]] == baseline[it] }) { "luks: a generator does not preserve the baseline colouring" }
    }
    val orb = Perms.orbits(g.n, gens)
    val prev = "${r.status}${if (r.stopDetail.isNotBlank()) ": " + r.stopDetail else ""}"
    r.status = "EXACT"; r.autOrder = aut.order.toDouble(); r.autStr = "%.6g".format(r.autOrder)
    r.generators = gens; r.orbits = orb.toSet().size; r.orbitOf = orb; r.orbitsOriginal = r.orbits
    r.stopDetail = "$detail; |Aut| = ${aut.order} (after series $prev)"; r.seconds += secs
    say("-> EXACT by Luks (${secs}s): |Aut| = ${aut.order}")
    return r
}

/**
 * The invariant cut of L1/L3 (Luks integration, 2026-10-10): hash-1-WL refinement of [seed] (default uniform = the
 * canonical 1-WL colouring); edges grouped by unordered
 * colour pair; the cut = the edge class whose removal leaves >= 2 components with the largest smallest component.
 * Returns (colouring, cut edges, components of G - cut) or null if no edge class disconnects G.
 */
internal fun SeriesSolver.invariantCut(g: Graph, seed: LongArray = LongArray(g.n) { 0x1234567L }): Triple<LongArray, List<IntArray>, List<IntArray>>? {
    val col = hashWlRounds(g, seed, hashWlStableRound(g, seed, g.n + 2))
    val edgeClasses = HashMap<Pair<Long, Long>, MutableList<IntArray>>()
    for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) {
        val k = if (col[u] <= col[w]) col[u] to col[w] else col[w] to col[u]
        edgeClasses.getOrPut(k) { mutableListOf() }.add(intArrayOf(u, w))
    }
    fun components(removed: Set<Long>): List<IntArray> {
        val seen = BooleanArray(g.n); val comps = ArrayList<IntArray>()
        for (s in 0 until g.n) if (!seen[s]) {
            val c = ArrayList<Int>(); val st = ArrayDeque(listOf(s)); seen[s] = true
            while (st.isNotEmpty()) { val u = st.removeLast(); c.add(u)
                for (w in g.adj[u]) if (!seen[w] && (minOf(u, w).toLong() * g.n + maxOf(u, w)) !in removed) { seen[w] = true; st.add(w) } }
            comps.add(c.sorted().toIntArray())
        }
        return comps
    }
    var best: Pair<Long, Long>? = null; var bestMin = -1; var bestComps: List<IntArray> = emptyList()
    // the cut must split an existing component (2026-10-12): on a disconnected G (e.g. the disjoint union of two pieces
    // in the recursive isomorphism test) a class whose removal leaves the components unchanged gives back the same
    // pieces -- the recursion would ask the same question again. Connected G: same as before (base = 1).
    val base = components(emptySet()).size
    for (k in edgeClasses.keys.sortedWith(compareBy({ it.first }, { it.second }))) {
        val rem = edgeClasses.getValue(k).map { minOf(it[0], it[1]).toLong() * g.n + maxOf(it[0], it[1]) }.toHashSet()
        val comps = components(rem); if (comps.size < 2 || comps.size <= base) continue
        val mn = comps.minOf { it.size }
        if (mn > bestMin) { bestMin = mn; best = k; bestComps = comps }
    }
    return best?.let { Triple(col, edgeClasses.getValue(it), bestComps) }
}

/**
 * An isomorphism between two coloured pieces, by individualisation-refinement on their disjoint union [u] (piece a =
 * local 0..s-1, piece b = s..2s-1, colours [seed0]): individualise the lowest vertex of the smallest non-singleton
 * cell on the a side together with a candidate of the same cell on the b side (same new colour), refine (hash 1-WL on
 * [u]), prune when some colour is not split evenly between the sides; at a leaf (discrete on each side) verify the
 * bijection. The refinement is equivariant, so the branch following a true isomorphism always survives: complete.
 * Returns phi (a-local -> b-local) or null if the pieces are not isomorphic.
 */
internal fun SeriesSolver.pieceIso(u: Graph, s: Int, seed0: LongArray, maxNodes: Long = 2_000_000): IntArray? {
    var nodes = 0L
    fun refine(seed: LongArray) = hashWlRounds(u, seed, hashWlStableRound(u, seed, u.n + 2))
    fun balanced(c: LongArray): Boolean {
        val cnt = HashMap<Long, Int>(); for (v in 0 until s) cnt.merge(c[v], 1, Int::plus)
        for (v in s until 2 * s) { val x = cnt[c[v]] ?: return false; if (x == 1) cnt.remove(c[v]) else cnt[c[v]] = x - 1 }
        return cnt.isEmpty()
    }
    fun dfs(seed: LongArray, depth: Int): IntArray? {
        if (++nodes > maxNodes) throw StopReason("STOP_ISO_NODES", "piece isomorphism search: more than $maxNodes nodes")
        val c = refine(seed)
        if (!balanced(c)) return null
        val byCol = HashMap<Long, MutableList<Int>>(); for (v in 0 until s) byCol.getOrPut(c[v]) { mutableListOf() }.add(v)
        val cell = byCol.values.filter { it.size > 1 }.minWithOrNull(compareBy({ it.size }, { it.min() }))
        if (cell == null) {
            val where = HashMap<Long, Int>(); for (v in s until 2 * s) where[c[v]] = v - s
            val phi = IntArray(s) { where.getValue(c[it]) }
            val ok = (0 until s).all { x -> seed0[x] == seed0[s + phi[x]] && u.adj[x].size == u.adj[s + phi[x]].size &&
                u.adj[x].all { y -> java.util.Arrays.binarySearch(u.adj[s + phi[x]], s + phi[y]) >= 0 } }
            return if (ok) phi else null
        }
        val b = cell.min(); val mark = mix64(0x15E0000L + depth)
        for (cand in s until 2 * s) if (c[cand] == c[b]) {
            val sd = c.copyOf(); sd[b] = mix64(sd[b] xor mark); sd[cand] = mix64(sd[cand] xor mark)
            dfs(sd, depth + 1)?.let { return it }
        }
        return null
    }
    return dfs(seed0, 0)
}

/**
 * Phase L3 (2026-10-10): full Aut(G, [seed]-refined colouring) by the Luks pipeline, no Traces in the computation.
 *  1. invariant cut ([invariantCut]) -> pieces; isomorphism types by [pieceIso] against one representative per type
 *     (phi_i: rep -> piece i); Aut(rep) by our series solver (parityAutFull) ONCE per type, generators transported
 *     to every piece of the type: P = product of the piece groups.
 *  2. quotient graph: pieces coloured by type, one subdivision vertex per adjacent piece pair coloured by the number of
 *     cut edges; Q = Aut(quotient) by our solver. Lift of pi in Q: piece i -> piece pi(i) by phi_pi(i) o phi_i^-1.
 *     A = <P, lifts>, |A| = |Q| |P| exactly (the lifts act as the identity in local coordinates, so the kernel of
 *     A -> Q is P). Every automorphism of (G, colouring) preserves the cut and induces an element of Q: Aut <= A.
 *  3. Aut(G, colouring) = Stab_A(cut): Luks's coset step over the cosets P tau (lifts tau), each a piece-preserving
 *     iso problem E -> E^(tau^-1) by LuksIso.edgeSetIso, with exact coset pruning (see below).
 * Returns (Aut, detail) or (null, reason).
 */
/**
 * Recursion inside the pieces (Christos, 2026-10-12: "recurse with our algorithm inside the pieces"). Aut(g, col):
 * the series solver first; if it stops, our (D) route ([luksAutOf], whose own pieces recurse here) and then the star
 * route, up to depth LUKS_RECURSE_DEPTH (default 3). null = not solved (never a wrong group).
 */
internal fun SeriesSolver.autRec(g: Graph, col: LongArray, deadline: Long, depth: Int, log: (String) -> Unit = {}): PermGroup? {
    val res = parityAutFull(g, Array(g.n) { Content.Num(col[it]) as Content }, deadlineMs = deadline)
    if (res.status == "EXACT" && res.generators != null) {
        val red = PermGroup.reduceGenerators(g.n, res.generators!!)
        return if (red.isEmpty()) PermGroup.of(g.n, emptyList()) else PermGroup.of(g.n, red)
    }
    if (res.status.startsWith("STOP_BASE_TOO_LONG") && dialysis.util.Flags.on("GIANT_SYMBOLIC")) {
        val (ga, gw) = giantAwareAut(g, col, deadline, res.stopDetail, log)
        if (ga != null) return ga
        log("  ${"  ".repeat(depth)}symbolic giant on n=${g.n} failed: ${gw.take(200)}")
    }
    if (depth >= (System.getenv("LUKS_RECURSE_DEPTH")?.toIntOrNull() ?: 3)) return null
    log("  ${"  ".repeat(depth)}recurse (depth ${depth + 1}) on n=${g.n}: series ${res.status}")
    val (a, why) = try { luksAutOf(g, col, deadline, rec = depth + 1, log = log) } catch (e: Throwable) { null to "${e.javaClass.simpleName}" }
    if (a != null) return a
    log("  ${"  ".repeat(depth)}(D) on n=${g.n} failed: ${why.take(120)}")
    return try { luksStarAutOf(g, col, deadline, rec = depth + 1, log = log).first } catch (e: Throwable) { null }
}

/** Isomorphism of two coloured pieces (union [uni], a = 0..s-1, b = s..2s-1, no edges between them): the capped IR search
 *  first; if it gives up, Aut of the disjoint union by the recursion -- a and b are isomorphic iff some automorphism
 *  swaps the two components (they are blocks of Aut), and a generator doing so restricts to the isomorphism. (An apex
 *  vertex joining the sides was tried first and is wrong: its edges become the invariant cut and the recursion asks the
 *  same question again.) Returns the map (a-local -> b-local) or null if not isomorphic; throws if undecided. */
internal fun SeriesSolver.isoRec(uni: Graph, s: Int, seed: LongArray, deadline: Long, depth: Int, log: (String) -> Unit): IntArray? {
    try { return pieceIso(uni, s, seed, System.getenv("ISO_IR_NODES")?.toLongOrNull() ?: 200_000L) } catch (e: StopReason) { }
    val a = autRec(uni, seed, deadline, depth, log) ?: throw StopReason("STOP_ISO_UNDECIDED", "piece isomorphism not decided by the recursion")
    val sw = a.generators.firstOrNull { it[0] >= s } ?: return null
    return IntArray(s) { sw[it] - s }
}

internal fun SeriesSolver.luksAutOf(g: Graph, seed: LongArray, deadline: Long,
                       rec: Int = if (System.getenv("LUKS_RECURSE") == "1") 0 else -1, cutSeed: LongArray? = null,
                       log: (String) -> Unit = {}): Pair<PermGroup?, String> {
    val t0 = System.currentTimeMillis()
    fun el() = "${(System.currentTimeMillis() - t0) / 1000.0}s"
    // cutSeed (2026-11-12, chain level solves): take the cut from a COARSER Aut-invariant colouring (the chain's input
    // colouring chi), so it is invariant under the whole Aut(G, chi) and hence under every stabiliser; [seed] (the refined
    // colouring of the prefix, which refines chi) then only colours the pieces. Without it, the individualised prefix
    // makes finer edge classes and the "largest smallest component" rule picks a different, useless cut.
    val (col, cut, comps) = if (cutSeed == null) (invariantCut(g, seed) ?: return null to "no edge class disconnects G")
        else { val (_, cu, co) = invariantCut(g, cutSeed) ?: return null to "no edge class disconnects G (cut seed)"
               Triple(hashWlRounds(g, seed, hashWlStableRound(g, seed, g.n + 2)), cu, co) }
    val k = comps.size
    val pieceOf = IntArray(g.n); for ((i, c) in comps.withIndex()) for (v in c) pieceOf[v] = i
    // 1. types and isomorphisms
    fun key(c: IntArray): String { val (sub, _) = g.induced(c); return "${c.size}|${sub.m}|${c.map { col[it] }.sorted().hashCode()}" }
    val reps = ArrayList<Int>(); val typeOf = IntArray(k) { -1 }; val phi = arrayOfNulls<IntArray>(k)
    val keyOf = comps.map { key(it) }
    var isoNodesStop = false
    for (i in 0 until k) {
        for ((t, r) in reps.withIndex()) {
            if (keyOf[r] != keyOf[i]) continue
            val (uni0, _) = g.induced(comps[r] + comps[i]); val sr = comps[r].size
            val uni = Graph(uni0.n, Array(uni0.n) { v -> uni0.adj[v].filter { (it < sr) == (v < sr) }.toIntArray() }, uni0.names)   // no cut edges between the two
            val useed = LongArray(uni.n) { col[(comps[r] + comps[i])[it]] }
            val m = if (rec >= 0) { try { isoRec(uni, comps[r].size, useed, deadline, rec, log) } catch (e: StopReason) { return null to "piece isomorphism undecided (recursion)" } }
                    else try { pieceIso(uni, comps[r].size, useed) } catch (e: StopReason) {
                        // soundness (2026-10-12, paper-4 review): an UNDECIDED isomorphism must not type the pieces apart -- if
                        // they were isomorphic, the quotient would lose the swaps and |Aut| would come out too small. Fail instead
                        // (LUKS_RECURSE=1 decides it by the recursion).
                        isoNodesStop = true; return null to "piece isomorphism undecided (IR node cap); use LUKS_RECURSE=1" }
            if (m != null) { typeOf[i] = t; phi[i] = IntArray(m.size) { comps[i][m[it]] }; break }
        }
        if (typeOf[i] < 0) { typeOf[i] = reps.size; reps.add(i); phi[i] = comps[i] }
    }
    log("n=${g.n}: cut ${cut.size} edges, $k pieces, ${reps.size} isomorphism types${if (isoNodesStop) " (WARNING: an iso search hit its node cap)" else ""} ${el()}")
    // Aut(rep) once per type
    val repGens = ArrayList<List<IntArray>>(); var pOrder = java.math.BigInteger.ONE
    val repOrder = ArrayList<java.math.BigInteger>()
    for (r in reps) {
        val c = comps[r]
        if (c.size == 1) { repGens.add(emptyList()); repOrder.add(java.math.BigInteger.ONE); continue }
        val (sub, _) = g.induced(c)
        if (rec >= 0) {
            val ag = autRec(sub, LongArray(sub.n) { col[c[it]] }, deadline, rec, log) ?: return null to "piece type of size ${c.size} not solved (recursion depth $rec)"
            repGens.add(ag.generators); repOrder.add(ag.order); continue
        }
        val res = pieceAut(sub, Array(sub.n) { Content.Num(col[c[it]]) as Content }, deadline)
        if ((res.status != "EXACT" && res.status != "EXACT_IR") || res.generators == null) { return null to "piece type of size ${c.size} not solved (${res.status} ${res.stopDetail})" }
        val red = PermGroup.reduceGenerators(sub.n, res.generators!!)
        repGens.add(red); repOrder.add(PermGroup.of(sub.n, red).order)
    }
    val pGens = ArrayList<IntArray>()
    for (i in 0 until k) {
        val f = phi[i]!!; pOrder = pOrder.multiply(repOrder[typeOf[i]])
        for (h in repGens[typeOf[i]]) { val q = IntArray(g.n) { it }; for (x in f.indices) q[f[x]] = f[h[x]]; pGens.add(q) }
    }
    log("  |Aut(rep)| per type = $repOrder; |P| = $pOrder ${el()}")
    // 2. quotient
    val mult = HashMap<Long, Int>()
    for (e in cut) { val a = pieceOf[e[0]]; val b = pieceOf[e[1]]; mult.merge(minOf(a, b).toLong() * k + maxOf(a, b), 1, Int::plus) }
    val pairs = mult.keys.sorted(); val qn = k + pairs.size
    val qadj = Array(qn) { ArrayList<Int>() }
    for ((j, kk) in pairs.withIndex()) { val a = (kk / k).toInt(); val b = (kk % k).toInt(); for (x in setOf(a, b)) { qadj[x].add(k + j); qadj[k + j].add(x) } }
    val quot = Graph(qn, Array(qn) { qadj[it].sorted().toIntArray() }, Array(qn) { "q$it" })
    // glue types (2026-10-11, glue-coded wired book): the cut edges between pieces i and j in REPRESENTATIVE coordinates
    // (phi_i^-1, phi_j^-1), canonised under Aut(rep_i) x Aut(rep_j) restricted to the ports. Any automorphism of G maps
    // pieces to pieces and acts in rep coordinates by rep automorphisms, so it preserves glue types: the refined
    // quotient is still a valid ambient. Brute force over the restricted groups, guarded by GLUE_MAX (default 2e5).
    val glueKey = HashMap<Long, String>()
    if (System.getenv("LUKS_GLUE") != "0") run {
        val loc = IntArray(g.n) { -1 }; for (i in 0 until k) { val fi = phi[i]!!; for (x in fi.indices) loc[fi[x]] = x }
        val portsOf = HashMap<Int, java.util.TreeSet<Int>>()
        for (e in cut) for (v in e) portsOf.getOrPut(typeOf[pieceOf[v]]) { java.util.TreeSet() }.add(loc[v])
        val restricted = HashMap<Int, List<IntArray>>()
        for ((t, ps) in portsOf) {
            val pl = ps.toIntArray(); val idx = HashMap<Int, Int>(); pl.forEachIndexed { i, x -> idx[x] = i }
            val gens = repGens[t].map { h -> IntArray(pl.size) { i -> idx[h[pl[i]]] ?: -1 } }
            if (gens.any { r -> r.any { it < 0 } }) { restricted.clear(); return@run }   // ports not invariant: skip
            val seen = LinkedHashMap<List<Int>, IntArray>(); val id = IntArray(pl.size) { it }; seen[id.toList()] = id
            val q = ArrayDeque(listOf(id))
            while (q.isNotEmpty() && seen.size <= 2000) { val x = q.removeFirst(); for (h in gens) { val y = IntArray(pl.size) { h[x[it]] }; if (seen.putIfAbsent(y.toList(), y) == null) q.add(y) } }
            if (seen.size > 2000) { restricted.clear(); return@run }
            // restricted permutations as maps on rep-local indices (only the port entries are used)
            restricted[t] = seen.values.map { r -> val mm = IntArray(pl.last() + 1) { -1 }; pl.forEachIndexed { i, x -> mm[x] = pl[r[i]] }; mm }
        }
        val maxPairs = System.getenv("GLUE_MAX")?.toLongOrNull() ?: 200_000L
        val byPair = HashMap<Long, MutableList<IntArray>>()
        for (e in cut) { val a = pieceOf[e[0]]; val b = pieceOf[e[1]]; val (u, w) = if (a <= b) e[0] to e[1] else e[1] to e[0]
            byPair.getOrPut(minOf(a, b).toLong() * k + maxOf(a, b)) { mutableListOf() }.add(intArrayOf(loc[u], loc[w])) }
        // soundness (2026-10-22, paper-4 audit): keys go into a local map and are published only when EVERY pair got one
        // (an abort half-way used to leave some pairs keyed and others not, separating equivalent pairs), and for
        // pieces of different types the key is read in the order (smaller type, larger type), not by piece number
        // (an automorphism can reverse the piece order of two pairs; the numbering-dependent key then split them).
        val keys = HashMap<Long, String>()
        for ((kk, ms) in byPair) {
            val a = (kk / k).toInt(); val b = (kk % k).toInt(); val ra = restricted[typeOf[a]] ?: return@run; val rb = restricted[typeOf[b]] ?: return@run
            if (ra.size.toLong() * rb.size > maxPairs) return@run
            fun canon(m: List<IntArray>, r1: List<IntArray>, r2: List<IntArray>): String {
                var best: String? = null
                for (x in r1) for (y in r2) { val sKey = m.map { (x[it[0]].toLong() shl 20) or y[it[1]].toLong() }.sorted().joinToString(","); if (best == null || sKey < best) best = sKey }
                return best!!
            }
            val swapped = ms.map { intArrayOf(it[1], it[0]) }
            val key = when {
                typeOf[a] == typeOf[b] -> minOf(canon(ms, ra, rb), canon(swapped, rb, ra))
                typeOf[a] < typeOf[b] -> canon(ms, ra, rb)
                else -> canon(swapped, rb, ra)
            }
            keys[kk] = key
        }
        glueKey.putAll(keys)
        log("  glue types: ${glueKey.values.toSet().size} distinct over ${glueKey.size} adjacent piece pairs")
    }
    val glueId = glueKey.values.toSortedSet().withIndex().associate { (i, v) -> v to i.toLong() }
    val qcol = Array(qn) { i -> Content.Num(if (i < k) typeOf[i].toLong() else -1L - mult.getValue(pairs[i - k]) - 1_000_000L * (glueKey[pairs[i - k]]?.let { glueId.getValue(it) + 1 } ?: 0L)) as Content }
    val qr = parityAutFull(quot, qcol, deadlineMs = deadline)
    val qGens0: List<IntArray> = if (qr.status == "EXACT" && qr.generators != null) qr.generators!!
        else if (rec >= 0) (autRec(quot, LongArray(qn) { (qcol[it] as Content.Num).v }, deadline, rec, log)?.generators ?: return null to "quotient not solved (recursion)")
        else return null to "quotient not solved (${qr.status} ${qr.stopDetail})"
    val qGens = qGens0.map { it.copyOf(k) }.filter { !Perms.isId(it) }
    val qOrder = if (qGens.isEmpty()) java.math.BigInteger.ONE else PermGroup.of(k, qGens).order
    val lifts = qGens.map { pi -> val q = IntArray(g.n); for (i in 0 until k) { val fi = phi[i]!!; val fj = phi[pi[i]]!!; for (x in fi.indices) q[fi[x]] = fj[x] }; q }
    val pGroup = PermGroup.ofOrder(g.n, pGens, pOrder)
    log("  |Q| = $qOrder; |A| = |Q| |P| ${el()}")
    // 3. Luks, branching over Q (Luks's coset step at the top): for pi in Q with lift tau, the part of P tau that
    //    preserves the cut is rho tau for rho in P mapping E to E^(tau^-1) (edgeSetIso); Aut = <Stab_P(E), rho_i tau_i>
    val wcache = HashMap<List<Int>, dialysis.group.WindowChain>()   // P restricted to U: once for all tests (memory, 2026-10-12)
    // Shortcut (2026-10-11, wired books): the pi whose coset contains an automorphism form a subgroup I <= Q. Test the
    // generators of Q first: if every generator lifts, I = Q after |gens Q| tests and no element of Q is listed (Q may be a
    // giant, e.g. S_6 x S_6 = 518,400 on the wired book with 12 pages).
    run {
        val ext = ArrayList<IntArray>(); var stabG0: List<IntArray> = emptyList(); var stabO0 = java.math.BigInteger.ONE; var allLift = true; var calls0 = 0L; var mb0 = 0L
        var gi0 = 0L; var gd0 = 0; var qd0 = 0
        // wcache: P restricted to U, once for all tests of both phases (declared below the run block)
        val tests0 = listOf(Perms.id(k) to Perms.id(g.n)) + qGens.indices.map { qGens[it] to lifts[it] }
        for ((idx, pt) in tests0.withIndex()) {
            val tau = pt.second; val ti = Perms.inv(tau)
            val (c, l) = dialysis.group.LuksIso.edgeSetIso(pGroup, cut, cut.map { intArrayOf(ti[it[0]], ti[it[1]]) }, windowCache = wcache, needGroup = false) { msg -> if (idx == 0) log("    [${el()}] $msg") }
            calls0 += l.calls; mb0 = maxOf(mb0, l.maxBranch); gi0 += l.giants; gd0 = maxOf(gd0, l.giantMaxDegree); qd0 = maxOf(qd0, l.maxQuotientDegree)
            if (idx == 0) { stabG0 = c!!.lazyGens!!; stabO0 = c.lazyOrder!! } else if (c == null) { allLift = false; break } else ext.add(Perms.mul(c.rep, tau))
        }
        if (allLift) {
            val aut = PermGroup.ofOrder(g.n, stabG0 + ext, stabO0.multiply(qOrder))
            log("|Aut(G)| = ${aut.order} (|Stab_P(E)| = ${stabO0}, every generator of Q lifts: image = Q of order $qOrder; ${tests0.size} iso tests) calls=$calls0 maxBranch=$mb0 (${el()})")
            log("GIANTS giants=$gi0 maxGiantDeg=$gd0 maxQuotDeg=$qd0")
            return aut to "luks: $k pieces, ${reps.size} types, |Q| = $qOrder (all generators lift), ${tests0.size} iso tests, ${el()}"
        }
        log("a generator of Q does not lift -> coset enumeration")
    }
    // (G) cap (2026-10-11, two-graph book): a giant quotient whose generators do not lift and whose image needs a long coset
    // enumeration is handed to the chain (it resolves such global constraints by individualisation, A_1 there).
    val glueCap = System.getenv("LUKS_GLUE_MAX_TESTS")?.toIntOrNull() ?: 200
    if (qOrder > java.math.BigInteger.valueOf(100_000L)) return null to "glue: |Q| = $qOrder too large to enumerate and its generators do not all lift: hand the level to the chain"
    val words = LinkedHashMap<List<Int>, IntArray>(); words[List(k) { it }] = Perms.id(g.n)
    val queue = ArrayDeque<Pair<IntArray, IntArray>>(); queue.add(Perms.id(k) to Perms.id(g.n))
    while (queue.isNotEmpty()) {
        val (pi, tau) = queue.removeFirst()
        for ((gi, qg) in qGens.withIndex()) { val pi2 = Perms.mul(pi, qg); val kk = pi2.toList(); if (kk !in words) { val t2 = Perms.mul(tau, lifts[gi]); words[kk] = t2; queue.add(pi2 to t2) } }
        check(words.size <= 100_000) { "quotient group too large to enumerate" }
    }
    // Exact coset pruning: the pi whose coset P tau contains an automorphism form a subgroup I <= Q (the image of
    // Aut). J = <non-empty pi found> <= I. pi in J: already generated, skip. pi in J e for a known empty e: empty
    // (j e in I would give e in I), skip. Every pi of I is in J or tested, so finally J = I and |Aut| = |Stab| |J|.
    var stabGens: List<IntArray> = emptyList(); var stabOrd = java.math.BigInteger.ONE; val extra = ArrayList<IntArray>(); var calls = 0L; var maxBranch = 0L
    var gi2 = 0L; var gd2 = 0; var qd2 = 0
    var jGens = ArrayList<IntArray>(); var jGroup: PermGroup? = null; val empties = ArrayList<IntArray>(); var tests = 0
    for ((idx, entry) in words.entries.withIndex()) {
        val pi = entry.key.toIntArray(); val tau = entry.value
        if (idx > 0) {
            val jg = jGroup
            if (jg != null && pi in jg) continue
            if (jg != null && empties.any { e -> Perms.mul(pi, Perms.inv(e)) in jg }) continue
            if (jg == null && empties.any { e -> e.contentEquals(pi) }) continue
        }
        if (tests >= glueCap) return null to "glue: coset enumeration capped at $glueCap iso tests (|Q| = $qOrder, image so far ${jGroup?.order ?: 1}): hand the level to the chain"
        tests++
        val ti = Perms.inv(tau)
        val e2 = cut.map { intArrayOf(ti[it[0]], ti[it[1]]) }
        val (c, l) = dialysis.group.LuksIso.edgeSetIso(pGroup, cut, e2, windowCache = wcache, needGroup = false) { msg -> if (idx == 0) log("    [${el()}] $msg") }
        calls += l.calls; maxBranch = maxOf(maxBranch, l.maxBranch); gi2 += l.giants; gd2 = maxOf(gd2, l.giantMaxDegree); qd2 = maxOf(qd2, l.maxQuotientDegree)
        when {
            idx == 0 -> { stabGens = c!!.lazyGens!!; stabOrd = c.lazyOrder!! }
            c != null -> { extra.add(Perms.mul(c.rep, tau)); jGens.add(pi); jGroup = PermGroup.of(k, jGens) }
            else -> empties.add(pi)
        }
    }
    val jOrder = jGroup?.order ?: java.math.BigInteger.ONE
    val aut = PermGroup.ofOrder(g.n, stabGens + extra, stabOrd.multiply(jOrder))
    log("GIANTS giants=$gi2 maxGiantDeg=$gd2 maxQuotDeg=$qd2")
    log("|Aut(G)| = ${aut.order} (|Stab_P(E)| = ${stabOrd}, image in Q of order $jOrder of ${words.size}; $tests iso tests) calls=$calls maxBranch=$maxBranch (${el()})")
    return aut to "luks: $k pieces, ${reps.size} types, |Q| = ${words.size}, |image| = $jOrder, $tests iso tests, ${el()}"
}

/**
 * Procedure D_d, stage F2a (2026-10-12, FALLBACK_SPEC.md; CLOSURE_BOUND_SPEC "Case (d) via Lemma L"): Aut(G, chi) from
 * the STAR groups of the colour classes. chi = hash-1-WL refinement of [seed]. For every non-singleton class C, star(C)
 * = G[C] plus one node per distinct trace N(y) cap C (y in another class D; empty and all-of-C traces dropped), the node
 * coloured by D. Every automorphism of (G, chi) restricts on C to an automorphism of star(C) (Fact A), and an
 * automorphism of star(C) is determined by its action on C (distinct traces), so
 *   Aut(G, chi) = Stab_P(E(G)),  P = prod_C S(C),  S(C) = Aut(star(C)) restricted to C
 * -- one LuksIso.edgeSetIso call. star(C) is solved by the series solver (parityAutFull), exactly as the pieces in
 * [luksAutOf]. Precondition of the bound (majority dichotomy): no class larger than n/2 (else the star of that class
 * is G-sized and the chain should take a (M) step instead); returns (null, reason) then.
 */
internal fun SeriesSolver.luksStarAutOf(g: Graph, seed: LongArray, deadline: Long,
                           rec: Int = if (System.getenv("LUKS_RECURSE") == "1") 0 else -1, log: (String) -> Unit = {}): Pair<PermGroup?, String> {
    val t0 = System.currentTimeMillis()
    fun el() = "${(System.currentTimeMillis() - t0) / 1000.0}s"
    val col = hashWlRounds(g, seed, hashWlStableRound(g, seed, g.n + 2))
    val classOf = HashMap<Long, MutableList<Int>>(); for (v in 0 until g.n) classOf.getOrPut(col[v]) { mutableListOf() }.add(v)
    var classes = classOf.entries.sortedBy { it.key }.map { it.value.toIntArray() }
    // STAR_UNION_VERTEX=w (2026-11-22, A4 alignment test): merge the class of w into the class of STAR_ONLY_VERTEX; the
    // star of the union keeps the two original classes as distinct colours. Diagnostic only.
    val origCid = IntArray(g.n); for ((i, c) in classes.withIndex()) for (v in c) origCid[v] = i
    val unionW = System.getenv("STAR_UNION_VERTEX")?.toIntOrNull()
    val unionV = System.getenv("STAR_ONLY_VERTEX")?.toIntOrNull()
    var unionSecond: Set<Int> = emptySet()
    if (unionW != null && unionV != null && origCid[unionW] != origCid[unionV]) {
        val a = origCid[unionV]; val b = origCid[unionW]; unionSecond = classes[b].toHashSet()
        classes = classes.mapIndexedNotNull { i, c -> when (i) { a -> c + classes[b]; b -> null; else -> c } }
    }
    val largest = classes.maxOf { it.size }
    if (classes.size < 2) return null to "one colour class: star = G"
    if (2 * largest > g.n && System.getenv("STAR_IGNORE_MAJORITY") != "1") return null to "majority class (${largest} of ${g.n}): (M) step, not D_d"
    val cid = IntArray(g.n); for ((i, c) in classes.withIndex()) for (v in c) cid[v] = i
    log("n=${g.n}: ${classes.size} classes, largest $largest ${el()}")
    val pGens = ArrayList<IntArray>(); var pOrder = java.math.BigInteger.ONE; var ballDone = false
    val pFactors = ArrayList<Pair<PermGroup, IntArray>>()   // (S(C) on C, C) per class, for the direct product P
    // STAR_CLASSIFY_ONLY=1 (2026-11-21, attack A1): classify the giants of each ambient S(C) on C by the group-only Luks
    // descent (LuksIso.classifyDescent) and stop before the Luks step. Aut(G, chi) from Traces (oracle) decides genuine
    // for the kernel-depth-0 giants. Lines "CLASSONLY ..." and one "CLASSONLY SUMMARY ...".
    val classifyOnly = System.getenv("STAR_CLASSIFY_ONLY") == "1"
    val coM1 = System.getenv("LUKS_GIANT_M1")?.toIntOrNull() ?: 0
    // lazy: Traces on the whole graph hung for > 1 h on hub m96 (n = 3841); it is needed only for NON-split giants
    val coAut: List<IntArray> by lazy {
        traces.generators(g, (0 until g.n).groupBy { col[it] }.toSortedMap().values.map { it.toIntArray() }).filter { !Perms.isId(it) } }
    val coStats = IntArray(6)   // giants, split, genuine, looseNonSplit>m1 (orig viol), revised viol, max degree
    var coMaxLNS = 0
    fun classifyClass(ci: Int, c: IntArray, red: List<IntArray>, grp0: PermGroup? = null) {
        if (!classifyOnly || red.isEmpty()) return
        val grp = grp0 ?: PermGroup.of(c.size, red)
        dialysis.group.LuksIso().classifyDescent(grp, c) { kd, gc, blocks, _ ->
            // Cameron windows (A4) report the Johnson degree u as deg=, not the window size
            val nb = Regex("deg=(\\d+)").find(gc)?.groupValues?.get(1)?.toInt() ?: blocks.size
            // STAR_GENUINE=skip (2026-11-22, attack A5): no whole-graph Traces call (it hangs on mixed twisted CFI copies);
            // "unchecked" counts as loose in VIOL, so looseness must then be proved separately for the instance
            val genuine = if (kd > 0) "?" else if (gc.contains("split=true")) "n/a" else if (System.getenv("STAR_GENUINE") == "skip" || gc.contains("cameron=true")) "unchecked" else {
                val bOf = HashMap<Int, Int>(); blocks.forEachIndexed { i, b -> for (v in b) bOf[v] = i }
                val img = coAut.mapNotNull { h -> val q = IntArray(nb) { i -> bOf[h[blocks[i][0]]] ?: -1 }; if (q.any { it < 0 }) null else q }
                    .filter { !Perms.isId(it) }
                var half = java.math.BigInteger.ONE; for (i in 3..nb) half = half.multiply(java.math.BigInteger.valueOf(i.toLong()))
                if (img.isNotEmpty() && PermGroup.of(nb, img).order >= half) "genuine" else "loose" }
            val split = gc.contains("split=true")
            val covered = gc.contains("inducedEqKd=true") && (gc.contains("diag=true") || gc.contains("Kab=true"))
            coStats[0]++; if (split) coStats[1]++; if (genuine == "genuine") coStats[2]++
            val viol = !split && genuine != "genuine" && nb > coM1
            if (viol) { coStats[3]++; if (!covered) coStats[4]++ }
            if (!split && genuine != "genuine") coMaxLNS = maxOf(coMaxLNS, nb)
            coStats[5] = maxOf(coStats[5], nb)
            log("CLASSONLY class $ci |C|=${c.size} kdepth=$kd $gc $genuine${if (viol) " VIOL(D_G*)" + (if (covered) " covered" else " REVISED") else ""}")
        }
    }
    // STAR_ONLY_VERTEX=v (2026-11-22, attack A5): classify only the class containing vertex v (0-based)
    val onlyV = System.getenv("STAR_ONLY_VERTEX")?.toIntOrNull()
    for ((ci, c) in classes.withIndex()) {
        if (c.size == 1) continue
        if (onlyV != null && cid[onlyV] != ci) continue
        if (System.getenv("STAR_LOG_START") == "1") log("  class $ci: start |C| = ${c.size} ${el()}")
        val loc = HashMap<Int, Int>(c.size * 2); c.forEachIndexed { i, v -> loc[v] = i }
        // traces keyed by (source class, sorted local set): one node each
        val traces = LinkedHashMap<Pair<Int, List<Int>>, Int>()
        // only neighbours of C have a nonempty trace; ascending order keeps the node numbering of the full scan
        // (2026-11-25: the scan over all n vertices per class was most of hj3-u30's class loop, 8148 classes x 18,300)
        val nbrs = java.util.TreeSet<Int>(); for (v in c) for (w in g.adj[v]) if (cid[w] != ci) nbrs.add(w)
        for (y in nbrs) {
            val h = g.adj[y].toList().mapNotNull { loc[it] }.sorted()
            if (h.isEmpty() || h.size == c.size) continue
            traces.putIfAbsent(cid[y] to h, c.size + traces.size)
        }
        val sn = c.size + traces.size
        val sadj = Array(sn) { ArrayList<Int>() }
        for (v in c) for (w in g.adj[v]) { val lw = loc[w] ?: continue; sadj[loc.getValue(v)].add(lw) }
        for ((key, node) in traces) for (x in key.second) { sadj[x].add(node); sadj[node].add(x) }
        val star = Graph(sn, Array(sn) { sadj[it].distinct().sorted().toIntArray() }, Array(sn) { "s$it" })
        val traceSrc = traces.keys.map { it.first.toLong() }
        val scol = LongArray(sn) { i -> if (i < c.size) (if (c[i] in unionSecond) -2L else -1L) else traceSrc[i - c.size] }
        // STAR_BALL=1 (2026-11-17, A*'s ambient rule, paper 4 v4 Sec. 10): the ball group S_r(C) for the largest
        // r <= STAR_BALL_RMAX for which (R) holds (C individualised pointwise -> refinement discrete on ball_r(C)); the
        // star group only if (R) holds for no r >= 1. Every automorphism of (G, chi) maps ball_r(C) to itself and
        // preserves chi, so S_r(C) restricted to C contains the restriction of Aut(G, chi): the Luks step stays exact.
        if (System.getenv("STAR_BALL") == "1") {
            val rMax = System.getenv("STAR_BALL_RMAX")?.toIntOrNull() ?: 4
            for (r in rMax downTo 1) {
                val inBall = HashSet<Int>(c.toList()); var fr = c.toList()
                repeat(r) { val nx = ArrayList<Int>(); for (v in fr) for (w in g.adj[v]) if (inBall.add(w)) nx.add(w); fr = nx }
                val order = c.toList() + inBall.filter { cid[it] != ci }.sorted()
                val bi = HashMap<Int, Int>(order.size * 2); order.forEachIndexed { i, v -> bi[v] = i }
                val bn = order.size
                val badj = Array<IntArray>(bn) { i -> val l = ArrayList<Int>(); for (w in g.adj[order[i]]) { val j = bi[w]; if (j != null) l.add(j) }; l.sort(); l.toIntArray() }
                val bg = Graph(bn, badj, Array(bn) { "b$it" })
                val indiv = LongArray(bn) { i -> if (i < c.size) 0x5000000L + i else col[order[i]] }
                val rc = hashWlRounds(bg, indiv, hashWlStableRound(bg, indiv, bn + 2))
                if (rc.toSet().size != bn) continue                       // (R) fails at this radius
                val bcol = LongArray(bn) { i -> col[order[i]] }
                if (System.getenv("STAR_LOG_START") == "1") log("  class $ci: ball r=$r, $bn vertices, (R) holds, solving ${el()}")
                val (bAut, bWhy) = ambientAut(bg, bcol, deadline)
                if (bAut == null) { log("  class $ci: ball r=$r not solved ($bWhy), star instead"); System.err.println("AMBIENT_FALLBACK class $ci ball r=$r not solved: star ambient used, NOT A*'s rule"); break }
                val gensC = bAut.generators.map { h -> IntArray(c.size) { h[it] } }.filter { !Perms.isId(it) }
                val fastRed = dialysis.util.Flags.value("STAR_REDUCE", "old", "known") != "old"   // 2026-11-23: one Schreier-Sims (reduceFast), not one per kept generator
                // STAR_REDUCE default "known" (2026-11-23): restriction to C is faithful ((R): C fixed pointwise -> the ball is
                // discrete), so |S_r(C)| = |Aut(ball)|, known exactly from the ambient; randomised Schreier-Sims to that order
                // is then exact. "fast" = reduceFast, "old" = reduceGenerators.
                val knownOrd = dialysis.util.Flags.value("STAR_REDUCE", "old", "known") == "known"
                val rf = if (gensC.isEmpty() || !fastRed) null else if (knownOrd) gensC to PermGroup.ofOrder(c.size, gensC, bAut.order) else PermGroup.reduceFast(c.size, gensC)
                val ord = if (gensC.isEmpty()) java.math.BigInteger.ONE else rf?.second?.order ?: PermGroup.of(c.size, PermGroup.reduceGenerators(c.size, gensC)).order
                if (gensC.isNotEmpty() && rf != null) pFactors.add(rf.second to c)
                if (gensC.isNotEmpty()) { val red = rf?.first ?: PermGroup.reduceGenerators(c.size, gensC); pOrder = pOrder.multiply(ord)
                    for (h in red) { val q = IntArray(g.n) { it }; for (i in c.indices) q[c[i]] = c[h[i]]; pGens.add(q) }
                    classifyClass(ci, c, red) }
                log("  class $ci: |C| = ${c.size}, BALL r=$r (${bn} vertices, (R) holds), |S_r(C)| = $ord ${el()}")
                ballDone = true; break
            }
            if (ballDone) { ballDone = false; continue }
        }
        if (System.getenv("STAR_LOG_START") == "1") log("  class $ci: star ambient, ${star.n} vertices (${traces.size} traces), solving ${el()}")
        var (sAut, why) = ambientAut(star, scol, deadline)
        // G-sized stars (e.g. the END class of a CFI-type graph: G[C] holds the wires, the traces are the gadgets) are
        // as hard as G for the series solver: try our (D) route (invariant cut -> pieces -> Luks) on the star instead
        if (sAut == null) {
            // the recursion depth is passed on (2026-10-22, paper-4 audit): before, the star route restarted it at 0,
            // so LUKS_RECURSE_DEPTH did not bound a recursion that went through stars
            val (d, whyD) = try { luksAutOf(star, scol, deadline, rec = rec) } catch (e: Throwable) { null to "luks: ${e.javaClass.simpleName}" }
            if (d != null) { sAut = d; log("  class $ci: star solved by the (D) route ($whyD)") } else why = "$why; (D) route: $whyD"
        }
        if (sAut == null) return null to "star of class ${ci} (|C| = ${c.size}, ${traces.size} traces) not solved ($why)"
        // restrict to C (traces follow), lift to V
        val gensC = sAut.generators.map { h -> IntArray(c.size) { h[it] } }.filter { !Perms.isId(it) }
        if (gensC.isEmpty()) continue
        // STAR_TARGET_ORDER=N (2026-11-22, attack A5 Z4 m400): our deterministic Schreier-Sims (reduceGenerators restarts it
        // per kept generator) does not finish on 1368 points. With a candidate order N: randomised Schreier-Sims to N
        // (exact lower bound |S(C)| >= N, BSGS of a subgroup of order N) plus nauty's schreier.c order as an oracle upper
        // check (log10 agreement to 1e-9 forces index 1, since N divides |S(C)|). Diagnostic only, never a timing claim.
        // STAR_TARGET_ORDER=auto: candidate 2^a * u! (or half of it) matching nauty's log10 order to 1e-9 (A4 / A5 shapes);
        // no match -> the deterministic path below
        val tgt = System.getenv("STAR_TARGET_ORDER")?.let { v -> if (v != "auto") java.math.BigInteger(v) else {
            val l10 = dialysis.cl.TracesJni().groupOrderLog10FromGenerators(c.size, gensC)
            var best: java.math.BigInteger? = null; var lf = 0.0; var f = java.math.BigInteger.ONE
            for (u in 1..c.size) { if (u > 1) { lf += Math.log10(u.toDouble()); f = f.multiply(java.math.BigInteger.valueOf(u.toLong())) }
                val a = Math.round((l10 - lf) / Math.log10(2.0)).toInt()
                if (a >= -1 && Math.abs(lf + a * Math.log10(2.0) - l10) < 1e-9) { best = if (a >= 0) f.shiftLeft(a) else f.shiftRight(1); break } }
            log("  class $ci: STAR_TARGET_ORDER=auto nauty log10=$l10 candidate=${best?.let { "2^a*u! found" } ?: "none"}")
            best } }
        val red: List<IntArray>; val grpC: PermGroup
        if (tgt != null) {
            val l10 = dialysis.cl.TracesJni().groupOrderLog10FromGenerators(c.size, gensC)
            val sh = maxOf(0, tgt.bitLength() - 60)
            val t10 = Math.log10(tgt.shiftRight(sh).toDouble()) + sh * Math.log10(2.0)
            log("  class $ci: STAR_TARGET_ORDER log10 target=$t10 nauty=$l10 (${gensC.size} generators) ${el()}")
            check(Math.abs(l10 - t10) < 1e-9) { "STAR_TARGET_ORDER disagrees with nauty: $t10 vs $l10" }
            grpC = PermGroup.ofOrder(c.size, gensC, tgt); red = gensC
            log("  class $ci: randomised BSGS reached the target ${el()}")
        } else if (dialysis.util.Flags.value("STAR_REDUCE", "old", "known") == "known") {
            // restriction of the star group to C is faithful (a trace node is fixed by its colour and its C-neighbourhood),
            // so |S(C)| = |Aut(star)|, exact from the ambient (component groups and wreath factors): randomised BSGS to it
            grpC = PermGroup.ofOrder(c.size, gensC, sAut.order); red = gensC
        } else if (dialysis.util.Flags.value("STAR_REDUCE", "old", "known") == "fast") { val rf = PermGroup.reduceFast(c.size, gensC); red = rf.first; grpC = rf.second }
        else { red = PermGroup.reduceGenerators(c.size, gensC); grpC = PermGroup.of(c.size, red) }
        val ord = grpC.order
        // STAR_DUMP_GENS=dir (2026-11-23): write the generators of S(C) restricted to C as GAP image lists (1-based)
        System.getenv("STAR_DUMP_GENS")?.let { dir ->
            java.io.File(dir).mkdirs()
            java.io.File(dir, "class$ci.g").printWriter().use { w ->
                w.println("# S(C) on C, |C| = ${c.size}, order $ord")
                w.println("gens := [" + red.joinToString(",\n") { h -> "PermList([" + h.joinToString(",") { (it + 1).toString() } + "])" } + "];")
                w.println("ord := $ord;")
            }
            log("  class $ci: generators dumped to $dir/class$ci.g")
        }
        if (unionSecond.isNotEmpty() && unionSecond.any { it in c }) {
            // alignment: is the group on the first class determined by its action on the second (kernel of the
            // restriction to the second class trivial on the first)? orders by nauty schreier.c (oracle), log10
            val idx1 = c.indices.filter { c[it] !in unionSecond }; val idx2 = c.indices.filter { c[it] in unionSecond }
            fun restr(ix: List<Int>): List<IntArray> { val pos = HashMap<Int, Int>(); ix.forEachIndexed { k, i -> pos[i] = k }
                return red.map { h -> IntArray(ix.size) { k -> pos.getValue(h[ix[k]]) } }.filter { !Perms.isId(it) } }
            val tj = dialysis.cl.TracesJni()
            val lAll = tj.groupOrderLog10FromGenerators(c.size, red)
            val l1 = restr(idx1).let { if (it.isEmpty()) 0.0 else tj.groupOrderLog10FromGenerators(idx1.size, it) }
            val l2 = restr(idx2).let { if (it.isEmpty()) 0.0 else tj.groupOrderLog10FromGenerators(idx2.size, it) }
            log("  ALIGN class $ci: |U| = ${c.size} (first ${idx1.size}, second ${idx2.size}) log10|G| = $lAll, log10|G|first| = $l1, " +
                "log10|G|second| = $l2, aligned(first determined by second) = ${Math.abs(lAll - l2) < 1e-9} ${el()}")
        }
        pOrder = pOrder.multiply(ord); pFactors.add(grpC to c)
        for (h in red) { val q = IntArray(g.n) { it }; for (i in c.indices) q[c[i]] = c[h[i]]; pGens.add(q) }
        classifyClass(ci, c, red, grpC)
        log("  class $ci: |C| = ${c.size}, ${traces.size} traces, |S(C)| = $ord ${el()}")
    }
    if (classifyOnly) {
        val sm = "CLASSONLY SUMMARY m1=$coM1 giants=${coStats[0]} split=${coStats[1]} genuine=${coStats[2]} maxDeg=${coStats[5]} maxDegLooseNonSplit=$coMaxLNS origViol=${coStats[3]} revViol=${coStats[4]} (${el()})"
        log(sm); return null to sm
    }
    if (pGens.isEmpty()) return PermGroup.of(g.n, emptyList()) to "star: every S(C) trivial, |Aut| = 1, ${el()}"
    // STAR_MERGE=1 (2026-11-24, memory: P on pcon-K4-m200 needs >= 1.4 GB of lifted strong generators): the same
    // group by merging classes along the cross edges in rounds. A blob is a union of classes with the group Aut(blob) =
    // the automorphisms of the coloured graph induced on it (cross edges inside it preserved); two adjacent blobs A, B
    // merge to the stabiliser of the cross edges between them in Aut(A) x Aut(B) (edgeSetIso), which is Aut(A u B).
    // Pairs come from a greedy matching on the blob graph (smallest first), so each round halves the blob count roughly.
    // At the end the remaining (pairwise non-adjacent) blobs give Aut(G, chi) as their direct product. Exact.
    if (System.getenv("STAR_MERGE") == "1") {
        // a factor's group acts on its own point order c: blobs keep that order
        val fac = HashMap<Int, Pair<PermGroup, IntArray>>(); for ((gc, c) in pFactors) for (v in c) fac[v] = gc to c
        var blobs = classes.map { c -> fac[c[0]]?.let { (gc, cc) -> check(cc.size == c.size && cc.toHashSet() == c.toHashSet()) { "merge: factor support != class" }; cc to gc } ?: (c to PermGroup.of(c.size, emptyList())) }
        val crossAdj = ArrayList<IntArray>(); for (u in 0 until g.n) for (w in g.adj[u]) if (u < w && cid[u] != cid[w]) crossAdj.add(intArrayOf(u, w))
        var calls = 0L; var maxBranch = 0; var giants = 0L; var round = 0
        while (true) {
            val blobOf = IntArray(g.n); for ((bi, b) in blobs.withIndex()) for (v in b.first) blobOf[v] = bi
            val between = HashMap<Long, MutableList<IntArray>>()
            for (e in crossAdj) { val a = blobOf[e[0]]; val b = blobOf[e[1]]; if (a != b) between.getOrPut(minOf(a, b).toLong() * blobs.size + maxOf(a, b)) { ArrayList() }.add(e) }
            if (between.isEmpty()) break
            val nbr = Array(blobs.size) { ArrayList<Int>() }
            for (key in between.keys) { val a = (key / blobs.size).toInt(); val b = (key % blobs.size).toInt(); nbr[a].add(b); nbr[b].add(a) }
            val matched = IntArray(blobs.size) { -1 }
            if (System.getenv("STAR_MERGE_ORDER") == "size") {
                for (a in blobs.indices.sortedBy { blobs[it].first.size }) if (matched[a] < 0) {
                    val b = nbr[a].filter { matched[it] < 0 && it != a }.minByOrNull { blobs[it].first.size } ?: continue
                    matched[a] = b; matched[b] = a }
            } else {
                // (2026-11-24, pcon-K4-m200: size order left ~70 unconstrained Sym(92)-type factors to the last rounds)
                // pairs with the smallest product group first: log2|Aut(A)| + log2|Aut(B)|, ties by points
                val bits = IntArray(blobs.size) { blobs[it].second.order.bitLength() }
                val pairs = between.keys.map { key -> val a = (key / blobs.size).toInt(); val b = (key % blobs.size).toInt(); Triple(a, b, bits[a] + bits[b]) }
                    .sortedWith(compareBy({ it.third }, { blobs[it.first].first.size + blobs[it.second].first.size }))
                for ((a, b, _) in pairs) if (matched[a] < 0 && matched[b] < 0) { matched[a] = b; matched[b] = a }
            }
            val next = ArrayList<Pair<IntArray, PermGroup>>()
            for (a in blobs.indices) {
                val b = matched[a]
                if (b < 0) { next.add(blobs[a]); continue }
                if (b < a) continue
                val (pa, ga) = blobs[a]; val (pb, gb) = blobs[b]
                val pts = pa + pb; val loc = HashMap<Int, Int>(pts.size * 2); pts.forEachIndexed { i, v -> loc[v] = i }
                val eAB = between.getValue(minOf(a, b).toLong() * blobs.size + maxOf(a, b))
                if (!dialysis.util.Flags.on("STAR_MERGE_WINDOW")) {
                    val amb = PermGroup.directProduct(pts.size, listOf(ga to IntArray(pa.size) { it }, gb to IntArray(pb.size) { pa.size + it }))
                    check(amb.order == ga.order.multiply(gb.order)) { "merge: product order" }
                    val eLoc = eAB.map { intArrayOf(loc.getValue(it[0]), loc.getValue(it[1])) }
                    val (cc, l) = dialysis.group.LuksIso.edgeSetIso(amb, eLoc, eLoc)
                    calls += l.calls; maxBranch = maxOf(maxBranch.toLong(), l.maxBranch.toLong()).toInt(); giants += l.giants
                    next.add(pts to cc!!.group); continue
                }
                // (2026-11-24) per-factor windows: the edges between A and B touch U_A u U_B (their orbit closures under
                // Aut(A), Aut(B)); solve on Aut(A)^{U_A} x Aut(B)^{U_B} (degree |U_A| + |U_B|), then
                // Aut(A u B) = <lifts of the stabiliser S> . (Aut(A)_(U_A) x Aut(B)_(U_B)), order |S| |K_A| |K_B|. Exact.
                val na = pa.size; val nb = pb.size
                fun closure(gr: PermGroup, d: Int, seeds: List<Int>): IntArray {
                    val inU = BooleanArray(d); val q = ArrayList<Int>(); for (x in seeds) if (!inU[x]) { inU[x] = true; q.add(x) }
                    var i = 0; while (i < q.size) { val x = q[i++]; for (h in gr.generators) { val y = h[x]; if (!inU[y]) { inU[y] = true; q.add(y) } } }
                    return q.sorted().toIntArray() }
                val ua = closure(ga, na, eAB.map { e -> val u = loc.getValue(e[0]); if (u < na) u else loc.getValue(e[1]) })
                val ub = closure(gb, nb, eAB.map { e -> val u = loc.getValue(e[0]); if (u >= na) u - na else loc.getValue(e[1]) - na })
                val wa = dialysis.group.WindowChain.of(ga, ua); val wb = dialysis.group.WindowChain.of(gb, ub)
                val posA = HashMap<Int, Int>(); ua.forEachIndexed { i, v -> posA[v] = i }
                val posB = HashMap<Int, Int>(); ub.forEachIndexed { i, v -> posB[v] = i }
                val nu = ua.size + ub.size
                val amb = PermGroup.directProduct(nu, listOf(wa.kw to IntArray(ua.size) { it }, wb.kw to IntArray(ub.size) { ua.size + it }))
                check(amb.order == wa.kw.order.multiply(wb.kw.order)) { "merge: window product order" }
                val eLoc = eAB.map { e -> val x = loc.getValue(e[0]); val y = loc.getValue(e[1])
                    fun u(z: Int) = if (z < na) posA.getValue(z) else ua.size + posB.getValue(z - na)
                    intArrayOf(u(x), u(y)) }
                val (cc, l) = dialysis.group.LuksIso.edgeSetIso(amb, eLoc, eLoc)
                calls += l.calls; maxBranch = maxOf(maxBranch.toLong(), l.maxBranch.toLong()).toInt(); giants += l.giants
                val sg = cc!!.group
                val memo = java.util.IdentityHashMap<dialysis.group.Perm, Pair<dialysis.group.Perm, dialysis.group.Perm>>()
                fun liftS(h: dialysis.group.Perm) = memo.getOrPut(h) {
                    val la = wa.lift(IntArray(ua.size) { h[it] }); val lb = wb.lift(IntArray(ub.size) { h[ua.size + it] - ua.size })
                    val q = dialysis.group.Perm.of(IntArray(na + nb) { if (it < na) la[it] else na + lb[it - na] }); q to q.inverse() }
                val sLevels = sg.levels.map { lv -> val p0 = lv.point
                    (if (p0 < ua.size) ua[p0] else na + ub[p0 - ua.size]) to lv.gens.toList().distinctBy { System.identityHashCode(it) }.map { liftS(it) } }
                val kernel = PermGroup.directProduct(na + nb, listOf(wa.kernel to IntArray(na) { it }, wb.kernel to IntArray(nb) { na + it }))
                val grp = PermGroup.extendByKernel(na + nb, sLevels, kernel)
                check(grp.order == sg.order.multiply(wa.kernel.order).multiply(wb.kernel.order)) { "merge: lifted order ${grp.order} != |S| |K_A| |K_B|" }
                next.add(pts to grp)
            }
            round++
            log("  merge round $round: ${blobs.size} -> ${next.size} blobs, largest ${next.maxOf { it.first.size }} points, Luks calls $calls ${el()}")
            blobs = next
        }
        val aut = PermGroup.directProduct(g.n, blobs.map { it.second to it.first })
        for (h in aut.generators) check((0 until g.n).all { u -> col[h[u]] == col[u] && g.adj[u].all { w -> java.util.Arrays.binarySearch(g.adj[h[u]], h[w]) >= 0 } }) { "merge: a generator is not a coloured automorphism" }
        log("GIANTS giants=$giants maxGiantDeg=0 maxQuotDeg=0")
        log("|Aut(G, chi)| = ${aut.order} (|P| = $pOrder, ${crossAdj.size} cross edges, merged in $round rounds) calls=$calls maxBranch=$maxBranch (${el()})")
        return aut to "star (D_d) merged: ${classes.size} classes, |P| = $pOrder, Luks calls $calls, maxBranch $maxBranch, ${el()}"
    }
    // P = direct product of the S(C) (disjoint classes): built from the factors' chains when every factor has one
    // (STAR_PDIRECT=0: the old randomised Schreier-Sims on all of pGens)
    val pGroup = if (dialysis.util.Flags.on("STAR_PDIRECT") && pFactors.isNotEmpty() &&
                     pFactors.fold(java.math.BigInteger.ONE) { a, f -> a.multiply(f.first.order) } == pOrder)
                     PermGroup.directProduct(g.n, pFactors).also { check(it.order == pOrder) { "direct product order ${it.order} != $pOrder" } }
                 else PermGroup.ofOrder(g.n, pGens, pOrder)
    log("  |P| = prod |S(C)| = $pOrder ${el()}")
    val edges = ArrayList<IntArray>(); for (u in 0 until g.n) for (w in g.adj[u]) if (u < w && cid[u] != cid[w]) edges.add(intArrayOf(u, w))
    val (c, l) = dialysis.group.LuksIso.edgeSetIso(pGroup, edges, edges) { log("    [${el()}] $it") }
    val aut = c!!.group
    log("GIANTS giants=${l.giants} maxGiantDeg=${l.giantMaxDegree} maxQuotDeg=${l.maxQuotientDegree}")
    log("|Aut(G, chi)| = ${aut.order} (|P| = $pOrder, ${edges.size} cross edges) calls=${l.calls} maxBranch=${l.maxBranch} (${el()})")
    return aut to "star (D_d): ${classes.size} classes, |P| = $pOrder, Luks calls ${l.calls}, maxBranch ${l.maxBranch}, ${el()}"
}

/**
 * Aut of a coloured graph that may be disconnected (stars are: one component per gadget / block), as in [luksAutOf]
 * step 1: components typed by [pieceIso] (colours = hash-1-WL of [col]), one representative per type solved by the
 * series solver, and Aut = prod_types Aut(rep) wr S_{k_t}: rep generators conjugated onto every copy, plus the swaps of
 * consecutive copies of a type (adjacent transpositions generate S_k). Order prod |Aut(rep)|^{k_t} k_t!.
 */
/** Ambient groups of the star route (star(C), ball_r(C)): STAR_AMBIENT=traces (2026-11-17, Question G2* diagnostic) takes
 *  the generators from Traces -- the ambient is only an input to the classified Luks steps; no timing or isomorphism
 *  claim rests on it -- and checks every generator against edges and colours; default: [autByComponents] (our solver). */
internal fun SeriesSolver.ambientAut(g: Graph, col: LongArray, deadline: Long): Pair<PermGroup?, String> {
    if (System.getenv("STAR_AMBIENT") == "check") {   // diagnostic: both, generator check, orders compared
        val (a, why) = autByComponents(g, col, deadline)
        val cells = (0 until g.n).groupBy { col[it] }.toSortedMap().values.map { it.toIntArray() }
        val tg = traces.generators(g, cells).filter { !Perms.isId(it) }
        val tOrd = PermGroup.of(g.n, tg).order
        val bad = a?.generators?.count { h -> !(0 until g.n).all { u -> col[h[u]] == col[u] && g.adj[u].all { w -> java.util.Arrays.binarySearch(g.adj[h[u]], h[w]) >= 0 } } } ?: -1
        System.err.println("AMBIENTCHECK n=${g.n} series=${a?.order} traces=$tOrd seriesGens=${a?.generators?.size} badSeriesGens=$bad ($why)")
        return a to why
    }
    if (System.getenv("STAR_AMBIENT") != "traces") return autByComponents(g, col, deadline)
    val cells = (0 until g.n).groupBy { col[it] }.toSortedMap().values.map { it.toIntArray() }
    val gens = traces.generators(g, cells).filter { !Perms.isId(it) }
    for (h in gens) {
        check((0 until g.n).all { u -> col[h[u]] == col[u] && g.adj[u].all { w -> java.util.Arrays.binarySearch(g.adj[h[u]], h[w]) >= 0 } }) { "ambient: Traces generator is not a coloured automorphism" }
    }
    return (if (System.getenv("STAR_GENS_ONLY") == "1") PermGroup.gensOnly(g.n, gens) else PermGroup.of(g.n, gens)) to "traces ambient"
}

internal fun SeriesSolver.autByComponents(g: Graph, col: LongArray, deadline: Long): Pair<PermGroup?, String> {
    val rc = hashWlRounds(g, col, hashWlStableRound(g, col, g.n + 2))
    val seen = BooleanArray(g.n); val comps = ArrayList<IntArray>()
    for (s0 in 0 until g.n) if (!seen[s0]) {
        val c = ArrayList<Int>(); val st = ArrayDeque(listOf(s0)); seen[s0] = true
        while (st.isNotEmpty()) { val u = st.removeLast(); c.add(u); for (w in g.adj[u]) if (!seen[w]) { seen[w] = true; st.add(w) } }
        comps.add(c.sorted().toIntArray())
    }
    val reps = ArrayList<Int>(); val typeOf = IntArray(comps.size) { -1 }; val phi = arrayOfNulls<IntArray>(comps.size)
    fun key(c: IntArray): String { val (sub, _) = g.induced(c); return "${c.size}|${sub.m}|${c.map { rc[it] }.sorted().hashCode()}" }
    val keyOf = comps.map { key(it) }
    for (i in comps.indices) {
        for ((t, r) in reps.withIndex()) {
            if (keyOf[r] != keyOf[i]) continue
            val (uni0, _) = g.induced(comps[r] + comps[i]); val sr = comps[r].size
            // soundness (2026-10-22, paper-4 audit): an UNDECIDED isomorphism must not type the components apart (the
            // swaps between them would be lost and |Aut| would come out too small); fail instead, as luksAutOf does.
            val m = try { pieceIso(uni0, sr, LongArray(uni0.n) { rc[(comps[r] + comps[i])[it]] }) }
                    catch (e: StopReason) { return null to "component isomorphism undecided (IR node cap)" }
            if (m != null) { typeOf[i] = t; phi[i] = IntArray(m.size) { comps[i][m[it]] }; break }
        }
        if (typeOf[i] < 0) { typeOf[i] = reps.size; reps.add(i); phi[i] = comps[i] }
    }
    val gens = ArrayList<IntArray>(); var order = java.math.BigInteger.ONE
    val repGens = ArrayList<List<IntArray>>(); val repKnown = HashMap<Int, java.math.BigInteger>()
    for (r in reps) {
        val c = comps[r]
        if (c.size == 1) { repGens.add(emptyList()); continue }
        val (sub, _) = g.induced(c)
        val res = pieceAut(sub, Array(sub.n) { Content.Num(rc[c[it]]) as Content }, deadline)
        if ((res.status != "EXACT" && res.status != "EXACT_IR") || res.generators == null) {
            // symbolic giant (GiantAware.kt, 2026-11-23; GIANT_SYMBOLIC=0 disables)
            if (res.status.startsWith("STOP_BASE_TOO_LONG") && dialysis.util.Flags.on("GIANT_SYMBOLIC")) {
                val (ga, gw) = giantAwareAut(sub, LongArray(sub.n) { rc[c[it]] }, deadline, res.stopDetail)
                if (ga != null) { repKnown[repGens.size] = ga.order; repGens.add(ga.generators); continue }
                return null to "component type of size ${c.size} not solved (${res.status} ${res.stopDetail}; $gw)"
            }
            return null to "component type of size ${c.size} not solved (${res.status} ${res.stopDetail})"
        }
        val red = PermGroup.reduceGenerators(sub.n, res.generators!!); repGens.add(red)
    }
    val repOrder = repGens.mapIndexed { t, it -> repKnown[t] ?: if (it.isEmpty()) java.math.BigInteger.ONE else PermGroup.of(it[0].size, it).order }
    val lastOfType = IntArray(reps.size) { -1 }; val count = IntArray(reps.size)
    for (i in comps.indices) {
        val t = typeOf[i]; val f = phi[i]!!; order = order.multiply(repOrder[t]); count[t]++
        for (h in repGens[t]) { val q = IntArray(g.n) { it }; for (x in f.indices) q[f[x]] = f[h[x]]; gens.add(q) }
        val p = lastOfType[t]
        if (p >= 0) { val fp = phi[p]!!; val q = IntArray(g.n) { it }; for (x in f.indices) { q[fp[x]] = f[x]; q[f[x]] = fp[x] }; gens.add(q) }
        lastOfType[t] = i
    }
    for (k in count) for (j in 2..k) order = order.multiply(java.math.BigInteger.valueOf(j.toLong()))
    if (gens.isEmpty()) return PermGroup.of(g.n, emptyList()) to "trivial"
    return PermGroup.ofOrder(g.n, gens, order) to "${comps.size} components, ${reps.size} types"
}

/**
 * Route 3 against Johnson windows (2026-11-23, notes/johnson_gadgets/G2_REVISED.md): treat the pieces of the invariant
 * cut as whole units. Pieces = components of G minus [invariantCut] of [seed]; each piece is typed up to isomorphism
 * (colours = the refined seed, so the cut endpoints inside the piece are marked) by [pieceIso] against one representative
 * per type, after a cheap key (size, edges, sorted colours). Returns the colouring (refined seed, type of the piece) and a
 * summary, or null if no edge class disconnects G. Local graphs are built with a local index (no n-sized arrays per piece).
 */
internal fun SeriesSolver.pieceTypeColouring(g: Graph, seed: LongArray): Pair<LongArray, String>? {
    val (col, cut, comps) = invariantCut(g, seed) ?: return null
    fun local(vs: IntArray): Graph {
        val idx = HashMap<Int, Int>(vs.size * 2); vs.forEachIndexed { i, v -> idx[v] = i }
        return Graph(vs.size, Array(vs.size) { i -> val l = ArrayList<Int>(); for (w in g.adj[vs[i]]) idx[w]?.let { l.add(it) }
            l.sorted().toIntArray() }, Array(vs.size) { "p$it" })
    }
    fun key(c: IntArray): String { var m = 0; val set = c.toHashSet(); for (v in c) for (w in g.adj[v]) if (w in set) m++
        return "${c.size}|$m|${c.map { col[it] }.sorted().hashCode()}" }
    val k = comps.size; val typeOf = IntArray(k) { -1 }
    val repsByKey = HashMap<String, MutableList<Pair<Int, Int>>>()   // key -> (piece index, type id)
    var nTypes = 0; var isoCalls = 0
    for (i in 0 until k) {
        val c = comps[i]; val kk = key(c)
        val cand = repsByKey.getOrPut(kk) { mutableListOf() }
        if (c.size > 5000) { typeOf[i] = nTypes++; cand.add(i to typeOf[i]); continue }   // big pieces: own type (no iso test)
        for ((r, t) in cand) {
            val a = comps[r]; val la = local(a); val lb = local(c); val s = a.size
            val uni = Graph(2 * s, Array(2 * s) { v -> if (v < s) la.adj[v] else IntArray(lb.adj[v - s].size) { lb.adj[v - s][it] + s } }, Array(2 * s) { "u$it" })
            val useed = LongArray(2 * s) { v -> if (v < s) col[a[v]] else col[c[v - s]] }
            isoCalls++
            if (pieceIso(uni, s, useed) != null) { typeOf[i] = t; break }
        }
        if (typeOf[i] < 0) { typeOf[i] = nTypes++; cand.add(i to typeOf[i]) }
    }
    val out = LongArray(g.n); for ((i, c) in comps.withIndex()) for (v in c) out[v] = mix64(col[v] * 1_000_003L + typeOf[i])
    val sizes = comps.groupBy { it.size }.mapValues { it.value.size }.toSortedMap()
    return out to "cut ${cut.size} edges, $k pieces (sizes ${sizes.entries.take(6).joinToString(" ") { "${it.key}x${it.value}" }}), $nTypes types, $isoCalls iso tests"
}

/** STAR_PIECE_TYPES=all (2026-11-23): [pieceTypeColouring] over EVERY edge class of the current colouring whose removal
 *  disconnects G (pieces of size 1 and > 5000 untyped), recolour, refine, repeat until the number of classes is stable. */
internal fun SeriesSolver.pieceTypeColouringAll(g: Graph, seed0: LongArray): Pair<LongArray, String> {
    var seed = seed0; val log = StringBuilder(); var round = 0
    fun nClasses(c: LongArray) = c.toHashSet().size
    while (true) {
        round++
        val col = hashWlRounds(g, seed, hashWlStableRound(g, seed, g.n + 2)); val before = nClasses(col)
        val edgeClasses = HashMap<Pair<Long, Long>, MutableList<IntArray>>()
        for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) {
            val k = if (col[u] <= col[w]) col[u] to col[w] else col[w] to col[u]
            edgeClasses.getOrPut(k) { mutableListOf() }.add(intArrayOf(u, w)) }
        var cur = col; var typed = 0
        for (k in edgeClasses.keys.sortedWith(compareBy({ it.first }, { it.second }))) {
            val rem = edgeClasses.getValue(k).map { minOf(it[0], it[1]).toLong() * g.n + maxOf(it[0], it[1]) }.toHashSet()
            val seen = BooleanArray(g.n); val comps = ArrayList<IntArray>()
            for (s0 in 0 until g.n) if (!seen[s0]) { val c = ArrayList<Int>(); val st = ArrayDeque(listOf(s0)); seen[s0] = true
                while (st.isNotEmpty()) { val u = st.removeLast(); c.add(u)
                    for (w in g.adj[u]) if (!seen[w] && (minOf(u, w).toLong() * g.n + maxOf(u, w)) !in rem) { seen[w] = true; st.add(w) } }
                comps.add(c.sorted().toIntArray()) }
            if (comps.size < 2) continue
            cur = typeComponents(g, cur, comps); typed++
        }
        // STAR_PIECE_VCUTS=1 (2026-11-23, after hj2 defeated edge-class cuts): also remove each VERTEX colour class and type
        // the components of the rest (the removed class's neighbours keep their colours, so the attachments stay marked)
        var vtyped = 0
        if (System.getenv("STAR_PIECE_VCUTS") == "1") {
            val byCol = HashMap<Long, MutableList<Int>>(); for (v in 0 until g.n) byCol.getOrPut(col[v]) { mutableListOf() }.add(v)
            for ((_, cls) in byCol.entries.sortedBy { it.key }) {
                val gone = BooleanArray(g.n); for (v in cls) gone[v] = true
                val seen = BooleanArray(g.n); val comps = ArrayList<IntArray>()
                for (s0 in 0 until g.n) if (!seen[s0] && !gone[s0]) { val c = ArrayList<Int>(); val st = ArrayDeque(listOf(s0)); seen[s0] = true
                    while (st.isNotEmpty()) { val u = st.removeLast(); c.add(u)
                        for (w in g.adj[u]) if (!seen[w] && !gone[w]) { seen[w] = true; st.add(w) } }
                    comps.add(c.sorted().toIntArray()) }
                if (comps.size < 2) continue
                cur = typeComponents(g, cur, comps); vtyped++
            }
        }
        val next = hashWlRounds(g, cur, hashWlStableRound(g, cur, g.n + 2)); val after = nClasses(next)
        log.append("round $round: $typed edge cuts, $vtyped vertex cuts typed, classes $before -> $after; ")
        seed = next
        if (after == before || round >= (System.getenv("STAR_PIECE_ROUNDS")?.toIntOrNull() ?: 5)) break
    }
    return seed to log.toString()
}

/** Type the components [comps] up to isomorphism with colours [col] (sizes 2..5000; others keep their colour) and return
 *  the colouring (col, type). */
internal fun SeriesSolver.typeComponents(g: Graph, col: LongArray, comps: List<IntArray>): LongArray {
    fun local(vs: IntArray): Graph {
        val idx = HashMap<Int, Int>(vs.size * 2); vs.forEachIndexed { i, v -> idx[v] = i }
        return Graph(vs.size, Array(vs.size) { i -> val l = ArrayList<Int>(); for (w in g.adj[vs[i]]) idx[w]?.let { l.add(it) }
            l.sorted().toIntArray() }, Array(vs.size) { "p$it" })
    }
    fun key(c: IntArray): String { var m = 0; val set = c.toHashSet(); for (v in c) for (w in g.adj[v]) if (w in set) m++
        return "${c.size}|$m|${c.map { col[it] }.sorted().hashCode()}" }
    val out = col.copyOf(); var nTypes = 0
    val repsByKey = HashMap<String, MutableList<Pair<IntArray, Int>>>()
    for (c in comps) {
        if (c.size < 2 || c.size > 5000) continue
        val kk = key(c); val cand = repsByKey.getOrPut(kk) { mutableListOf() }; var t = -1
        for ((a, tt) in cand) {
            val la = local(a); val lb = local(c); val s = a.size
            val uni = Graph(2 * s, Array(2 * s) { v -> if (v < s) la.adj[v] else IntArray(lb.adj[v - s].size) { lb.adj[v - s][it] + s } }, Array(2 * s) { "u$it" })
            if (pieceIso(uni, s, LongArray(2 * s) { v -> if (v < s) col[a[v]] else col[c[v - s]] }) != null) { t = tt; break }
        }
        if (t < 0) { t = nTypes++; cand.add(c to t) }
        for (v in c) out[v] = mix64(col[v] * 1_000_003L + 17L * t + 1)
    }
    return out
}

/**
 * Star level solver (playbook S2c, 2026-11-23, Christos: "the star route from the chain roots"). Same protocol as
 * SeriesSolver.parityIsoBatch, for the chain's node at depth k (all k roots individualised in [dom]):
 *  - the group phase H = Aut(G, dom) by [luksStarAutOf] (A*'s ambient route, with rule (B) when LUKS_BLOCK_RULE=nongiant);
 *  - every query of the orbit phase (image colouring img: is there phi in Aut(G) with img[phi(v)] = dom(v)?) by the star
 *    route on the disjoint union G_dom + G_img: the two copies are blocks of Aut(union) when G is connected, so they are
 *    isomorphic iff some generator moves copy 0 into copy 1, and that generator restricted is phi. Capped IR search first
 *    (pieceIso), as in isoRec. Undecided -> answer null (the chain then never reports EXACT).
 * Requires G connected (else status STOP_STAR_DISCONNECTED). Every phi is verified on edges and colours.
 */
internal fun SeriesSolver.starIsoBatch(g: Graph, dom: Array<Content>, next: (Boolean?, IntArray?) -> Array<Content>?,
                                       onGroup: (ParityResult) -> Unit, deadline: Long, log: (String) -> Unit = {}): ParityResult {
    val res = ParityResult(); val t0 = System.currentTimeMillis()
    if (dialysis.chain.componentsOf(g).size > 1) { res.status = "STOP_STAR_DISCONNECTED"; return res }
    val idx = HashMap<String, Long>()
    fun key(c: Content): Long = idx.getOrPut(c.serialize()) { 0x51A0000L + idx.size }
    val seed = LongArray(g.n) { key(dom[it]) }
    val (h, why) = try { luksStarAutOf(g, seed, deadline, log = log) } catch (e: Throwable) { e.printStackTrace(); null to "${e.javaClass.simpleName} ${e.message ?: ""}" }
    if (h == null) { res.status = "STOP_STAR"; res.stopDetail = why.take(600); log("star level: group not solved: ${why.take(600)}"); return res }
    res.status = "EXACT"; res.autOrder = h.order.toDouble(); res.autStr = h.order.toString(); res.generators = h.generators
    log("star level: |H| = ${h.order} (${(System.currentTimeMillis() - t0) / 1000.0}s)")
    onGroup(res)
    val n = g.n
    val uniAdj = Array(2 * n) { v -> if (v < n) g.adj[v] else IntArray(g.adj[v - n].size) { g.adj[v - n][it] + n } }
    val uni = Graph(2 * n, uniAdj, Array(2 * n) { "u$it" })
    var prevAns: Boolean? = null; var prevW: IntArray? = null; var nQ = 0; var nUnd = 0
    while (true) {
        val img = next(prevAns, prevW) ?: break
        prevW = null; nQ++
        val useed = LongArray(2 * n) { if (it < n) seed[it] else key(img[it - n]) }
        prevAns = if (seed.sorted() != useed.copyOfRange(n, 2 * n).sorted()) false else try {
            val phi: IntArray? = try { pieceIso(uni, n, useed, System.getenv("ISO_IR_NODES")?.toLongOrNull() ?: 200_000L) }
            catch (e: StopReason) {
                val (a, w2) = luksStarAutOf(uni, useed, deadline)
                if (a == null) throw StopReason("STOP_ISO_UNDECIDED", w2.take(120))
                a.generators.firstOrNull { it[0] >= n }?.let { sw -> IntArray(n) { sw[it] - n } }
            }
            if (phi == null) false else {
                val ok = phi.toSet().size == n && (0 until n).all { u -> g.adj[u].all { x -> java.util.Arrays.binarySearch(g.adj[phi[u]], phi[x]) >= 0 } } &&
                         (0 until n).all { v -> img[phi[v]] == dom[v] }
                if (ok) { prevW = phi; true } else null
            }
        } catch (e: Throwable) { nUnd++; null }
    }
    log("star level: $nQ queries, $nUnd undecided (${(System.currentTimeMillis() - t0) / 1000.0}s)")
    res.seconds = (System.currentTimeMillis() - t0) / 1000.0
    return res
}
