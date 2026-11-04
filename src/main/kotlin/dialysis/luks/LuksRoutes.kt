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
                       rec: Int = if (System.getenv("LUKS_RECURSE") == "1") 0 else -1, log: (String) -> Unit = {}): Pair<PermGroup?, String> {
    val t0 = System.currentTimeMillis()
    fun el() = "${(System.currentTimeMillis() - t0) / 1000.0}s"
    val (col, cut, comps) = invariantCut(g, seed) ?: return null to "no edge class disconnects G"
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
        val res = parityAutFull(sub, Array(sub.n) { Content.Num(col[c[it]]) as Content }, deadlineMs = deadline)
        if (res.status != "EXACT" || res.generators == null) { return null to "piece type of size ${c.size} not solved (${res.status} ${res.stopDetail})" }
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
    val classes = classOf.entries.sortedBy { it.key }.map { it.value.toIntArray() }
    val largest = classes.maxOf { it.size }
    if (classes.size < 2) return null to "one colour class: star = G"
    if (2 * largest > g.n && System.getenv("STAR_IGNORE_MAJORITY") != "1") return null to "majority class (${largest} of ${g.n}): (M) step, not D_d"
    val cid = IntArray(g.n); for ((i, c) in classes.withIndex()) for (v in c) cid[v] = i
    log("n=${g.n}: ${classes.size} classes, largest $largest ${el()}")
    val pGens = ArrayList<IntArray>(); var pOrder = java.math.BigInteger.ONE
    for ((ci, c) in classes.withIndex()) {
        if (c.size == 1) continue
        val loc = HashMap<Int, Int>(c.size * 2); c.forEachIndexed { i, v -> loc[v] = i }
        // traces keyed by (source class, sorted local set): one node each
        val traces = LinkedHashMap<Pair<Int, List<Int>>, Int>()
        for (y in 0 until g.n) {
            if (cid[y] == ci) continue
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
        val scol = LongArray(sn) { i -> if (i < c.size) -1L else traceSrc[i - c.size] }
        var (sAut, why) = autByComponents(star, scol, deadline)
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
        val red = PermGroup.reduceGenerators(c.size, gensC); val ord = PermGroup.of(c.size, red).order
        pOrder = pOrder.multiply(ord)
        for (h in red) { val q = IntArray(g.n) { it }; for (i in c.indices) q[c[i]] = c[h[i]]; pGens.add(q) }
        log("  class $ci: |C| = ${c.size}, ${traces.size} traces, |S(C)| = $ord ${el()}")
    }
    if (pGens.isEmpty()) return PermGroup.of(g.n, emptyList()) to "star: every S(C) trivial, |Aut| = 1, ${el()}"
    val pGroup = PermGroup.ofOrder(g.n, pGens, pOrder)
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
    val repGens = ArrayList<List<IntArray>>()
    for (r in reps) {
        val c = comps[r]
        if (c.size == 1) { repGens.add(emptyList()); continue }
        val (sub, _) = g.induced(c)
        val res = parityAutFull(sub, Array(sub.n) { Content.Num(rc[c[it]]) as Content }, deadlineMs = deadline)
        if (res.status != "EXACT" || res.generators == null) return null to "component type of size ${c.size} not solved (${res.status} ${res.stopDetail})"
        val red = PermGroup.reduceGenerators(sub.n, res.generators!!); repGens.add(red)
    }
    val repOrder = repGens.map { if (it.isEmpty()) java.math.BigInteger.ONE else PermGroup.of(it[0].size, it).order }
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
