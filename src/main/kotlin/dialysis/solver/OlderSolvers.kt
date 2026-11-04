package dialysis.solver

import dialysis.cl.TracesJni
import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.group.PermGroup
import dialysis.group.Perms
import dialysis.refinement.colorRefine1WL
import dialysis.refinement.dispatchColouring
import dialysis.util.GraphIO
import java.io.File

// The single-field solvers that preceded the series solver (SOLVER unset = GF(2), gfp, z3 in SeriesCampaign.parityCampaign).

internal fun SeriesSolver.parityEquations(path: String, a: Int?, b: Int?, quiet: Boolean = false, crossCheck: Boolean = true): ParityResult {
    val res = ParityResult()
    val say: (String) -> Unit = { if (!quiet) println(it) }
    val t0 = System.currentTimeMillis()
    val el = { "${(System.currentTimeMillis() - t0) / 1000.0}s" }
    val g = loadForTrace(path)
    val baseline = dispatchColouring(g).colouring
    val classes = (0 until g.n).groupBy { baseline[it] }.values.map { it.sorted().toIntArray() }.filter { it.size > 1 }
    say("==== $path -- PARITY EQUATIONS for Aut(G) (n=${g.n} m=${g.m}) ====")
    var a = a; var b = b
    if (a == null && b == null) {   // auto-pick: default root and another member of its PI class
        val (sub0, _) = g.induced(IntArray(g.n) { it })
        val r = dialysis.decomposition.defaultRootRule(sub0, baseline)
        val mate = (0 until g.n).firstOrNull { it != r && baseline[it] == baseline[r] }
        if (mate != null) { a = r; b = mate } else {
            val cls = (0 until g.n).groupBy { baseline[it] }.values.filter { it.size > 1 }.minByOrNull { it.min() }
            if (cls != null) { a = cls.sorted()[0]; b = cls.sorted()[1] }
        }
    }
    say("[${el()}] PI: ${baseline.toHashSet().size} classes, non-singleton: ${classes.size}, sizes ${classes.groupingBy { it.size }.eachCount().toSortedMap()}")
    val seedBase = LongArray(g.n) { sha64(baseline[it].serialize()) }
    fun seedWith(v: Int) = seedBase.copyOf().also { it[v] = mix64(it[v] xor 0x5EED5EEDL) }
    // pass 1: common round count
    var tRounds = 0
    val cap = g.n + 2
    for (c in classes) for (v in c) { val (_, st) = hashWl(g, seedWith(v), cap, stopWhenStable = true); tRounds = maxOf(tRounds, st) }
    say("[${el()}] common hash-WL round count T=$tRounds")
    res.n = g.n; res.m = g.m; res.piClasses = baseline.toHashSet().size; res.nonSingleton = classes.size
    res.classSizes = classes.groupingBy { it.size }.eachCount().toSortedMap().toString(); res.tRounds = tRounds
    // pass 2: per class, colours of class members under each individualisation
    val classOf = IntArray(g.n) { -1 }; classes.forEachIndexed { i, c -> for (v in c) classOf[v] = i }
    val posIn = IntArray(g.n) { -1 }; classes.forEach { c -> c.forEachIndexed { i, v -> posIn[v] = i } }
    val taus = ArrayList<List<IntArray>>()   // per class: list over targets s (position) of permutation of positions
    var unfaithful = 0
    var excludedTotal = 0
    for (c in classes) {
        val colOf = c.map { v -> val (col, _) = hashWl(g, seedWith(v), tRounds); LongArray(c.size) { col[c[it]] } }
        val base = colOf[0]
        val perms = mutableListOf<IntArray>()
        var ok = base.toSet().size == c.size
        var excluded = 0
        for (sIdx in c.indices) {
            val cs = colOf[sIdx]
            // colours on C under "s individualised" must be the same multiset as under "base
            // individualised", else NO automorphism sends base -> s: s is excluded (sound).
            if (cs.sorted() != base.sorted()) { excluded++; continue }
            val where = HashMap<Long, Int>().apply { cs.forEachIndexed { i, x -> put(x, i) } }
            perms.add(IntArray(c.size) { i -> where.getValue(base[i]) })
        }
        if (excluded > 0) excludedTotal += excluded
        if (!ok) {
            unfaithful++
            val split = base.toList().groupingBy { it }.eachCount().values.sortedDescending()
            say("   UNFAITHFUL class size ${c.size} ${c.toList()}: individualising base ${c[0]} splits it into blocks of sizes $split")
        }
        taus.add(if (ok) perms else emptyList())
    }
    say("[${el()}] candidate restrictions computed; UNFAITHFUL classes (base not split to singletons): $unfaithful; targets s excluded (no automorphism can send base -> s): $excludedTotal")
    res.unfaithful = unfaithful; res.excluded = excludedTotal
    if (unfaithful > 0) { say("-> not exact on this graph: stopping"); say("========================================================"); res.status = "STOP_UNFAITHFUL"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
    // group structure per class
    fun compose(p: IntArray, q: IntArray) = IntArray(p.size) { p[q[it]] }   // p after q
    val coords = ArrayList<Map<List<Int>, Long>>()   // per class: permutation -> bit vector (k <= 62)
    val kOf = IntArray(classes.size)
    var notGroup = 0
    for ((ci, perms) in taus.withIndex()) {
        val set = perms.map { it.toList() }.toSet()
        val id = List(perms[0].size) { it }
        val isGroup = id in set && perms.all { p -> perms.all { q -> compose(p, q).toList() in set } } &&
            perms.all { p -> compose(p, p).toList() == id } && perms.all { p -> perms.all { q -> compose(p, q).contentEquals(compose(q, p)) } }
        if (!isGroup) { notGroup++; coords.add(emptyMap()); continue }
        val span = LinkedHashMap<List<Int>, Long>().apply { put(id, 0L) }
        var k = 0
        for (p in perms) if (p.toList() !in span) {
            val add = span.entries.map { (q, v) -> compose(p, q.toIntArray()).toList() to (v or (1L shl k)) }
            for ((q, v) in add) span[q] = v
            k++
        }
        kOf[ci] = k; coords.add(span)
    }
    say("[${el()}] classes that are NOT elementary abelian 2-groups: $notGroup; GF(2) dims per class: ${kOf.toList().groupingBy { it }.eachCount().toSortedMap()}")
    res.notGroup = notGroup
    if (notGroup > 0) { say("-> not linear on this graph: stopping"); say("========================================================"); res.status = "STOP_NOT_ELEM_ABELIAN_2GROUP"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
    val offset = IntArray(classes.size); var nVars = 0
    for (i in classes.indices) { offset[i] = nVars; nVars += kOf[i] }
    val sys = Gf2System(nVars)
    // constraints per pair of classes joined by edges (singletons are fixed points)
    val pairEdges = HashMap<Pair<Int, Int>, MutableList<Pair<Int, Int>>>()
    var fixedMismatch = 0
    for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) {
        val cu = classOf[u]; val cw = classOf[w]
        if (cu < 0 && cw < 0) continue
        val key = if (cu <= cw) cu to cw else cw to cu
        pairEdges.getOrPut(key) { mutableListOf() }.add(if (cu <= cw) u to w else w to u)
    }
    var nonSubgroup = 0
    for ((key, es) in pairEdges) {
        val (c1, c2) = key
        val edgeSet = es.map { (x, y) -> minOf(x, y) to maxOf(x, y) }.toHashSet()
        val list1: List<Pair<List<Int>, Long>> = if (c1 >= 0) coords[c1].entries.map { it.key to it.value } else listOf(emptyList<Int>() to 0L)
        val list2: List<Pair<List<Int>, Long>> = if (c2 >= 0 && c2 != c1) coords[c2].entries.map { it.key to it.value } else listOf(emptyList<Int>() to 0L)
        val allowed = mutableListOf<Long>()
        val k1 = if (c1 >= 0) kOf[c1] else 0
        for ((p1, v1) in list1) for ((p2, v2) in list2) {
            val img = { x: Int -> val cx = classOf[x]
                when { cx < 0 -> x; cx == c1 -> classes[c1][p1[posIn[x]]]; else -> classes[c2][p2[posIn[x]]] } }
            if (es.all { (x, y) -> val a2 = img(x); val b2 = img(y); (minOf(a2, b2) to maxOf(a2, b2)) in edgeSet }) allowed.add(v1 or (v2 shl k1))
        }
        val mBits = k1 + (if (c2 >= 0 && c2 != c1) kOf[c2] else 0)
        val aset = allowed.toHashSet()
        if (aset.isEmpty()) { fixedMismatch++; continue }
        val isSub = 0L in aset && aset.all { x -> aset.all { y -> (x xor y) in aset } }
        if (!isSub) { nonSubgroup++; continue }
        // dual: all y with parity(y & x) = 0 for all x in S; add a basis of them as equations
        val dualBasis = mutableListOf<Long>()
        val spanD = hashSetOf(0L)
        for (y in 1L until (1L shl mBits)) {
            if (y in spanD) continue
            if (aset.all { x -> java.lang.Long.bitCount(x and y) % 2 == 0 }) {
                dualBasis.add(y); spanD.addAll(spanD.map { it xor y })
            }
        }
        for (y in dualBasis) {
            val row = LongArray(sys.words)
            for (bit in 0 until mBits) if ((y shr bit) and 1L == 1L) {
                val varIdx = if (bit < k1) offset[c1] + bit else offset[c2] + (bit - k1)
                row[varIdx / 64] = row[varIdx / 64] or (1L shl (varIdx % 64))
            }
            sys.add(row, false)
        }
    }
    say("[${el()}] variables: $nVars, equations: ${sys.rows.size}; class pairs with NO allowed combination: $fixedMismatch; non-subgroup constraints: $nonSubgroup")
    res.nonSubgroup = nonSubgroup; res.nVars = nVars; res.nEqs = sys.rows.size
    if (nonSubgroup > 0) { say("-> not linear on this graph: stopping"); say("========================================================"); res.status = "STOP_NON_SUBGROUP"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; return res }
    val (rank, _, _) = sys.solve()
    say("[${el()}] rank=$rank -> solution space dimension ${nVars - rank} -> |Aut(G)| = 2^${nVars - rank}")
    res.autLog2 = nVars - rank
    val traces = if (crossCheck && g.n <= 2500) traces.certifyAll(g, listOf(IntArray(g.n) { it }), getcanon = false).stats.autOrder else null
    if (traces != null) say("   cross-check: Traces |Aut| = ${"%.6g".format(traces)}")
    if (a != null && b != null) {
        val ca = classOf[a]
        res.query = "$a->$b"
        if (ca < 0 || classOf[b] != ca) { say("orbit query $a -> $b: not in the same PI class -> NOT orbit-mates"); res.queryVerdict = "NOT_SAME_PI_CLASS" }
        else {
            val entry = coords[ca].entries.firstOrNull { (p, _) -> classes[ca][p[posIn[a]]] == b }
            if (entry == null) { say("orbit query $a -> $b: no candidate restriction sends $a to $b -> NOT orbit-mates"); res.queryVerdict = "NOT_ORBIT_MATES(excluded)" }
            else {
                val q = Gf2System(nVars); q.rows.addAll(sys.rows)
                for (bit in 0 until kOf[ca]) {
                    val row = LongArray(q.words); val vi = offset[ca] + bit
                    row[vi / 64] = row[vi / 64] or (1L shl (vi % 64))
                    q.add(row, (entry.value shr bit) and 1L == 1L)
                }
                val (_, consistent, sol) = q.solve()
                say("orbit query $a -> $b: parity system ${if (consistent) "SOLVABLE -> orbit-mates" else "INCONSISTENT -> NOT orbit-mates"}")
                res.queryVerdict = if (consistent) "ORBIT_MATES" else "NOT_ORBIT_MATES"
                if (consistent && sol != null) {
                    val sigma = IntArray(g.n) { it }
                    for ((ci, c) in classes.withIndex()) {
                        var v = 0L; for (bit in 0 until kOf[ci]) if (sol[offset[ci] + bit]) v = v or (1L shl bit)
                        val perm = coords[ci].entries.first { it.value == v }.key
                        for ((i, x) in c.withIndex()) sigma[x] = c[perm[i]]
                    }
                    val isAut = (0 until g.n).all { u -> g.adj[u].all { w -> g.adj[sigma[u]].contains(sigma[w]) } }
                    say("   explicit solution checked as an automorphism of G: $isAut; sigma($a) = ${sigma[a]}")
                    res.explicitAutOk = isAut
                }
            }
        }
    }
    say("[${el()}] ========================================================")
    res.status = "EXACT"; res.seconds = (System.currentTimeMillis() - t0) / 1000.0
    return res
}

/**
 * GF(p) generalisation of [parityEquations] (Christos, 2026-09-26, for d3/z3's Z3 gadgets):
 * - per PI class a BASE SEQUENCE b1, b2, ... is individualised (distinct marks per position) until
 *   the class splits into singletons; candidate restrictions are indexed by the images of the base
 *   sequence, pruned level by level (an image prefix must reproduce the base prefix's colour multiset
 *   on C and give the next image the base's next colour). Each run uses the base prefix's own
 *   stable round count -- isomorphic runs agree round by round, so this is sound AND complete.
 * - T_C (the candidate restrictions) must be an elementary abelian p-group, p in {2, 3}.
 * - pair constraints: same prime -> subgroup of GF(p)^(k1+k2), dual -> equations; different primes
 *   -> must be a product A x B (checked), giving unary subgroup constraints on each side.
 * - one GF(p) system per prime; |Aut| = prod p^(dim_p). Orbit query a -> b: the candidates sending
 *   a to b form a coset x0 + H (H = stabiliser of a in T_C) -> affine equations y.x = y.x0, y in dual(H).
 * Stops (never guesses) when a check fails.
 */
internal fun SeriesSolver.parityEquationsGFp(path: String, aIn: Int?, bIn: Int?, quiet: Boolean = false, crossCheck: Boolean = true): ParityResult {
    val res = ParityResult()
    val say: (String) -> Unit = { if (!quiet) println(it) }
    val t0 = System.currentTimeMillis()
    val el = { "${(System.currentTimeMillis() - t0) / 1000.0}s" }
    fun stop(status: String): ParityResult { res.status = status; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; say("-> $status"); return res }
    val g = loadForTrace(path)
    val baseline = dispatchColouring(g).colouring
    val classes = (0 until g.n).groupBy { baseline[it] }.values.map { it.sorted().toIntArray() }.filter { it.size > 1 }
    res.n = g.n; res.m = g.m; res.piClasses = baseline.toHashSet().size; res.nonSingleton = classes.size
    res.classSizes = classes.groupingBy { it.size }.eachCount().toSortedMap().toString()
    say("==== $path -- GF(p) PARITY EQUATIONS (n=${g.n} m=${g.m}) ====")
    say("[${el()}] PI: ${res.piClasses} classes, non-singleton ${classes.size}, sizes ${res.classSizes}")
    var a = aIn; var b = bIn
    if (a == null && b == null) {
        val (sub0, _) = g.induced(IntArray(g.n) { it })
        val r = dialysis.decomposition.defaultRootRule(sub0, baseline)
        val mate = (0 until g.n).firstOrNull { it != r && baseline[it] == baseline[r] }
        if (mate != null) { a = r; b = mate } else classes.minByOrNull { it.min() }?.let { a = it[0]; b = it[1] }
    }
    val seedBase = LongArray(g.n) { sha64(baseline[it].serialize()) }
    fun seedFor(tuple: List<Int>) = seedBase.copyOf().also { s -> tuple.forEachIndexed { i, v -> s[v] = mix64(s[v] xor (0x5EED0000L + i)) } }
    val cap = g.n + 2
    val classOf = IntArray(g.n) { -1 }; classes.forEachIndexed { i, c -> for (v in c) classOf[v] = i }
    val posIn = IntArray(g.n) { -1 }; classes.forEach { c -> c.forEachIndexed { i, v -> posIn[v] = i } }

    // 1. candidate restrictions per class
    val groups = ArrayList<ClassGroup>()
    var maxBase = 0; var excluded = 0
    for (c in classes) {
        val base = mutableListOf(c[0])
        val prefT = mutableListOf<Int>(); val prefCol = mutableListOf<LongArray>()   // per depth d: T and colours on C
        while (true) {
            val sd = seedFor(base); val t = hashWlStableRound(g, sd, cap); val col = hashWlRounds(g, sd, t)
            prefT.add(t); prefCol.add(LongArray(c.size) { col[c[it]] })
            val blocks = c.indices.groupBy { prefCol.last()[it] }
            if (blocks.values.all { it.size == 1 }) break
            if (base.size >= 4) { res.unfaithful++; break }
            base.add(c[blocks.values.first { it.size > 1 }.min()])
        }
        if (res.unfaithful > 0) return stop("STOP_BASE_TOO_LONG (class ${c.toList()})")
        maxBase = maxOf(maxBase, base.size)
        val depth = base.size
        val sortedPref = prefCol.map { it.sorted() }
        val perms = mutableListOf<List<Int>>()
        fun dfs(tuple: MutableList<Int>) {
            val d = tuple.size
            if (d > 0) {
                val col = hashWlRounds(g, seedFor(tuple), prefT[d - 1]); val onC = LongArray(c.size) { col[c[it]] }
                if (onC.sorted() != sortedPref[d - 1]) { excluded++; return }
                if (d == depth) {
                    val where = HashMap<Long, Int>().apply { onC.forEachIndexed { i, x -> put(x, i) } }
                    perms.add(List(c.size) { i -> where.getValue(prefCol[depth - 1][i]) }); return
                }
                // next image must have, under this prefix, the colour the base's next vertex has under the base prefix
                val want = prefCol[d - 1][posIn[base[d]]]
                for (i in c.indices) if (onC[i] == want && c[i] !in tuple) { tuple.add(c[i]); dfs(tuple); tuple.removeAt(tuple.size - 1) }
            } else for (s in c) { tuple.add(s); dfs(tuple); tuple.removeAt(tuple.size - 1) }
        }
        dfs(mutableListOf())
        // group structure
        val set = perms.toSet()
        val id = List(c.size) { it }
        fun comp(x: List<Int>, y: List<Int>) = List(x.size) { x[y[it]] }
        val order = set.size
        val p = when { order == 1 -> 2; Integer.bitCount(order) == 1 -> 2; generateSequence(1) { it * 3 }.takeWhile { it <= order }.last() == order -> 3; else -> 0 }
        fun pow(x: List<Int>, e: Int): List<Int> { var r = id; repeat(e) { r = comp(x, r) }; return r }
        val ok = p != 0 && id in set && set.all { x -> set.all { y -> comp(x, y) in set && comp(x, y) == comp(y, x) } } && set.all { pow(it, p) == id }
        if (!ok) { res.notGroup++; say("   class ${c.toList()}: candidate set of size $order is NOT an elementary abelian 2- or 3-group"); continue }
        val coord = LinkedHashMap<List<Int>, IntArray>().apply { put(id, IntArray(0)) }
        var k = 0
        for (x in set) if (x !in coord) {
            val old = coord.entries.toList(); coord.clear()
            for (e in 0 until p) { val xe = pow(x, e); for ((h, v) in old) coord[comp(xe, h)] = v + e }
            k++
        }
        val full = coord.mapValues { (_, v) -> if (v.size == k) v else v + IntArray(k - v.size) }
        groups.add(ClassGroup(p, k, set.toList(), full))
    }
    res.excluded = excluded
    say("[${el()}] candidate groups built; longest base sequence $maxBase; excluded image prefixes $excluded; NOT elementary abelian: ${res.notGroup}")
    if (res.notGroup > 0) return stop("STOP_NOT_ELEM_ABELIAN_P_GROUP")
    say("   primes/dims: " + groups.groupingBy { "p=${it.p},k=${it.k}" }.eachCount().toSortedMap())

    // 2. variables per prime
    val offset = IntArray(classes.size); val nVarsP = HashMap<Int, Int>()
    for ((i, gr) in groups.withIndex()) if (gr.k > 0) { offset[i] = nVarsP.getOrDefault(gr.p, 0); nVarsP[gr.p] = offset[i] + gr.k }
    val systems = nVarsP.mapValues { (p, nv) -> ModPSystem(p, nv) }
    fun addEq(cls: Int, y: IntArray, rhs: Int, into: Map<Int, ModPSystem> = systems) {
        val gr = groups[cls]; val row = IntArray(nVarsP.getValue(gr.p)); for (j in 0 until gr.k) row[offset[cls] + j] = y[j]; into.getValue(gr.p).add(row, rhs)
    }
    // 3. pair constraints
    val pairEdges = HashMap<Pair<Int, Int>, MutableList<Pair<Int, Int>>>()
    for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) {
        val cu = classOf[u]; val cw = classOf[w]
        if (cu < 0 && cw < 0) continue
        val key = if (cu <= cw) cu to cw else cw to cu
        pairEdges.getOrPut(key) { mutableListOf() }.add(u to w)
    }
    var nonSub = 0; var nonProduct = 0; var empty = 0
    for ((key, es) in pairEdges) {
        val (c1, c2) = key
        val edgeSet = es.map { (x, y) -> minOf(x, y) to maxOf(x, y) }.toHashSet()
        val g1 = if (c1 >= 0) groups[c1] else null
        val g2 = if (c2 >= 0 && c2 != c1) groups[c2] else null
        val l1 = g1?.perms ?: listOf(emptyList()); val l2 = g2?.perms ?: listOf(emptyList())
        val allowed = mutableListOf<Pair<List<Int>, List<Int>>>()
        for (p1 in l1) for (p2 in l2) {
            val img = { x: Int -> val cx = classOf[x]; when { cx < 0 -> x; cx == c1 -> classes[c1][p1[posIn[x]]]; else -> classes[c2][p2[posIn[x]]] } }
            if (es.all { (x, y) -> val u2 = img(x); val w2 = img(y); (minOf(u2, w2) to maxOf(u2, w2)) in edgeSet }) allowed.add(p1 to p2)
        }
        if (allowed.isEmpty()) { empty++; continue }
        val v1 = allowed.map { (p1, _) -> if (g1 != null) g1.coordOf.getValue(p1) else IntArray(0) }
        val v2 = allowed.map { (_, p2) -> if (g2 != null) g2.coordOf.getValue(p2) else IntArray(0) }
        val k1 = g1?.k ?: 0; val k2 = g2?.k ?: 0
        if (g1 != null && g2 != null && g1.p == g2.p) {
            val p = g1.p
            val vs = allowed.indices.map { v1[it] + v2[it] }
            val keys = vs.map { it.toList() }.toHashSet()
            val closed = IntArray(k1 + k2).toList() in keys && vs.all { x -> vs.all { y -> List(x.size) { (x[it] + y[it]) % p } in keys } }
            if (!closed) { nonSub++; continue }
            for (y in dualBasis(p, k1 + k2, vs)) {
                val row = IntArray(nVarsP.getValue(p))
                for (j in 0 until k1) row[offset[c1] + j] = y[j]; for (j in 0 until k2) row[offset[c2] + j] = y[k1 + j]
                systems.getValue(p).add(row, 0)
            }
        } else {
            // different primes (or one side trivial): allowed must be the product of its projections
            val proj1 = v1.map { it.toList() }.toSet(); val proj2 = v2.map { it.toList() }.toSet()
            if (allowed.size != proj1.size * proj2.size) { nonProduct++; continue }
            for ((gr, cls, proj) in listOf(Triple(g1, c1, proj1), Triple(g2, c2, proj2))) {
                if (gr == null || gr.k == 0) continue
                val pv = proj.map { it.toIntArray() }
                val closed = IntArray(gr.k).toList() in proj && pv.all { x -> pv.all { y -> List(gr.k) { (x[it] + y[it]) % gr.p } in proj } }
                if (!closed) { nonSub++; continue }
                for (y in dualBasis(gr.p, gr.k, pv)) addEq(cls, y, 0)
            }
        }
    }
    res.nonSubgroup = nonSub + nonProduct
    res.nVars = nVarsP.values.sum(); res.nEqs = systems.values.sumOf { it.rows.size }
    say("[${el()}] variables per prime $nVarsP, equations ${res.nEqs}; empty pair constraints $empty; non-subgroup $nonSub; non-product (mixed primes) $nonProduct")
    if (empty > 0) return stop("STOP_EMPTY_CONSTRAINT")
    if (res.nonSubgroup > 0) return stop("STOP_NON_SUBGROUP")

    // 4. solve
    val dims = systems.mapValues { (_, sys) -> sys.nVars - sys.solve().first }
    val autOrder = dims.entries.fold(1.0) { acc, (p, d) -> acc * Math.pow(p.toDouble(), d.toDouble()) }
    res.autLog2 = null
    res.autStr = if (dims.isEmpty()) "1" else dims.entries.joinToString("*") { (p, d) -> "$p^$d" }
    res.autOrder = autOrder
    say("[${el()}] |Aut(G)| = ${res.autStr} = ${"%.6g".format(autOrder)}")
    if (crossCheck && g.n <= 2500) say("   cross-check: Traces |Aut| = ${"%.6g".format(traces.certifyAll(g, listOf(IntArray(g.n) { it }), getcanon = false).stats.autOrder)}")

    // 5. orbit query
    if (a != null && b != null) {
        res.query = "$a->$b"
        val ca = classOf[a]
        if (ca < 0 || classOf[b] != ca) { res.queryVerdict = "NOT_SAME_PI_CLASS" }
        else {
            val gr = groups[ca]
            val toB = gr.perms.filter { classes[ca][it[posIn[a]]] == b }
            if (toB.isEmpty()) res.queryVerdict = "NOT_ORBIT_MATES(excluded)"
            else {
                val x0 = gr.coordOf.getValue(toB[0])
                val stab = gr.perms.filter { it[posIn[a]] == posIn[a] }.map { gr.coordOf.getValue(it) }
                val q = systems.mapValues { (p, sys) -> ModPSystem(p, sys.nVars).also { it.rows.addAll(sys.rows) } }
                if (gr.k > 0) for (y in dualBasis(gr.p, gr.k, stab)) addEq(ca, y, (0 until gr.k).sumOf { y[it] * x0[it] }, q)
                val sols = q.mapValues { it.value.solve() }
                val consistent = sols.values.all { it.second }
                res.queryVerdict = if (consistent) "ORBIT_MATES" else "NOT_ORBIT_MATES"
                if (consistent) {
                    val sigma = IntArray(g.n) { it }
                    for ((ci, c) in classes.withIndex()) {
                        val grc = groups[ci]
                        val x = if (grc.k == 0) IntArray(0) else IntArray(grc.k) { j -> sols.getValue(grc.p).third!![offset[ci] + j] }
                        val perm = grc.permOf(x)
                        for ((i, v) in c.withIndex()) sigma[v] = c[perm[i]]
                    }
                    res.explicitAutOk = sigma[a] == b && (0 until g.n).all { u -> g.adj[u].all { w -> g.adj[sigma[u]].contains(sigma[w]) } }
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
 * Z3 x| Z2 solver for d3/z3 (Christos, 2026-09-26). Per class, candidate set T_C must be N_C x| Q_C:
 * N_C = {x : x^3 = id} an elementary abelian 3-group (translations), index 1 or 2 (Q_C = sign flip).
 * Layer 1 (GF(2)): sign bit per class with |Q_C| = 2; each pair constraint projected to signs must be a
 * subgroup of Z2 x Z2 -> GF(2) equations; enumerate sign solutions (<= 2^12).
 * Layer 2 (GF(3), per sign solution): elements of sign s are n o r_s (r_s a fixed representative);
 * with signs fixed, the allowed (n1, n2) of each pair must be a COSET -> affine GF(3) equations.
 * |Aut| = sum over consistent sign solutions of 3^dim. Orbit query a -> b: per sign solution, the
 * elements of class(a) with that sign sending a to b must form a coset -> affine equations.
 * Every automorphism satisfies both layers; every solution preserves all edges -> exact. Stops on
 * any failed check.
 */
internal fun SeriesSolver.parityEquationsZ3(path: String, aIn: Int?, bIn: Int?, quiet: Boolean = false, crossCheck: Boolean = true): ParityResult {
    val res = ParityResult()
    val say: (String) -> Unit = { if (!quiet) println(it) }
    val t0 = System.currentTimeMillis()
    val el = { "${(System.currentTimeMillis() - t0) / 1000.0}s" }
    fun stop(status: String): ParityResult { res.status = status; res.seconds = (System.currentTimeMillis() - t0) / 1000.0; say("-> $status"); return res }
    val g = loadForTrace(path)
    val baseline = dispatchColouring(g).colouring
    val classes = (0 until g.n).groupBy { baseline[it] }.values.map { it.sorted().toIntArray() }.filter { it.size > 1 }
    res.n = g.n; res.m = g.m; res.piClasses = baseline.toHashSet().size; res.nonSingleton = classes.size
    res.classSizes = classes.groupingBy { it.size }.eachCount().toSortedMap().toString()
    say("==== $path -- Z3 x| Z2 PARITY EQUATIONS (n=${g.n} m=${g.m}) ====")
    say("[${el()}] PI: ${res.piClasses} classes, non-singleton ${classes.size}, sizes ${res.classSizes}")
    var a = aIn; var b = bIn
    if (a == null && b == null) {
        val (sub0, _) = g.induced(IntArray(g.n) { it })
        val r = dialysis.decomposition.defaultRootRule(sub0, baseline)
        val mate = (0 until g.n).firstOrNull { it != r && baseline[it] == baseline[r] }
        if (mate != null) { a = r; b = mate } else classes.minByOrNull { it.min() }?.let { a = it[0]; b = it[1] }
    }
    val seedBase = LongArray(g.n) { sha64(baseline[it].serialize()) }
    val seedFor = { tuple: List<Int> -> seedBase.copyOf().also { s0 -> tuple.forEachIndexed { i, v -> s0[v] = mix64(s0[v] xor (0x5EED0000L + i)) } } }
    val classOf = IntArray(g.n) { -1 }; classes.forEachIndexed { i, c -> for (v in c) classOf[v] = i }
    val posIn = IntArray(g.n) { -1 }; classes.forEach { c -> c.forEachIndexed { i, v -> posIn[v] = i } }
    val excl = IntArray(1)

    // per class: N (translations, GF(3)^k coords), optional sign representative r
    class Z3Class(val k: Int, val nCoord: Map<List<Int>, IntArray>, val rep: List<Int>?, val all: List<List<Int>>)
    fun comp(x: List<Int>, y: List<Int>) = List(x.size) { x[y[it]] }
    fun inverse(x: List<Int>): List<Int> { val r = IntArray(x.size); x.forEachIndexed { i, v -> r[v] = i }; return r.toList() }
    val zc = ArrayList<Z3Class>()
    for (c in classes) {
        val perms = candidateRestrictions(g, c, seedFor, posIn, g.n + 2, excl) ?: return stop("STOP_BASE_TOO_LONG")
        val id = List(c.size) { it }
        val set = perms.toSet()
        val isGroup = id in set && set.all { x -> set.all { y -> comp(x, y) in set } }
        val nSet = set.filter { comp(it, comp(it, it)) == id }.toSet()
        val nOk = nSet.all { x -> nSet.all { y -> comp(x, y) in nSet && comp(x, y) == comp(y, x) } }
        val order3 = generateSequence(1) { it * 3 }.takeWhile { it <= nSet.size }.last() == nSet.size
        val index = if (nSet.isEmpty()) 0 else set.size / nSet.size
        if (!isGroup || !nOk || !order3 || set.size % nSet.size != 0 || index !in 1..2) {
            res.notGroup++; say("   class ${c.toList()}: |T|=${set.size}, |N|=${nSet.size} -- not of the form Z3^k x| (Z2 or 1)"); continue
        }
        val coord = LinkedHashMap<List<Int>, IntArray>().apply { put(id, IntArray(0)) }
        var k = 0
        for (x in nSet) if (x !in coord) {
            val old = coord.entries.toList(); coord.clear()
            for (e in 0 until 3) { var xe = id; repeat(e) { xe = comp(x, xe) }; for ((h, v) in old) coord[comp(xe, h)] = v + e }
            k++
        }
        val rep = if (index == 2) set.first { it !in nSet } else null
        zc.add(Z3Class(k, coord, rep, set.toList()))
    }
    res.excluded = excl[0]
    say("[${el()}] candidate sets: NOT of form Z3^k x| Z2: ${res.notGroup}; excluded image prefixes ${excl[0]}; (k, sign) counts: " +
        zc.groupingBy { "k=${it.k},sign=${it.rep != null}" }.eachCount().toSortedMap())
    if (res.notGroup > 0) return stop("STOP_NOT_Z3_SEMIDIRECT")
    // element -> (sign, GF(3) coords of its translation part)
    fun decompose(ci: Int, x: List<Int>): Pair<Int, IntArray> {
        val z = zc[ci]
        z.nCoord[x]?.let { return 0 to it }
        val n = comp(x, inverse(z.rep!!))   // x = n o rep
        return 1 to z.nCoord.getValue(n)
    }
    // pair edge lists
    val pairEdges = HashMap<Pair<Int, Int>, MutableList<Pair<Int, Int>>>()
    for (u in 0 until g.n) for (w in g.adj[u]) if (u < w) {
        val cu = classOf[u]; val cw = classOf[w]
        if (cu < 0 && cw < 0) continue
        pairEdges.getOrPut(if (cu <= cw) cu to cw else cw to cu) { mutableListOf() }.add(u to w)
    }
    // allowed element pairs per pair constraint (computed once)
    val allowedByPair = HashMap<Pair<Int, Int>, List<Pair<List<Int>, List<Int>>>>()
    for ((key, es) in pairEdges) {
        val (c1, c2) = key
        val edgeSet = es.map { (x, y) -> minOf(x, y) to maxOf(x, y) }.toHashSet()
        val l1 = if (c1 >= 0) zc[c1].all else listOf(emptyList()); val l2 = if (c2 >= 0 && c2 != c1) zc[c2].all else listOf(emptyList())
        val allowed = mutableListOf<Pair<List<Int>, List<Int>>>()
        for (p1 in l1) for (p2 in l2) {
            val img = { x: Int -> val cx = classOf[x]; when { cx < 0 -> x; cx == c1 -> classes[c1][p1[posIn[x]]]; else -> classes[c2][p2[posIn[x]]] } }
            if (es.all { (x, y) -> val u2 = img(x); val w2 = img(y); (minOf(u2, w2) to maxOf(u2, w2)) in edgeSet }) allowed.add(p1 to p2)
        }
        if (allowed.isEmpty()) return stop("STOP_EMPTY_CONSTRAINT")
        allowedByPair[key] = allowed
    }
    // layer 1: signs over GF(2)
    val signIdx = IntArray(classes.size) { -1 }; var nSign = 0
    for (i in classes.indices) if (zc[i].rep != null) signIdx[i] = nSign++
    val signSys = ModPSystem(2, maxOf(nSign, 1))
    var badSign = 0
    for ((key, allowed) in allowedByPair) {
        val (c1, c2) = key
        val s1 = c1 >= 0 && signIdx[c1] >= 0; val s2 = c2 >= 0 && c2 != c1 && signIdx[c2] >= 0
        if (!s1 && !s2) continue
        val pairs = allowed.map { (p1, p2) -> listOf(if (s1) decompose(c1, p1).first else 0, if (s2) decompose(c2, p2).first else 0) }.toSet()
        val closed = listOf(0, 0) in pairs && pairs.all { x -> pairs.all { y -> listOf((x[0] + y[0]) % 2, (x[1] + y[1]) % 2) in pairs } }
        if (!closed) { badSign++; continue }
        for (y in dualBasis(2, 2, pairs.map { it.toIntArray() })) {
            val row = IntArray(signSys.nVars)
            if (s1) row[signIdx[c1]] = (row[signIdx[c1]] + y[0]) % 2
            if (s2) row[signIdx[c2]] = (row[signIdx[c2]] + y[1]) % 2
            if (row.any { it != 0 }) signSys.add(row, 0) else if (y[0] != 0 || y[1] != 0) { if (!s1 && y[0] != 0 || !s2 && y[1] != 0) Unit }
        }
    }
    if (badSign > 0) return stop("STOP_SIGN_NOT_SUBGROUP")
    val (signRank, _, signPart) = signSys.solve()
    val signNull = if (nSign == 0) emptyList() else signSys.nullBasis()
    say("[${el()}] sign layer: $nSign sign bits, rank $signRank, ${signNull.size} free -> ${1 shl signNull.size} sign solution(s)")
    if (signNull.size > 12) return stop("STOP_TOO_MANY_SIGN_SOLUTIONS")
    val signSolutions = (0 until (1 shl signNull.size)).map { mask ->
        val v = signPart!!.copyOf(); signNull.forEachIndexed { j, nb -> if ((mask shr j) and 1 == 1) for (i in v.indices) v[i] = (v[i] + nb[i]) % 2 }; v }
    // layer 2 per sign solution
    val offset = IntArray(classes.size); var nVars = 0
    for (i in classes.indices) { offset[i] = nVars; nVars += zc[i].k }
    res.nVars = nVars + nSign
    fun signOf(ci: Int, sv: IntArray) = if (signIdx[ci] >= 0) sv[signIdx[ci]] else 0
    /** Affine equations y.x = y.x0 for the COSET [vs] (null if not a coset). */
    fun affineEqs(m: Int, vs: List<IntArray>): List<Pair<IntArray, Int>>? {
        if (vs.isEmpty()) return null
        val x0 = vs[0]; val d = vs.map { v -> IntArray(m) { ((v[it] - x0[it]) % 3 + 3) % 3 } }
        val keys = d.map { it.toList() }.toHashSet()
        if (!(IntArray(m).toList() in keys && d.all { x -> d.all { y -> List(m) { (x[it] + y[it]) % 3 } in keys } })) return null
        return dualBasis(3, m, d).map { y -> y to ((0 until m).sumOf { y[it] * x0[it] } % 3) }
    }
    fun buildSystem(sv: IntArray): ModPSystem? {
        val sys = ModPSystem(3, maxOf(nVars, 1))
        for ((key, allowed) in allowedByPair) {
            val (c1, c2) = key
            val k1 = if (c1 >= 0) zc[c1].k else 0; val k2 = if (c2 >= 0 && c2 != c1) zc[c2].k else 0
            val vs = allowed.mapNotNull { (p1, p2) ->
                val d1 = if (c1 >= 0) decompose(c1, p1) else 0 to IntArray(0)
                val d2 = if (c2 >= 0 && c2 != c1) decompose(c2, p2) else 0 to IntArray(0)
                if ((c1 >= 0 && d1.first != signOf(c1, sv)) || (c2 >= 0 && c2 != c1 && d2.first != signOf(c2, sv))) null else d1.second + d2.second
            }
            if (k1 + k2 == 0) { if (vs.isEmpty()) return null; continue }
            val eqs = affineEqs(k1 + k2, vs) ?: return null
            for ((y, rhs) in eqs) {
                val row = IntArray(sys.nVars)
                for (j in 0 until k1) row[offset[c1] + j] = y[j]; for (j in 0 until k2) row[offset[c2] + j] = y[k1 + j]
                sys.add(row, rhs)
            }
        }
        return sys
    }
    var autOrder = 0.0; var nonCoset = 0
    val systemsBySign = signSolutions.map { sv -> sv to buildSystem(sv) }
    for ((_, sys) in systemsBySign) {
        if (sys == null) { nonCoset++; continue }
        val (rank, ok, _) = sys.solve()
        if (ok) autOrder += Math.pow(3.0, (nVars - rank).toDouble())
    }
    res.nEqs = systemsBySign.sumOf { it.second?.rows?.size ?: 0 }
    res.autOrder = autOrder
    res.autStr = "%.6g".format(autOrder)
    say("[${el()}] GF(3) layer: $nVars translation variables; sign solutions infeasible/non-coset: $nonCoset -> |Aut(G)| = ${res.autStr}")
    if (crossCheck && g.n <= 2500) say("   cross-check: Traces |Aut| = ${"%.6g".format(traces.certifyAll(g, listOf(IntArray(g.n) { it }), getcanon = false).stats.autOrder)}")
    if (a != null && b != null) {
        res.query = "$a->$b"
        val ca = classOf[a]
        if (ca < 0 || classOf[b] != ca) res.queryVerdict = "NOT_SAME_PI_CLASS"
        else {
            val toB = zc[ca].all.filter { classes[ca][it[posIn[a]]] == b }
            var found: Pair<IntArray, IntArray>? = null
            for ((sv, sys) in systemsBySign) {
                if (sys == null) continue
                val cands = toB.map { decompose(ca, it) }.filter { it.first == signOf(ca, sv) }.map { it.second }
                if (cands.isEmpty()) continue
                val q = ModPSystem(3, sys.nVars); q.rows.addAll(sys.rows)
                if (zc[ca].k > 0) {
                    val eqs = affineEqs(zc[ca].k, cands) ?: continue
                    for ((y, rhs) in eqs) { val row = IntArray(q.nVars); for (j in 0 until zc[ca].k) row[offset[ca] + j] = y[j]; q.add(row, rhs) }
                }
                val (_, ok, x) = q.solve()
                if (ok) { found = sv to x!!; break }
            }
            res.queryVerdict = if (found != null) "ORBIT_MATES" else if (toB.isEmpty()) "NOT_ORBIT_MATES(excluded)" else "NOT_ORBIT_MATES"
            if (found != null) {
                val (sv, x) = found
                val sigma = IntArray(g.n) { it }
                for ((ci, c) in classes.withIndex()) {
                    val z = zc[ci]; val s0 = signOf(ci, sv); val coords = IntArray(z.k) { x[offset[ci] + it] }
                    val n = z.nCoord.entries.first { it.value.contentEquals(coords) }.key
                    val perm = if (s0 == 0) n else comp(n, z.rep!!)
                    for ((i, v) in c.withIndex()) sigma[v] = c[perm[i]]
                }
                res.explicitAutOk = sigma[a] == b && (0 until g.n).all { u -> g.adj[u].all { w -> g.adj[sigma[u]].contains(sigma[w]) } }
            }
        }
        say("orbit query ${res.query}: ${res.queryVerdict}${res.explicitAutOk?.let { " (explicit automorphism verified: $it)" } ?: ""}")
    }
    res.status = if (nonCoset > 0) "EXACT_WITH_NONCOSET_SIGNS" else "EXACT"
    if (nonCoset > 0) say("   NOTE: $nonCoset sign solution(s) gave a non-coset translation constraint -> those were NOT counted; result is not certified")
    res.seconds = (System.currentTimeMillis() - t0) / 1000.0
    say("[${el()}] ========================================================")
    return res
}
