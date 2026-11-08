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

/** Candidate restrictions per PI class via base sequences (same construction as in
 *  [parityEquationsGFp]); returns null for a class needing a base longer than 4. */
internal fun SeriesSolver.candidateRestrictions(g: Graph, c: IntArray, seedFor: (List<Int>) -> LongArray, posIn: IntArray, cap: Int, excludedCounter: IntArray, maxBase: Int = 4,
                                  maxCandidates: Int = Int.MAX_VALUE, deadline: Long = Long.MAX_VALUE, baseRule: Int = 0): List<List<Int>>? {
    val base = mutableListOf(c[0])
    // SERIES_ADMIT_V=1 (2026-10-17, CONJECTURE_11.1_SPEC "Theorem A, part 2"): admissibility checked on all of V, not on C
    // only. Then T_C = {X|_C : X a fractional automorphism of (G, colouring) whose C-block is a permutation}, a group
    // (Theorem T), so TCPRUNE needs no conjecture. T_C can only get smaller and still contains Aut(G)|_C.
    val admitV = System.getenv("SERIES_ADMIT_V") == "1"
    val prefT = mutableListOf<Int>(); val prefCol = mutableListOf<LongArray>(); val prefSortedV = mutableListOf<LongArray>()
    while (true) {
        val sd = seedFor(base); val t = hashWlStableRound(g, sd, cap); val col = hashWlRounds(g, sd, t)
        prefT.add(t); prefCol.add(LongArray(c.size) { col[c[it]] })
        if (admitV) prefSortedV.add(col.copyOf().also { it.sort() })
        val blocks = c.indices.groupBy { prefCol.last()[it] }
        if (blocks.values.all { it.size == 1 }) break
        if (base.size >= maxBase) return null
        // baseRule 0 (default): lowest vertex of the first non-singleton block. Retry rules, used only when rule 0
        // fails: 1 = LARGEST non-singleton block (on projective planes rule 0 picks collinear points and never
        // reaches a frame; the largest cell yields points in general position), 2 = smallest block. Any base is sound.
        val nonTriv = blocks.values.filter { it.size > 1 }
        base.add(c[(when (baseRule) { 1 -> nonTriv.maxBy { it.size }; 2 -> nonTriv.minBy { it.size }; else -> nonTriv.first() }).min()])
    }
    val depth = base.size; lastBaseLen = depth; lastBase = base.toList()
    val sortedPref = prefCol.map { it.copyOf().also { a -> a.sort() } }
    val perms = mutableListOf<List<Int>>()
    var nodes = 0L
    // SERIES_AUTPRUNE=1 (2026-10-06, CLOSURE_BOUND_SPEC "generator-based T_C"): verified automorphisms of (G, baseline)
    // found at leaves prune the enumeration. A leaf whose refinement is discrete on all of V extends uniquely to a map of
    // V; if that map is an automorphism of G preserving the input colouring it joins K. A child x of a node with image
    // prefix t is skipped when an already explored sibling lies in its orbit under the generators of K that fix t
    // pointwise: refinement is equivariant, so such a k carries the explored subtree (dead or not) onto the skipped one.
    // T_C is closed under left multiplication by K|_C for the same reason, so T_C = closure of the explored leaves under
    // K|_C -- the same set as without pruning. Default off: bit-identical.
    val autPrune = System.getenv("SERIES_AUTPRUNE") == "1"
    // shared across the classes of one series solve (cleared at its start): verified automorphisms of (G, baseline) map
    // every class to itself, so generators found on one class prune the others (2026-10-06)
    val seed0 = if (autPrune) seedFor(emptyList()) else null
    if (autPrune && (sharedAutGraph !== g || !seed0.contentEquals(sharedAutSeed))) { sharedAutGens.clear(); sharedAutGraph = g; sharedAutSeed = seed0 }
    val gens = if (autPrune) sharedAutGens else ArrayList()
    val colDom = if (autPrune) hashWlRounds(g, seedFor(base), prefT[depth - 1]) else null
    val domDiscrete = colDom != null && colDom.toHashSet().size == g.n
    val adjSorted = if (autPrune) Array(g.n) { g.adj[it].copyOf().also { a -> a.sort() } } else null
    fun leafAutomorphism(colImg: LongArray): IntArray? {
        if (!domDiscrete) return null
        val at = HashMap<Long, Int>(g.n * 2); for (v in 0 until g.n) if (at.put(colImg[v], v) != null) return null
        val phi = IntArray(g.n) { v -> at[colDom!![v]] ?: return null }
        for (u in 0 until g.n) { if (seed0!![phi[u]] != seed0[u]) return null; val au = adjSorted!![phi[u]]; if (au.size != g.adj[u].size) return null
            for (w in g.adj[u]) if (java.util.Arrays.binarySearch(au, phi[w]) < 0) return null }
        return phi
    }
    // SERIES_DERIVE: full maps of V for every element of T_C (when the leaves are discrete on V), for deriving other classes
    lastFullMaps = null
    // SERIES_TCGROUP: only generators are needed -- no per-leaf full maps of V, and a leaf is stored only if it is not
    // already in the group generated by the stored leaves (A5-K33 on the Xeon: 21,600-point leaves exhausted the heap)
    val tcGroupMode = autPrune && System.getenv("SERIES_TCGROUP") == "1"
    var tcLeafGrp: PermGroup? = null; val tcLeafGens = ArrayList<IntArray>(); var tcLeafCount = 0L
    var fullOk = autPrune && domDiscrete && !tcGroupMode
    val leafFull = LinkedHashMap<List<Int>, IntArray>()
    fun fullMapOf(colImg: LongArray): IntArray? {
        val at = HashMap<Long, Int>(g.n * 2); for (v in 0 until g.n) if (at.put(colImg[v], v) != null) return null
        return IntArray(g.n) { v -> at[colDom!![v]] ?: return null }
    }
    fun orbitReps(fixed: List<Int>): IntArray? {
        val fix = gens.filter { h -> fixed.all { h[it] == it } }; if (fix.isEmpty()) return null
        val par = IntArray(g.n) { it }
        fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
        for (h in fix) for (v in 0 until g.n) { val a = find(v); val b = find(h[v]); if (a != b) par[maxOf(a, b)] = minOf(a, b) }
        return IntArray(g.n) { find(it) }
    }
    val nodesAt = LongArray(depth + 1); val deadAt = LongArray(depth + 1)   // diagnostic per depth (SERIES_AUTPRUNE log line)
    // SERIES_TCCERT=1 (2026-10-17, CONJECTURE_11.1_SPEC goal 3; needs SERIES_AUTPRUNE): early-stop certificate.
    // H = <verified automorphisms restricted to C> <= T_C. Every element of T_C maps base point d into a cell of the
    // size it has on the identity branch (admissible prefixes have the same sorted colouring), so |T_C| <= prod_d cell_d.
    // If the orbit of base point d under H_(b_0..b_{d-1}) IS that cell for every d, then |H| = prod_d cell_d >= |T_C|,
    // hence H = T_C: the enumeration stops and the closure below produces H. Sound without Conjecture 11.1.
    // SERIES_TCCERT=2: H also generated by the LEAVES found (maps of C in T_C). On CFI-type graphs T_C is larger than the
    // restriction of Aut(G), so mode 1 can never fire there; mode 2 can, but H <= T_C then needs T_C to be a group, i.e.
    // CONJECTURE 11.1: results in this mode are CONDITIONAL (logged TCCERT2), for measuring what the conjecture buys.
    val tcMode = if (autPrune) (System.getenv("SERIES_TCCERT")?.toIntOrNull() ?: 0) else 0
    val tcCert = tcMode >= 1
    // SERIES_TCPRUNE=1 (2026-10-17, CONJECTURE_11.1_SPEC goal 3; needs SERIES_AUTPRUNE): prune with L = <K|_C, leaf maps>.
    // CONDITIONAL on the first part of Conjecture 11.1 (T_C is a group): then L <= T_C, and the leaves below prefix
    // t.x are sigma o (leaves below t.y) for any sigma in L fixing t pointwise with sigma(y) = x, so the child x is
    // skipped when an explored sibling lies in its orbit under the pointwise stabiliser L_(t) (Schreier-Sims on C), and
    // the closure of the explored leaves under L is T_C. Dead subtrees map to dead subtrees by the same argument, which
    // is what AUTPRUNE cannot do on CFI-type classes (T_C larger than Aut(G)|_C). Logged TCPRUNE (CONDITIONAL).
    val tcPrune = autPrune && System.getenv("SERIES_TCPRUNE") == "1"
    // stabiliser pruning with the VERIFIED automorphisms only (2026-10-17, A5-K33): as TCPRUNE but L = K|_C, sound
    // without any conjecture (K <= Aut). On in SERIES_TCGROUP mode; AUTPRUNE alone keeps its generator-fixing rule.
    val stabPruneK = autPrune && !tcPrune && System.getenv("SERIES_TCGROUP") == "1"
    val leafGensC = ArrayList<IntArray>()
    var leafGroup: PermGroup? = null   // TCPRUNE: <leaf maps>, for discarding leaves already generated
    var genCCache: List<IntArray> = emptyList(); var genCCount = -1
    fun lGensC(): List<IntArray> {
        if (gens.size != genCCount) { genCCache = gens.map { h -> IntArray(c.size) { j -> posIn[h[c[j]]] } }.filter { !Perms.isId(it) }; genCCount = gens.size }
        return genCCache + leafGensC
    }
    var tcPruneRebuilds = 0
    var leafGensUsed = 0   // TCPRUNE certificate: leaf generators present when pruning orbits were computed (a prefix of leafGensC)
    fun orbitRepsC(tuple: List<Int>): IntArray? {   // orbits of L_(tuple) on positions of C
        val lg = lGensC(); if (lg.isEmpty()) return null
        leafGensUsed = maxOf(leafGensUsed, leafGensC.size)
        val tp = IntArray(tuple.size) { posIn[tuple[it]] }
        val stab = if (tp.isEmpty()) lg else PermGroup.of(c.size, lg, tp).stabiliserGens(tp.size)
        tcPruneRebuilds++
        if (stab.isEmpty()) return null
        return Perms.orbits(c.size, stab)
    }
    var certH: List<IntArray>? = null
    val bpos = IntArray(depth) { posIn[base[it]] }
    val cellSize = IntArray(depth) { d -> if (d == 0) c.size else { val w = prefCol[d - 1][bpos[d]]; prefCol[d - 1].count { it == w } } }
    var certGens = -1
    fun certified(): Boolean {
        val total = gens.size + (if (tcMode == 2) leafGensC.size else 0)
        if (!tcCert || total == 0 || total == certGens) return false
        certGens = total
        val genC = (gens.map { h -> IntArray(c.size) { j -> posIn[h[c[j]]] } } + (if (tcMode == 2) leafGensC else emptyList())).filter { !Perms.isId(it) }
        if (genC.isEmpty()) return false
        val hg = PermGroup.of(c.size, genC, bpos)
        for (d in 0 until depth) {
            val lv = hg.levels.getOrNull(d)
            val orb = if (lv != null && lv.point == bpos[d]) lv.orbit.size else 1
            if (orb != cellSize[d]) return false
        }
        println("TCCERT${if (tcMode == 2) "2 (CONDITIONAL on Conjecture 11.1)" else ""} class=${c.size} base=$depth certified after $nodes nodes: |H| = ${hg.order} = prod cells ${cellSize.toList()}")
        certH = genC
        return true
    }
    class CertStop : RuntimeException(null, null, false, false)
    // SERIES_TCPROBE=1 (2026-10-17): unconditional test of Conjecture 11.1 part 1 on a fully enumerated class.
    // T_C is a subset of <T_C>; T_C is a group iff |<T_C>| = |T_C|. Logged TCPROBE ... group=true|false.
    fun probe(res: List<List<Int>>): List<List<Int>> {
        if (System.getenv("SERIES_TCPROBE") != "1" || res.isEmpty()) return res
        var grp: PermGroup? = null; val gl = ArrayList<IntArray>()
        for (l in res) { val a = IntArray(c.size) { l[it] }; if (Perms.isId(a) || grp?.contains(a) == true) continue; gl.add(a); grp = PermGroup.of(c.size, gl) }
        val ord = grp?.order ?: java.math.BigInteger.ONE
        val prod = cellSize.fold(java.math.BigInteger.ONE) { x, y -> x.multiply(java.math.BigInteger.valueOf(y.toLong())) }
        println("TCPROBE class=${c.size} base=$depth |T_C|=${res.size} |<T_C>|=$ord prodCells=$prod group=${ord == java.math.BigInteger.valueOf(res.size.toLong())} gens=${gl.size}")
        return res
    }
    // SERIES_PROGRESS=S (2026-10-17, A5-cube hang on the Xeon): one line every S seconds from inside the search
    val progressMs = (System.getenv("SERIES_PROGRESS")?.toLongOrNull() ?: 0L) * 1000; var nextProgress = System.currentTimeMillis() + progressMs
    val t0Search = System.currentTimeMillis()
    // SERIES_NOGOOD_DIAG=N (2026-10-17, A5-cube): for the first N dead prefixes of length >= 3, the smallest subset S of
    // the prefix positions (containing the last one, |S| <= 4) whose sub-assignment b_S -> x_S already fails the
    // refinement comparison on C. Such a failure excludes every AUTOMORPHISM mapping b_S to x_S (refinement is
    // equivariant), so S would be a reusable nogood. Histogram printed at the end of the class (NOGOOD line).
    val nogoodDiag = System.getenv("SERIES_NOGOOD_DIAG")?.toIntOrNull() ?: 0
    var nogoodSeen = 0; val nogoodHist = IntArray(6); val idSub = HashMap<List<Int>, Pair<Int, List<Long>>>()
    fun subFails(S: List<Int>, tuple: List<Int>): Boolean {
        val (t, want) = idSub.getOrPut(S) { val sd = seedFor(S.map { base[it] }); val tt = hashWlStableRound(g, sd, cap)
            val cc = hashWlRounds(g, sd, tt); tt to c.map { cc[it] }.sorted() }
        val cc = hashWlRounds(g, seedFor(S.map { tuple[it] }), t)
        return c.map { cc[it] }.sorted() != want
    }
    // SERIES_NOGOOD=1 (2026-10-17, A5-cube: 294 of 300 dead prefixes fail on a 3-point sub-assignment). At a dead prefix
    // x of length d >= 3, find positions i < j < d-1 such that (b_i, b_j, b_{d-1}) -> (x_i, x_j, x_{d-1}) fails the
    // refinement comparison on C, and store it. A node whose prefix contains a stored triple is skipped before refining.
    // Sound for Aut(G, baseline) WITHOUT any conjecture: refinement is equivariant, so no automorphism maps b_S to x_S,
    // and no automorphism's leaf lies below; the skipped leaves are only maps outside Aut|_C. <T_C> as computed still
    // contains Aut|_C (TCGROUP: Aut = Stab_P(E) unchanged; TCCERTK and the early stop argue with automorphisms only).
    val nogoodOn = autPrune && System.getenv("SERIES_NOGOOD") == "1"
    val nogoods = HashSet<List<Int>>(); var nogoodPruned = 0L; var nogoodProbes = 0L; var nogoodMisses = 0L
    fun nogoodHit(tuple: List<Int>): Boolean {
        val d = tuple.size - 1; if (d < 2) return false
        for (i in 0 until d) for (j in i + 1 until d) if (listOf(i, tuple[i], j, tuple[j], d, tuple[d]) in nogoods) return true
        return false
    }
    fun nogoodLearn(tuple: List<Int>) {
        val d = tuple.size - 1
        for (i in 0 until d) for (j in i + 1 until d) { nogoodProbes++
            if (subFails(listOf(i, j, d), tuple)) { nogoods.add(listOf(i, tuple[i], j, tuple[j], d, tuple[d])); return } }
        nogoodMisses++
    }
    fun nogoodProbe(tuple: List<Int>) {
        if (nogoodSeen >= nogoodDiag) return; nogoodSeen++
        if (nogoodSeen == nogoodDiag) println("NOGOOD class=${c.size} base=$depth (sample complete) " +
            "smallest failing sub-assignment size 1..4 = ${nogoodHist.drop(1).take(4)}, none <= 4: ${nogoodHist[0]}")
        val last = tuple.size - 1; val others = (0 until last).toList()
        for (k in 0..3) {
            val combos = if (k == 0) listOf(emptyList()) else others.combinations(k)
            if (combos.any { subFails(it + last, tuple) }) { nogoodHist[k + 1]++; return }
        }
        nogoodHist[0]++   // no conflict of size <= 4
    }
    fun dfs(tuple: MutableList<Int>) {
        val d = tuple.size
        if (progressMs > 0 && System.currentTimeMillis() > nextProgress) { nextProgress = System.currentTimeMillis() + progressMs
            println("PROGRESS class=${c.size} base=$depth ${(System.currentTimeMillis() - t0Search) / 1000}s nodes=$nodes leaves=${if (tcGroupMode) tcLeafCount else perms.size.toLong()} gens=${gens.size} leafGens=${leafGensC.size} skipped=$autPruneSkipped " +
                "prefix=${tuple.size} nogoods=${nogoods.size}/${nogoodPruned} nodesAt=${nodesAt.toList()} deadAt=${deadAt.toList()} cells=${cellSize.toList()}") }
        if (nogoodOn && nogoodHit(tuple)) { nogoodPruned++; return }
        if (autPrune) nodesAt[d]++
        if (overBudget(deadline)) throw StopReason("STOP_TIME", "time budget exceeded while building candidates for a class of size ${c.size} (base length $depth)")
        if (++nodes > candidateNodeCap) throw StopReason("STOP_CANDIDATE_NODES", "class of size ${c.size}: more than $candidateNodeCap partial candidate maps (base length $depth)")
        if (perms.size > maxCandidates) throw StopReason("STOP_TOO_MANY_CANDIDATES", "class of size ${c.size}: more than $maxCandidates candidate restrictions (base length $depth)")
        if (d > 0) {
            val col = hashWlRounds(g, seedFor(tuple), prefT[d - 1]); val onC = LongArray(c.size) { col[c[it]] }
            if (!onC.copyOf().also { it.sort() }.contentEquals(sortedPref[d - 1]) || (admitV && !col.copyOf().also { it.sort() }.contentEquals(prefSortedV[d - 1]))) {
                excludedCounter[0]++; if (autPrune) deadAt[d]++
                if (nogoodDiag > 0 && d >= 3) nogoodProbe(tuple)
                if (nogoodOn && d >= 3) nogoodLearn(tuple); return }
            if (d == depth) {
                val where = HashMap<Long, Int>().apply { onC.forEachIndexed { i, x -> put(x, i) } }
                val pl = List(c.size) { i -> where.getValue(prefCol[depth - 1][i]) }
                if (tcGroupMode) { tcLeafCount++; val a = IntArray(c.size) { pl[it] }
                    if (perms.isEmpty() || (!Perms.isId(a) && tcLeafGrp?.contains(a) != true)) { perms.add(pl)
                        if (!Perms.isId(a)) { tcLeafGens.add(a); tcLeafGrp = PermGroup.of(c.size, tcLeafGens) } } }
                else perms.add(pl)
                if (tcMode == 2) { val a = IntArray(c.size) { pl[it] }; if (!Perms.isId(a)) leafGensC.add(a) }
                else if (tcPrune) { val a = IntArray(c.size) { pl[it] }
                    if (!Perms.isId(a) && leafGroup?.contains(a) != true) { leafGensC.add(a); leafGroup = PermGroup.of(c.size, leafGensC) } }
                if (fullOk) { val m = fullMapOf(col); if (m == null) fullOk = false else leafFull.putIfAbsent(pl, m) }
                if (autPrune) leafAutomorphism(col)?.let { phi -> if ((0 until g.n).any { phi[it] != it }) { gens.add(phi); autPruneGens++ } }
                if (tcCert && certified()) throw CertStop()
                return
            }
            val want = prefCol[d - 1][posIn[base[d]]]
            val explored = ArrayList<Int>(); var nGen = -1; var reps: IntArray? = null
            for (i in c.indices) if (onC[i] == want && c[i] !in tuple) {
                if ((tcPrune || stabPruneK) && explored.isNotEmpty()) {
                    val tot = gens.size + leafGensC.size
                    if (tot != nGen) { reps = orbitRepsC(tuple); nGen = tot }   // positions of C
                    val r = reps; if (r != null && explored.any { r[posIn[it]] == r[i] }) { autPruneSkipped++; continue }
                } else if (autPrune && explored.isNotEmpty()) {
                    if (gens.size != nGen) { reps = orbitReps(tuple); nGen = gens.size }   // refresh when K grew
                    val r = reps; if (r != null && explored.any { r[it] == r[c[i]] }) { autPruneSkipped++; continue }
                }
                explored.add(c[i]); tuple.add(c[i]); dfs(tuple); tuple.removeAt(tuple.size - 1)
            }
        } else {
            val explored = ArrayList<Int>(); var nGen = -1; var reps: IntArray? = null
            for (s0 in c) {
                if ((tcPrune || stabPruneK) && explored.isNotEmpty()) {
                    val tot = gens.size + leafGensC.size
                    if (tot != nGen) { reps = orbitRepsC(emptyList()); nGen = tot }
                    val r = reps; if (r != null && explored.any { r[posIn[it]] == r[posIn[s0]] }) { autPruneSkipped++; continue }
                } else if (autPrune && explored.isNotEmpty()) {
                    if (gens.size != nGen) { reps = orbitReps(emptyList()); nGen = gens.size }
                    val r = reps; if (r != null && explored.any { r[it] == r[s0] }) { autPruneSkipped++; continue }
                }
                explored.add(s0); tuple.add(s0); dfs(tuple); tuple.removeAt(tuple.size - 1)
            }
        }
    }
    val dead0 = excludedCounter[0]
    if (tcCert && certified()) { perms.add(List(c.size) { it }); fullOk = false }
    else try { dfs(mutableListOf()) } catch (e: CertStop) { perms.add(List(c.size) { it }); fullOk = false }   // identity leaf: closure under H = T_C; no full maps for derive
    if (autPrune) println("AUTPRUNE class=${c.size} base=$depth nodes=$nodes dead=${excludedCounter[0] - dead0} leaves=${perms.size} gens=${gens.size} skipped=$autPruneSkipped domDiscrete=$domDiscrete")
    if (autPrune) println("AUTPRUNE   per depth (1..$depth): nodes=${nodesAt.drop(1)} dead=${deadAt.drop(1)}")
    if (nogoodOn) println("NOGOODS class=${c.size} base=$depth learned=${nogoods.size} probes=$nogoodProbes misses=$nogoodMisses pruned=$nogoodPruned")
    if (nogoodDiag > 0) println("NOGOOD class=${c.size} base=$depth probed=$nogoodSeen dead prefixes: smallest failing sub-assignment size 1..4 = ${nogoodHist.drop(1).take(4)}, none <= 4: ${nogoodHist[0]}")
    if (tcPrune) println("TCPRUNE (${if (admitV) "unconditional: admissibility on V, Theorem T" else "CONDITIONAL on Conjecture 11.1"}) class=${c.size} leafGens=${leafGensC.size} |<leaves>|=${leafGroup?.order ?: 1} stabiliserComputations=$tcPruneRebuilds cells=${cellSize.toList()} prodCells=${cellSize.fold(java.math.BigInteger.ONE) { x, y -> x.multiply(java.math.BigInteger.valueOf(y.toLong())) }}")
    if (tcPrune && leafGensC.isNotEmpty()) fullOk = false   // closure uses leaf maps of C: no full maps of V
    // SERIES_GENAUT=1: leaves discrete on V => Aut(G, baseline) = <verified leaf automorphisms> (IR correctness, see the
    // series body); the closure (element list) is not needed, so it is skipped -- no 20,000 cap, no element lists
    // SERIES_TCGROUP=1 (2026-10-17, CONJECTURE_11.1_SPEC point 4): no closure, no listing. <T_C> = <explored leaves,
    // K|_C, leaf maps> as generators. Without TCPRUNE the explored leaves and K|_C generate <T_C>, which contains T_C and
    // hence Aut(G)|_C unconditionally; with TCPRUNE that holds if T_C is a group (Conjecture 11.1 part 1).
    lastTcGens = null; lastTcConditional = tcPrune && !admitV
    // early stop (2026-10-17, A5-K33 on the Xeon): without TCPRUNE, a class whose leaves are discrete on V makes the
    // generator shortcut valid (SERIES_GENAUT: Aut(G) = <verified leaf automorphisms>, unconditional), so with
    // SERIES_GENAUT=1 the TCGROUP branch steps aside and the series body returns EXACT after this class
    val genautHere = !tcPrune && domDiscrete && System.getenv("SERIES_GENAUT") == "1"
    if (autPrune && System.getenv("SERIES_TCGROUP") == "1" && !genautHere) {
        val cand = gens.map { h -> IntArray(c.size) { j -> posIn[h[c[j]]] } } + leafGensC + perms.map { l -> IntArray(c.size) { l[it] } }
        var grp: PermGroup? = null; val gl = ArrayList<IntArray>()
        for (a in cand) { if (Perms.isId(a) || grp?.contains(a) == true) continue; gl.add(a); grp = PermGroup.of(c.size, gl) }
        lastTcGens = gl; lastFullMaps = null; lastGenAutOk = false
        // conditional early stop (2026-10-17, A5-K33 OOM on the class of 21,600): leaves discrete on V, and the verified
        // automorphisms K restricted to C generate a group as large as <T_C>. If T_C is a group (Conjecture 11.1 part 1),
        // Aut|_C <= T_C = <T_C> = <K|_C> <= Aut|_C, and the restriction to C is faithful (the base lies in C and its
        // leaves are discrete on V), so Aut(G, baseline) = <K>: the remaining classes need no search.
        lastTcKStop = false
        // TCCERTK (2026-10-17, Theorem A, sound WITHOUT the conjecture): every pruning element sigma was taken from
        // <K|_C, leaf generators used so far>. If those leaf generators lie in <K|_C> (K = verified automorphisms of G),
        // sigma = k|_C for an automorphism k of (G, baseline) fixing the prefix t with k(y) = x; refinement is equivariant
        // under k, so the subtree at t.x is k applied to the subtree at t.y and its leaves are k|_C o (leaves at t.y).
        // By induction on the depth, T_C is contained in <K|_C> o (explored leaves), contained in <T_C> as computed:
        // the class result is unconditional.
        val kC = gens.map { h -> IntArray(c.size) { j -> posIn[h[c[j]]] } }.filter { !Perms.isId(it) }
        val kGrpC = if (kC.isEmpty()) null else PermGroup.of(c.size, kC)
        if (tcPrune) {
            val used = leafGensC.take(leafGensUsed)
            val cert = used.all { kGrpC?.contains(it) == true }
            if (cert) lastTcConditional = false
            println("TCCERTK class=${c.size} leaf generators used for pruning ${used.size} of ${leafGensC.size}, |<K|_C>| = ${kGrpC?.order ?: 1}: " +
                if (cert) "all in <K|_C> -> class result UNCONDITIONAL" else "${used.count { kGrpC?.contains(it) != true }} not in <K|_C> -> " +
                if (admitV) "certificate not needed: unconditional by admissibility on V (Theorem T)" else "CONDITIONAL on Conjecture 11.1")
        }
        // early stop: |<K|_C>| = |<T_C>| puts every leaf generator in <K|_C>, so TCCERTK holds and, with the restriction
        // to C faithful, Aut|_C <= T_C <= <K|_C> gives Aut(G, baseline) = <K>, unconditionally
        if (tcPrune && domDiscrete && kGrpC != null && grp != null && kGrpC.order == grp.order) { lastTcKStop = true
            println("TCGROUP early stop (unconditional, TCCERTK): |<K|_C>| = |<T_C>| = ${grp.order}, leaves discrete on V") }
        println("TCGROUP${if (lastTcConditional) " (CONDITIONAL on Conjecture 11.1)" else ""} class=${c.size} base=$depth nodes=$nodes leaves=${if (tcGroupMode) tcLeafCount else perms.size.toLong()} stored=${perms.size} |<T_C>|=${grp?.order ?: 1} gens=${gl.size}")
        return perms.distinct()
    }
    lastGenAutOk = autPrune && !tcPrune && domDiscrete && System.getenv("SERIES_GENAUT") == "1"
    if (lastGenAutOk) { println("GENAUT class=${c.size} base=$depth explored leaves=${perms.size} generators=${gens.size}"); return perms.distinct() }   // not probed: leaves only
    certH?.let { hg ->   // certified: T_C = H, listed as the closure of the identity under H's generators
        val all = LinkedHashSet<List<Int>>(); val q = ArrayDeque<List<Int>>(); val id0 = List(c.size) { it }; all.add(id0); q.add(id0)
        while (q.isNotEmpty()) { val sgm = q.removeFirst()
            for (k in hg) { val t = List(c.size) { i -> k[sgm[i]] }; if (all.add(t)) { q.add(t)
                if (all.size > maxCandidates) throw StopReason("STOP_TOO_MANY_CANDIDATES", "class of size ${c.size}: more than $maxCandidates candidate restrictions (certified H, base length $depth)") } } }
        println("TCCERT   |T_C| = |H| = ${all.size}")
        return probe(all.toList())
    }
    if (!autPrune || (gens.isEmpty() && leafGensC.isEmpty())) { val res = perms.distinct(); if (fullOk) lastFullMaps = res.map { leafFull.getValue(it) }; return probe(res) }
    // closure of the explored leaves under K|_C (left multiplication): the full T_C. TCPRUNE: under L = <K|_C, leaves>
    val genC = gens.map { h -> IntArray(c.size) { j -> posIn[h[c[j]]] } } + (if (tcPrune) leafGensC else emptyList())
    val all = LinkedHashSet<List<Int>>(perms); val queue = ArrayDeque(all.toList())
    val fullOf = if (fullOk) HashMap<List<Int>, IntArray>(leafFull) else null
    while (queue.isNotEmpty()) { val sgm = queue.removeFirst()
        for ((gi, k) in genC.withIndex()) { val t = List(c.size) { i -> k[sgm[i]] }; if (all.add(t)) { queue.add(t)
            if (fullOf != null) { val hf = gens[gi]; val fs = fullOf.getValue(sgm); fullOf[t] = IntArray(g.n) { v -> hf[fs[v]] } }
            if (all.size > maxCandidates) throw StopReason("STOP_TOO_MANY_CANDIDATES", "class of size ${c.size}: more than $maxCandidates candidate restrictions (closure, base length $depth)") } } }
    if (fullOf != null) lastFullMaps = all.map { fullOf.getValue(it) }
    println("AUTPRUNE   closure |T_C|=${all.size}")
    return probe(all.toList())
}

/**
 * Isomorphism-invariant candidate restrictions (Christos, 2026-09-28: a solver STOP must not depend on vertex
 * numbering, so it can serve as a slice invariant without Traces). [candidateRestrictions] starts its base at the
 * lowest-numbered member and extends it with the lowest-numbered member of the first split block; on had-sw-20's
 * slice graphs that made the outcome (EXACT vs STOP_NOT_A_GROUP) differ between isomorphic copies.
 *
 * Here the base FAMILY is canonical: the first base vertex ranges over all of C, and each extension ranges over all
 * members of the first non-singleton block in canonical colour order (the hash colours are canonical functions of
 * (g, seed) up to isomorphism). T_C is computed for every sequence of the family, as a set of vertex maps of C; if
 * the sets differ the class stops with STOP_BASE_DEPENDENT. Every stop condition (family size, base length,
 * candidate count, DFS nodes, disagreement) is a function of the graph up to isomorphism. Polynomial for fixed caps.
 */
internal fun SeriesSolver.candidateRestrictionsInvariant(g: Graph, c: IntArray, seedFor: (List<Int>) -> LongArray, posIn: IntArray, cap: Int,
                                           excludedCounter: IntArray, maxBase: Int, maxCandidates: Int): List<List<Int>> {
    val familyCap = maxOf(64, 4 * c.size)
    val family = mutableListOf<List<Int>>()
    fun grow(base: List<Int>) {
        val sd = seedFor(base); val t = hashWlStableRound(g, sd, cap); val col = hashWlRounds(g, sd, t)
        val blocks = c.indices.groupBy { col[c[it]] }
        if (blocks.values.all { it.size == 1 }) {
            family.add(base)
            if (family.size > familyCap) throw StopReason("STOP_BASE_FAMILY", "class of size ${c.size}: more than $familyCap canonical base sequences")
            return
        }
        if (base.size >= maxBase) throw StopReason("STOP_BASE_TOO_LONG(>$maxBase)", "class of size ${c.size}: individualising $maxBase base vertices does not split it")
        val next = blocks.entries.filter { it.value.size > 1 }.minBy { it.key }.value
        for (i in next) grow(base + c[i])
    }
    for (b in c) grow(listOf(b))
    lastBaseLen = family.maxOf { it.size }
    var tc: Set<List<Int>>? = null
    for (beta in family) {
        val t = candidatesForBase(g, c, seedFor, posIn, cap, excludedCounter, beta, maxCandidates).toSet()
        if (tc == null) tc = t
        else if (t != tc) throw StopReason("STOP_BASE_DEPENDENT", "class of size ${c.size}: candidate sets differ between canonical base sequences (|T| ${tc.size} vs ${t.size})")
    }
    return tc!!.toList()
}

/** The DFS of [candidateRestrictions] for a GIVEN base sequence [base] (all members of [c]); same exclusion rule. */
internal fun SeriesSolver.candidatesForBase(g: Graph, c: IntArray, seedFor: (List<Int>) -> LongArray, posIn: IntArray, cap: Int,
                              excludedCounter: IntArray, base: List<Int>, maxCandidates: Int): List<List<Int>> {
    val prefT = ArrayList<Int>(); val prefCol = ArrayList<LongArray>()
    for (k in 1..base.size) {
        val sd = seedFor(base.subList(0, k)); val t = hashWlStableRound(g, sd, cap); val col = hashWlRounds(g, sd, t)
        prefT.add(t); prefCol.add(LongArray(c.size) { col[c[it]] })
    }
    val depth = base.size
    val sortedPref = prefCol.map { it.copyOf().also { a -> a.sort() } }
    val perms = mutableListOf<List<Int>>()
    var nodes = 0L
    fun dfs(tuple: MutableList<Int>) {
        val d = tuple.size
        if (++nodes > candidateNodeCap) throw StopReason("STOP_CANDIDATE_NODES", "class of size ${c.size}: more than $candidateNodeCap partial candidate maps (base length $depth)")
        if (perms.size > maxCandidates) throw StopReason("STOP_TOO_MANY_CANDIDATES", "class of size ${c.size}: more than $maxCandidates candidate restrictions (base length $depth)")
        if (d > 0) {
            val col = hashWlRounds(g, seedFor(tuple), prefT[d - 1]); val onC = LongArray(c.size) { col[c[it]] }
            if (!onC.copyOf().also { it.sort() }.contentEquals(sortedPref[d - 1])) { excludedCounter[0]++; return }
            if (d == depth) {
                val where = HashMap<Long, Int>().apply { onC.forEachIndexed { i, x -> put(x, i) } }
                perms.add(List(c.size) { i -> where.getValue(prefCol[depth - 1][i]) }); return
            }
            val want = prefCol[d - 1][posIn[base[d]]]
            for (i in c.indices) if (onC[i] == want && c[i] !in tuple) { tuple.add(c[i]); dfs(tuple); tuple.removeAt(tuple.size - 1) }
        } else for (s0 in c) { tuple.add(s0); dfs(tuple); tuple.removeAt(tuple.size - 1) }
    }
    dfs(mutableListOf())
    return perms.distinct()
}
