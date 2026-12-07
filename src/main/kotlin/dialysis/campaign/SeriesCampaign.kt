package dialysis.campaign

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
import dialysis.solver.*
import dialysis.util.GraphIO
import java.io.File

/** Entry points of the series solver and the Luks routes (`java -jar dialysis-paper3.jar series` / `run SeriesCampaign <method>`). */
open class SeriesCampaign : SeriesSolver() {
    /**
     * Parity-equation campaign over one cfi-rigid family (env FAMILY, e.g. "r2"; CAP = max effective n,
     * default 5000; OUT = CSV path, appended). Instances sorted by size, bipartite first (sd(G) if
     * needed). Traces cross-check (uncoloured |Aut|) for n <= 2000 on a separate thread with a 60 s
     * timeout; after one timeout, cross-checks are disabled for the rest of the family (a native
     * Traces call cannot be interrupted). One CSV row per instance, flushed immediately.
     */

    fun parityCampaign() {
        val family = System.getenv("FAMILY") ?: return
        val cap = System.getenv("CAP")?.toIntOrNull() ?: 5000
        val out = File(System.getenv("OUT") ?: File(System.getProperty("java.io.tmpdir"), "parity_campaign.csv").path)
        val dir = File(System.getenv("DIR")?.let { "graphs/$it" } ?: "graphs/cfi-rigid-$family")
        val filesAll = dir.walkTopDown().filter { it.isFile && !it.name.startsWith(".") }.mapNotNull { f ->
            try { val h = f.bufferedReader().use { it.readLine() }?.trim()?.split(Regex("\\s+")) ?: return@mapNotNull null
                  if (h.size < 4 || h[0] != "p") null else Triple(f, h[2].toInt(), h[3].toInt()) } catch (e: Exception) { null }
        }.sortedWith(compareBy({ it.second }, { it.first.name })).toList()
        val lim = System.getenv("LIMIT")?.toIntOrNull()
        // 2026-10-01: INSTANCES (comma list) or INSTANCES_FILE (one name per line) restrict the run BEFORE any graph is
        // loaded -- the size filter below loads every candidate file, which a per-instance JVM must not pay each time
        val onlyList = (System.getenv("INSTANCES")?.split(",") ?: emptyList()) +
            (System.getenv("INSTANCES_FILE")?.let { File(it).readLines() } ?: emptyList())
        val onlySet = onlyList.map { it.trim() }.filter { it.isNotEmpty() }.toHashSet()
        val underCap = (if (onlySet.isEmpty()) filesAll else filesAll.filter { it.first.name in onlySet }).filter { (f, n0, m0) -> val g0 = GraphIO.loadDimacs(f.toPath()); (if (g0.bipartition() != null) n0 else n0 + m0) <= cap }
        val files = if (lim == null || underCap.size <= lim) underCap else (0 until lim).map { underCap[it * (underCap.size - 1) / (lim - 1)] }.distinct()
        val deadlineMs = System.getenv("DEADLINE_S")?.toLongOrNull()?.let { it * 1000 } ?: Long.MAX_VALUE
        val done = if (out.exists()) out.readLines().drop(1).map { it.split(",")[1] }.toHashSet() else hashSetOf()
        if (!out.exists()) out.writeText("family,instance,n_orig,m_orig,n,m,pi_classes,nonsingleton,class_sizes,T,excluded,unfaithful,not_group,non_subgroup,vars,eqs,aut_log2,traces_aut,agree,query,query_verdict,explicit_aut_ok,status,seconds,orbits,enumerated_auts,enumerated_all_verified,orbits_original,stop_detail,max_base,max_T,max_pair,dfs_nodes\n")
        val only: Set<String>? = onlySet.ifEmpty { null }
        var tracesDisabled = System.getenv("NO_TRACES") == "1"   // resume runs: an abandoned native Traces call can exhaust the memcap
        val pool = java.util.concurrent.Executors.newSingleThreadExecutor { r -> Thread(r).apply { isDaemon = true } }
        for ((f, n0, m0) in files) {
            if (f.name in done) continue
            if (only != null && only != setOf("") && f.name !in only) continue
            val g0 = GraphIO.loadDimacs(f.toPath())
            val eff = if (g0.bipartition() != null) g0.n else g0.n + g0.m
            if (eff > cap) continue
            val r = try { when (System.getenv("SOLVER")) {
                "gfp" -> parityEquationsGFp(f.path, null, null, quiet = true, crossCheck = false)
                "z3" -> parityEquationsZ3(f.path, null, null, quiet = true, crossCheck = false)
                "series" -> parityEquationsSeries(f.path, null, null, quiet = true, crossCheck = false)
                "seriespi" -> parityEquationsSeries(f.path, null, null, quiet = true, crossCheck = false, usePi = true)
                "seriescanon" -> parityEquationsSeries(f.path, null, null, quiet = true, crossCheck = false, computeOrbits = true, piCanonicalCopy = true)
                "seriesgen" -> parityEquationsSeries(f.path, null, null, quiet = true, crossCheck = false, computeOrbits = true, usePi = true, deadlineMs = deadlineMs)
                "seriesgenp" -> parityEquationsSeries(f.path, null, null, quiet = true, crossCheck = false, computeOrbits = true, usePi = true, deadlineMs = deadlineMs, generalPrimes = true)
                "seriesfull" -> {
                    fun series(usePiArg: Boolean, dlArg: Long) = parityEquationsSeries(f.path, null, null, quiet = true, crossCheck = false, computeOrbits = false,
                    // SERIES_COLOUR=wl1 (Christos, 2026-10-01): start from canonical 1-WL instead of PI -- enough on cfi-rigid
                    // t2/s2, where PI on sd(G) was nearly all of the time (t2-2880-01-1: PI 280 s, solve 2 s)
                    usePi = usePiArg, deadlineMs = dlArg, generalPrimes = true, cosetMode = true,
                    irFallback = System.getenv("IR_FALLBACK") != "0", maxCandidates = System.getenv("MAX_CAND")?.toIntOrNull() ?: 20_000,
                    // count budgets, env-overridable for large machines (2026-09-29): base length, DFS nodes, pair-table size
                    maxBase = System.getenv("MAX_BASE")?.toIntOrNull() ?: 12, maxNodes = System.getenv("MAX_NODES")?.toIntOrNull() ?: 200_000,
                    maxPairTable = System.getenv("MAX_PAIR")?.toLongOrNull() ?: 3_000_000L,
                    solveOnOriginal = System.getenv("ORIGINAL") != "0", nonSolvableStage = System.getenv("NONSOLV") != "0")
                    val colourMode = System.getenv("SERIES_COLOUR") ?: "pi"
                    if (colourMode != "auto") series(colourMode != "wl1", deadlineMs)
                    else {
                        // COLOUR=auto (2026-10-02, paper sec:when): probe from plain 1-WL; escalate to PI only when the solver
                        // stops because individualising a short base does not break a class (STOP_BASE_TOO_LONG) or on the
                        // budget; a STOP_TOO_MANY_CANDIDATES / not-solvable stop means genuine symmetry, where PI equals 1-WL
                        // in practice, so it goes to the chain without paying for PI. The decision and the probe time are
                        // recorded in stop_detail ("auto: ..."), seconds = probe + PI attempt.
                        val probeMs = System.getenv("PROBE_S")?.toLongOrNull()?.let { it * 1000 } ?: deadlineMs
                        val t0p = System.currentTimeMillis()
                        val r1 = series(false, probeMs)
                        val probeS = (System.currentTimeMillis() - t0p) / 1000.0
                        val escalate = r1.status.startsWith("STOP_BASE_TOO_LONG") || r1.status == "STOP_TIME"
                        if (r1.status == "EXACT") r1.also { it.stopDetail = "auto: 1-WL exact (probe ${probeS}s)" }
                        else if (!escalate) r1.also { it.stopDetail = "auto: 1-WL ${it.status} after ${probeS}s, no escalation | ${it.stopDetail}" }
                        else {
                            // 2026-10-02: compute PI first and compare its class count with refinement's (PI only splits classes
                            // of the stable colouring, so equal counts = equal partitions). Equal: a second solve would stop
                            // exactly as the probe did (same input, deterministic), so go to the chain at once -- on planes, ag,
                            // pg the probe stops on time and PI changes nothing (measured: pp lost 300 s per instance).
                            val t0pi = System.currentTimeMillis()
                            val piCol = try { piProjected(GraphIO.loadDimacs(f.toPath())) } catch (e: Throwable) { System.gc(); null }
                            val piCount = piCol?.toHashSet()?.size ?: -1
                            val piS = (System.currentTimeMillis() - t0pi) / 1000.0
                            if (piCount == r1.piClasses) r1.also { it.stopDetail = "auto: PI equals refinement ($piCount classes, ${piS}s), no second solve; 1-WL ${it.status} after ${probeS}s | ${it.stopDetail}"; it.seconds += piS }
                            else {
                                // PI can fail (out of memory on large dense graphs, e.g. had-sw-112): keep the probe's result then
                                val r2 = if (piCol == null) null else try { piOverride = piCol; series(true, deadlineMs) } catch (e: Throwable) { System.gc(); null } finally { piOverride = null }
                                if (r2 == null || r2.status.startsWith("ERROR")) r1.also { it.stopDetail = "auto: escalation to PI failed (${r2?.stopDetail ?: "out of memory"}), 1-WL ${it.status} after ${probeS}s | ${it.stopDetail}"; it.seconds += piS }
                                else r2.also { it.stopDetail = "auto: escalated to PI after 1-WL ${r1.status} in ${probeS}s" + (if (it.stopDetail.isNotBlank()) " | ${it.stopDetail}" else ""); it.seconds += probeS + piS }
                            }
                        }
                    }
                }
                else -> parityEquations(f.path, null, null, quiet = true, crossCheck = false) } } catch (e: Throwable) {
                // 2026-10-01: report the ROOT cause (an ExecutionException only wraps a worker thread's error) and the stack
                var root: Throwable = e; while (root.cause != null && root.cause !== root) root = root.cause!!
                System.err.println("ERROR on ${f.name}: ${e.javaClass.simpleName} <- root cause ${root.javaClass.name}: ${root.message}")
                root.printStackTrace()
                ParityResult().also { it.status = "ERROR_${e.javaClass.simpleName}"; it.stopDetail = "root cause ${root.javaClass.simpleName}: ${root.message?.take(200)}" } }
            var tracesAut = ""
            if (!tracesDisabled && r.status.startsWith("EXACT") && r.n in 1..2000) {
                val g = if (System.getenv("SOLVER") == "seriesfull" && System.getenv("ORIGINAL") != "0") GraphIO.loadDimacs(f.toPath()) else loadForTrace(f.path)
                val fut = pool.submit<Double> { traces.certifyAll(g, listOf(IntArray(g.n) { it }), getcanon = false).stats.autOrder }
                tracesAut = try { fut.get(60, java.util.concurrent.TimeUnit.SECONDS).toString() } catch (e: java.util.concurrent.TimeoutException) {
                    tracesDisabled = true; "TIMEOUT" }
            }
            val ourAut = r.autOrder ?: r.autLog2?.let { Math.pow(2.0, it.toDouble()) }
            val agree = if (ourAut != null && tracesAut.isNotEmpty() && tracesAut != "TIMEOUT")
                (Math.abs(ourAut - tracesAut.toDouble()) <= 1e-9 * maxOf(1.0, Math.abs(ourAut))).toString() else ""
            val row = listOf(family, f.name, n0, m0, r.n, r.m, r.piClasses, r.nonSingleton, "\"${r.classSizes}\"", r.tRounds, r.excluded, r.unfaithful,
                r.notGroup, r.nonSubgroup, r.nVars, r.nEqs, if (r.autStr.isNotEmpty()) r.autStr else (r.autLog2 ?: ""), tracesAut, agree, r.query, r.queryVerdict, r.explicitAutOk ?: "", r.status, r.seconds, r.orbits ?: "", r.enumeratedAuts, r.enumeratedAllVerified ?: "", r.orbitsOriginal ?: "", "\"" + r.stopDetail.replace("\"", "'") + "\"", r.maxBaseLen, r.maxT, r.maxPairTable, r.dfsNodes)
            out.appendText(row.joinToString(",") + "\n")
            println("CAMPAIGN $family ${f.name}: ${r.status} aut=2^${r.autLog2} traces=$tracesAut agree=$agree query=${r.query} ${r.queryVerdict} ${r.seconds}s")
        }
    }

    /** One instance, verbose: env ONE_PATH, ONE_ORIGINAL (default 1), ONE_DEADLINE_S (default 300). */
    fun seriesOne() {
        val path = System.getenv("ONE_PATH") ?: return
        val orig = System.getenv("ONE_ORIGINAL") != "0"
        val t0 = System.currentTimeMillis()
        val r = parityEquationsSeries(path, null, null, quiet = false, crossCheck = false, maxBase = (System.getenv("ONE_MAX_BASE")?.toIntOrNull() ?: 12), usePi = System.getenv("ONE_USE_PI") != "0", generalPrimes = true, cosetMode = true,
            irFallback = System.getenv("IR_FALLBACK") != "0", nonSolvableStage = System.getenv("NONSOLV") != "0", maxCandidates = (System.getenv("ONE_MAX_CAND")?.toIntOrNull() ?: 20_000), solveOnOriginal = orig, deadlineMs = (System.getenv("ONE_DEADLINE_S")?.toLongOrNull() ?: 300) * 1000)
        println("ONE $path original=$orig -> ${r.status} |Aut|=${r.autStr} vars=${r.nVars} ${r.stopDetail} (${(System.currentTimeMillis() - t0) / 1000.0}s)")
    }

    /**
     * Luks ablation (2026-10-12, FALLBACK_SPEC "do we need Babai's giant case?"): how many of OUR chain's roots does Luks
     * need before it stops meeting giant quotients? Env ABL_FILE: lines "path<TAB>r1,r2,..." (greedy roots, export_roots.py);
     * ABL_KS (default "0,1,2,3,4,6,8"): numbers of roots individualised. For each k: seed = uniform with the first k roots
     * as distinct singleton colours; the (D) route ([luksAutOf]) if an invariant cut exists, else the star route
     * ([luksStarAutOf], majority check off); prints ABL lines with the GIANTS counters, |Aut(G)_(roots)|, Traces' order on
     * the same partition (oracle, ABL_TRACES=1) and time.
     */
    fun luksAblation() {
        val lines = System.getenv("ABL_FILE")?.let { f -> File(f).readLines().filter { it.isNotBlank() } } ?: return
        val ks = (System.getenv("ABL_KS") ?: "0,1,2,3,4,6,8").split(",").map { it.trim().toInt() }
        val deadline = (System.getenv("LUKS_PIECE_S")?.toLongOrNull() ?: 300) * 1000
        for (line in lines) {
            val (path, rs) = line.split("\t".toRegex()).let { it[0] to (if (it.size > 1 && it[1].isNotBlank()) it[1].split(",").map { x -> x.toInt() } else emptyList()) }
            val name = File(path).name; val g = GraphIO.loadDimacs(File(path).toPath())
            for (k in ks) {
                if (k > rs.size) break
                val roots = rs.take(k)
                val seed = LongArray(g.n) { 0x1234567L }; roots.forEachIndexed { i, r -> seed[r] = 0x7000000L + i }
                val giants = ArrayList<String>()
                val logf: (String) -> Unit = { m -> if (m.startsWith("GIANTS")) giants.add(m.removePrefix("GIANTS ")) }
                val t0 = System.currentTimeMillis()
                var route = "D"
                var (aut, detail) = try { luksAutOf(g, seed, deadline, log = logf) } catch (e: Throwable) { System.gc(); null to "D: ${e.javaClass.simpleName} ${e.message ?: ""}" }
                if (aut == null && detail.startsWith("no edge class")) {
                    route = "star"
                    val r2 = try { luksStarAutOf(g, seed, deadline, log = logf) } catch (e: Throwable) { System.gc(); null to "star: ${e.javaClass.simpleName} ${e.message ?: ""}" }
                    aut = r2.first; detail = r2.second
                }
                val secs = (System.currentTimeMillis() - t0) / 1000.0
                val tr = if (System.getenv("ABL_TRACES") == "1") {
                    val cells = ArrayList<IntArray>(); roots.forEach { cells.add(intArrayOf(it)) }
                    val rest = (0 until g.n).filter { it !in roots }.toIntArray(); if (rest.isNotEmpty()) cells.add(rest)
                    "%.6g".format(traces.stats(g, cells).autOrder)
                } else "-"
                println("ABL $name k=$k route=$route ${if (aut == null) "FAILED(${detail.take(160)})" else "|Aut|=${aut.order}"} traces=$tr giants=[${giants.joinToString("; ")}] (${secs}s)")
            }
        }
    }

    /** Driver for [luksStarAutOf] (F2a gate): canonical 1-WL from a uniform seed; prints STARAUT lines with Traces' order
     *  (oracle). Env: INSTANCES_FILE, LUKS_PIECE_S (deadline per star, default 600), STAR_IGNORE_MAJORITY=1 (run anyway). */
    fun luksStarAut() {
        val files = System.getenv("INSTANCES_FILE")?.let { f -> File(f).readLines().filter { it.isNotBlank() } } ?: return
        val deadline = (System.getenv("LUKS_PIECE_S")?.toLongOrNull() ?: 600) * 1000
        for (path in files) {
            val name = File(path).name
            val g = GraphIO.loadDimacs(File(path).toPath())
            val t0 = System.currentTimeMillis()
            // STAR_SEED_ROOTS=v1,v2,... (0-based, 2026-11-17, Question G2* chain-first check): individualise these roots in the
            // seed, so the route computes the pointwise stabiliser Aut(G)_(roots) = the node A* hands over after them
            val seed = LongArray(g.n) { 0x1234567L }
            // STAR_COLOUR=pi (2026-11-21, Question G2* rerun with Pi): start from paper 4's Pi = initialPhase on G (not sd G),
            // class index in canonical colour order. STAR_ASTAR_ROOTS=1: compute A*'s chain phase here, from that colouring
            // (1-WL after each root, root = first vertex of the smallest non-singleton class, at most d = floor(L^1.5) roots,
            // the rule of scripts/xeon/g2star/astar_roots.py); discrete within d = clause 1 of (D_G*), no Luks step.
            val piMode = System.getenv("STAR_COLOUR") == "pi"
            if (piMode) {
                val tp = System.currentTimeMillis()
                val pi = piProjected(g)
                val keys = pi.map { it.serialize() }; val order = keys.toSortedSet().withIndex().associate { (i, k) -> k to i }
                for (v in 0 until g.n) seed[v] = 1L + order[keys[v]]!!
                println("STARPI $name n=${g.n} Pi classes=${order.size} (${(System.currentTimeMillis() - tp) / 1000.0}s)")
            }
            // STAR_PIECE_TYPES=1 (2026-11-23, route 3 against Johnson windows): gadgets as whole units. Invariant cut of the
            // start colouring -> pieces; isomorphism type of every piece (pieceIso, colours = the start colouring, so the
            // attachment vertices are marked); recolour every vertex by (colour, type of its piece); A* then starts from the
            // 1-WL refinement of that. Sound: Aut(G, seed) maps pieces to isomorphic pieces, so the new colouring is invariant.
            // STAR_SERIES_ORBITS=1 (2026-11-23, robust route 3): the series (parity) solver on the whole coloured graph; if it
            // returns EXACT, recolour by the orbits of Aut(G, seed) (then every class is an orbit: no loose giant can remain)
            if (System.getenv("STAR_SERIES_ORBITS") == "1") {
                val tq = System.currentTimeMillis()
                val ref = hashWlRounds(g, seed, hashWlStableRound(g, seed, g.n + 2))
                val res = parityAutFull(g, Array(g.n) { Content.Num(ref[it]) as Content }, deadlineMs = deadline)
                val gens = res.generators
                if (res.status == "EXACT" && gens != null) {
                    val orb = dialysis.group.Perms.orbits(g.n, gens)
                    for (v in 0 until g.n) seed[v] = mix64(seed[v] * 1_000_003L + orb[v])
                    val nOrb = (0 until g.n).map { orb[it] }.toHashSet().size
                    println("SERIESORBITS $name EXACT ${gens.size} generators, $nOrb orbits (${(System.currentTimeMillis() - tq) / 1000.0}s)")
                    System.getenv("STAR_REPORT_RANGE")?.split("-")?.let { (a, b) -> val sizes = (a.toInt()..b.toInt()).groupBy { orb[it] }.values.map { it.size }.sortedDescending()
                        println("SERIESORBITS $name range $a-$b: ${sizes.size} orbits, largest ${sizes.take(5)}") }
                } else println("SERIESORBITS $name ${res.status} ${res.stopDetail} (${(System.currentTimeMillis() - tq) / 1000.0}s)")
            }
            if (System.getenv("STAR_PIECE_TYPES") == "all") {
                val tq = System.currentTimeMillis()
                val (newSeed, info) = pieceTypeColouringAll(g, seed); for (v in 0 until g.n) seed[v] = newSeed[v]
                println("PIECETYPES $name all: $info (${(System.currentTimeMillis() - tq) / 1000.0}s)")
                // connector report (attack instances): class sizes among the given vertex range
                System.getenv("STAR_REPORT_RANGE")?.split("-")?.let { (a, b) -> val ids = (a.toInt()..b.toInt())
                    val sizes = ids.groupBy { seed[it] }.values.map { it.size }.sortedDescending()
                    println("PIECETYPES $name range $a-$b: ${sizes.size} classes, largest ${sizes.take(5)}") }
            }
            if (System.getenv("STAR_PIECE_TYPES") == "1") {
                val tq = System.currentTimeMillis()
                val r = pieceTypeColouring(g, seed)
                if (r == null) println("PIECETYPES $name no invariant cut")
                else { val (newSeed, info) = r; for (v in 0 until g.n) seed[v] = newSeed[v]
                    println("PIECETYPES $name $info (${(System.currentTimeMillis() - tq) / 1000.0}s)") }
            }
            var seedRoots: List<Int> = System.getenv("STAR_SEED_ROOTS")?.split(",")?.filter { it.isNotBlank() }?.map { it.trim().toInt() } ?: emptyList()
            if (System.getenv("STAR_ASTAR_ROOTS") == "1") {
                val d = Math.floor(Math.pow(Math.log(g.n.toDouble()) / Math.log(2.0), 1.5)).toInt()
                var cells = colorRefine1WL(g, Array(g.n) { Content.Num(seed[it]) as Content }).cells
                // STAR_ASTAR_RULE=paper3: the chain's default rule (dialysis.chain.nextRoot): smallest non-singleton class inside
                // the largest remainder part of the decomposition from the last root (largest class when the last decomposition
                // had no remainder), exactly as ChainEngine's loop without SC_ROOT / plane modes. Default: smallest class of G.
                // paper3text (2026-11-21): paper 3's fallback sentence read literally -- if the piece has no non-singleton class,
                // the SMALLEST class of G, even right after a decomposition with no remainder (ChainEngine takes the largest then)
                val textFallback = System.getenv("STAR_ASTAR_RULE") == "paper3text"
                val paper3Rule = System.getenv("STAR_ASTAR_RULE") == "paper3" || textFallback
                var part = IntArray(g.n) { it }; var generalPos = false
                val roots = ArrayList<Int>(); var cellsAtD = cells.size
                while (cells.size < g.n && roots.size < d + 1) {
                    val cid = IntArray(g.n); for ((i, c) in cells.withIndex()) for (v in c) cid[v] = i
                    val r = if (paper3Rule) dialysis.chain.nextRoot(g, LongArray(g.n) { cid[it].toLong() }, part,
                                generalPos && !(textFallback && part.none { v -> cells[cid[v]].size > 1 }))!!
                            else cells.filter { it.size > 1 }.minWith(compareBy<IntArray>({ it.size }, { it.min() })).min()
                    roots.add(r)
                    if (paper3Rule) {
                        val (sub, _) = g.induced(part); val local = part.indexOf(r)
                        val dec = dialysis.decomposition.dialysisPerSpec(sub, if (local >= 0) local else 0)
                        generalPos = dec.remainderComps.isEmpty()
                        part = dec.remainderComps.maxByOrNull { it.size }?.let { cc -> IntArray(cc.size) { part[cc[it]] } } ?: part
                    }
                    cells = colorRefine1WL(g, Array(g.n) { Content.Num(2L * cid[it] + if (it == r) 1 else 0) as Content }).cells
                    if (roots.size <= d) cellsAtD = cells.size
                }
                val disc = cells.size == g.n && roots.size <= d
                println("ASTAR $name colour=${if (piMode) "pi" else "uniform"} rule=${if (textFallback) "paper3text" else if (paper3Rule) "paper3" else "smallest"} d=$d roots=${if (disc) roots.size.toString() else ">$d"} clause1=${if (disc) "yes" else "no"} cellsAfterD=$cellsAtD roots=[${roots.take(d).joinToString(",")}]")
                if (disc) { println("STARAUT $name clause 1 holds (discrete after ${roots.size} <= $d roots): no Luks step"); continue }
                seedRoots = roots.take(d)
            }
            seedRoots.forEachIndexed { i, v -> seed[v] = 0x7000000L + i }
            val (aut, detail) = try { luksStarAutOf(g, seed, deadline) { println("STARAUT $name $it") } }
                catch (e: Exception) { null to "exception: ${e.javaClass.simpleName} ${e.message}" }
            val secs = (System.currentTimeMillis() - t0) / 1000.0
            if (aut != null) for (h in aut.generators) check((0 until g.n).all { u -> g.adj[u].all { x -> java.util.Arrays.binarySearch(g.adj[h[u]], h[x]) >= 0 } }) { "star: a generator is not an automorphism" }
            // (2026-11-26) STAR_DUMP_GENS=dir: the generators (one line of 0-based images each), the roots and the order, for an
            // independent check (automorphism, roots fixed, order of the generated group) when Traces does not finish
            System.getenv("STAR_DUMP_GENS")?.let { dir -> if (aut != null) java.io.File(dir, "$name.gens").printWriter().use { w ->
                w.println("n ${g.n} order ${aut.order} roots ${seedRoots.joinToString(",")}")
                for (h in aut.generators) w.println(h.joinToString(" ")) } }
            val tr = if (System.getenv("STAR_TRACES") == "0") Double.NaN else traces.stats(g, listOf(IntArray(g.n) { it })).autOrder
            val agree = aut != null && Math.abs(aut.order.toDouble() / tr - 1.0) < 1e-6
            println("STARAUT $name ${if (aut == null) "FAILED: $detail" else "|Aut| = ${aut.order} | $detail"} | Traces ${"%.6g".format(tr)} agree=$agree (${secs}s)")
        }
    }

    /** Driver for [luksAutOf] (canonical 1-WL from a uniform seed). Env: INSTANCES_FILE, LUKS_PIECE_S (solver deadline
     *  per representative, default 600). Prints LUKSAUT lines. */
    fun luksFullAut() {
        val files = System.getenv("INSTANCES_FILE")?.let { f -> File(f).readLines().filter { it.isNotBlank() } } ?: return
        val deadline = (System.getenv("LUKS_PIECE_S")?.toLongOrNull() ?: 600) * 1000
        for (path in files) {
            val name = File(path).name
            val g = GraphIO.loadDimacs(File(path).toPath())
            val rt = Runtime.getRuntime()
            fun memMb() = (rt.totalMemory() - rt.freeMemory()) / 1_048_576
            val memLog = System.getenv("LUKS_MEM") == "1"
            val (aut, detail) = try { luksAutOf(g, LongArray(g.n) { 0x1234567L }, deadline) { println("LUKSAUT $name ${if (memLog) "[heap ${memMb()}M] " else ""}$it") } }
                catch (e: Exception) { null to "exception: ${e.javaClass.simpleName} ${e.message}" }
            val tr = if (System.getenv("LUKS_TRACES") == "1") " | Traces ${"%.6g".format(traces.stats(g, listOf(IntArray(g.n) { it })).autOrder)}" else ""
            // every generator checked edge by edge before the order is reported (2026-10-22, paper-4 audit)
            val bad = aut?.generators?.count { p -> !(0 until g.n).all { u -> g.adj[u].all { x -> g.adj[p[u]].contains(p[x]) } } } ?: 0
            println("LUKSAUT $name ${if (aut == null) "FAILED: $detail" else if (bad > 0) "FAILED: $bad generators are not automorphisms" else "|Aut(G)| = ${aut.order} (generators verified) | $detail"}$tr")
        }
    }
}
