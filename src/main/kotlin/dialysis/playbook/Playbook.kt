package dialysis.playbook

import dialysis.campaign.SeriesCampaign
import dialysis.chain.ChainEngine
import dialysis.chain.componentsOf
import dialysis.content.Content
import dialysis.content.serialize
import dialysis.graph.Graph
import dialysis.util.GraphIO
import dialysis.luks.luksAutOf
import dialysis.luks.luksStarAutOf
import dialysis.luks.starIsoBatch
import dialysis.luks.pieceTypeColouringAll
import dialysis.refinement.colorRefine1WL
import java.io.File

/**
 * The playbook (notes/playbook/PLAYBOOK_SPEC.md, step I1, 2026-11-23): one executable algorithm without Babai's giant
 * case and without the majority step (Design Lemma, Split-or-Johnson). Stages, in order, with one log line per decision:
 *  S0 colouring: Pi (PB_COLOUR=pi, default) or 1-WL (PB_COLOUR=wl1), then piece-type refinement over every disconnecting
 *     edge class and vertex colour class (PB_PIECES=0 disables; STAR_PIECE_VCUTS / STAR_PIECE_ROUNDS apply);
 *  S1 chain from that colouring (paper 3's root rule, series solver per node; recipe from the SC_* environment), depth
 *     cap PB_MAXDEPTH (default 30, as the tested `chain` runs), wall-clock end SC_DEADLINE_MS (set by the driver); the
 *     fixed-vertex split of ChainCampaign (SC_SPLIT_FIXED, default on) is applied as there;
 *  S2 if the chain has no exact depth: the (D) route (invariant cut, pieces, Luks; LUKS_RECURSE=1 for recursion inside
 *     pieces); if no edge class disconnects G, the star route (A*'s ambients; STAR_BALL etc.);
 *  S3 the Luks steps of S2 use the block-system rule when LUKS_BLOCK_RULE=nongiant (LuksIso.blockSystemByRule).
 *  Local tests for giants (I3, I4) are not implemented yet: a giant that S2 cannot resolve ends the run as "not solved".
 * Every returned group is checked generator by generator against the edges and the S0 colours.
 * Env: PB_FILES (comma list), PB_OUT (result file), PB_DEADLINE_S (per route, default 1800).
 */
class Playbook : ChainEngine() {
    fun solve() {
        val files = System.getenv("PB_FILES")?.split(",")?.map { it.trim() }?.filter { it.isNotEmpty() } ?: return
        val out = System.getenv("PB_OUT")?.let { File(it) }
        val maxDepth = System.getenv("PB_MAXDEPTH")?.toInt() ?: 30   // 100 made the chain's per-depth work budgets explode (johnson-10-4: 26 s at 30, > 20 min at 100)
        val deadline = (System.getenv("PB_DEADLINE_S")?.toLongOrNull() ?: 1800) * 1000
        val routes = SeriesCampaign()
        for (path in files) {
            val name = File(path).name
            val t0 = System.currentTimeMillis()
            fun el() = "%.1fs".format((System.currentTimeMillis() - t0) / 1000.0)
            fun say(s: String) { val line = "PLAYBOOK $name $s"; println(line); System.out.flush(); out?.appendText(line + "\n") }
            val g = GraphIO.loadDimacs(File(path).toPath())
            say("n=${g.n} m=${g.m}")
            // S0
            val col0: Array<Content> = if (System.getenv("PB_COLOUR") == "wl1") colorRefine1WL(g, dialysis.refinement.uniformSeed(g.n)).color
                                       else dialysis.refinement.dispatchColouring(g).colouring
            val idx = HashMap<String, Long>(); val seed = LongArray(g.n) { v -> idx.getOrPut(col0[v].serialize()) { idx.size.toLong() + 1 } }
            say("S0 colouring ${if (System.getenv("PB_COLOUR") == "wl1") "1-WL" else "Pi"}: ${idx.size} classes ${el()}")
            if (System.getenv("PB_PIECES") != "0") {
                val (typed, info) = with(routes) { pieceTypeColouringAll(g, seed) }
                for (v in 0 until g.n) seed[v] = typed[v]
                say("S0 piece typing: $info ${el()}")
            }
            val col = colorRefine1WL(g, Array(g.n) { Content.Num(seed[it]) as Content }).color
            val colKey = Array(g.n) { col[it].serialize() }
            say("S0 done: ${colKey.toHashSet().size} classes ${el()}")
            fun verified(gens: List<IntArray>): Int = gens.count { p -> (0 until g.n).any { u -> colKey[p[u]] != colKey[u] ||
                g.adj[u].any { w -> java.util.Arrays.binarySearch(g.adj[p[u]], p[w]) < 0 } } }
            // S1
            // as ChainCampaign: singleton classes are fixed by Aut(G, col); if G minus them falls apart, solve by components
            val fixedSplit: Pair<IntArray, Graph>? = if (dialysis.util.Flags.on("SC_SPLIT_FIXED")) {
                val cnt = HashMap<String, Int>(); for (k in colKey) cnt[k] = (cnt[k] ?: 0) + 1
                val keep = (0 until g.n).filter { cnt[colKey[it]]!! > 1 }.toIntArray()
                if (keep.size < g.n && keep.isNotEmpty()) { val sub = g.induced(keep).first; if (componentsOf(sub).size > 1) keep to sub else null } else null
            } else null
            val res = if (fixedSplit != null) {
                val (keep, sub) = fixedSplit
                say("S1 fixed split: ${g.n - keep.size} singleton vertices fixed, ${componentsOf(sub).size} components ${el()}")
                val r = solveByComponents(sub, Array(keep.size) { col[keep[it]] }, maxDepth, {})
                ChainOutcome(r.total, r.ok, r.log, r.gens.map { p -> IntArray(g.n) { it }.also { q -> for (x in keep.indices) q[keep[x]] = keep[p[x]] } })
            } else runChain(g, col, maxDepth, 0, false, false, {})
            val depthLine = Regex("depth (\\d+): roots=\\[([^\\]]*)\\][^\\n]*ours=EXACT").find(res.log)
            if (res.total != null && res.ok) {
                val bad = verified(res.gens)
                say("S1 chain EXACT at depth ${depthLine?.groupValues?.get(1) ?: "?"}: |Aut| = ${if (res.total.isInfinite()) "> 1e308 (double overflow)" else "%.6g".format(res.total)}, ${res.gens.size} generators, ${if (bad == 0) "all verified" else "$bad FAILED"} ${el()}")
                say("RESULT solved route=chain |Aut|=${if (res.total.isInfinite()) ">1e308" else "%.6g".format(res.total)} ${el()}")
                continue
            }
            val lastStop = Regex("depth (\\d+): [^\\n]*ours=([A-Z_]+[^ ]*)").findAll(res.log).lastOrNull()
            say("S1 chain: no exact depth within $maxDepth (last: depth ${lastStop?.groupValues?.get(1)} ${lastStop?.groupValues?.get(2)}) ${el()}")
            // S2: (D) route, then star route
            val seedS2 = LongArray(g.n) { seed[it] }
            // (D) gets PB_D_FRAC of the route budget (default 1/3); on any failure the star route gets the rest
            val dBudget = (deadline * (System.getenv("PB_D_FRAC")?.toDoubleOrNull() ?: (1.0 / 3))).toLong()
            // luksAutOf's deadline is per solver call, not total: run it in a daemon thread and stop waiting after dBudget
            // (the abandoned thread cannot be killed; it shares the heap with the star route; logged as "D abandoned")
            val dRes = arrayOfNulls<Pair<dialysis.group.PermGroup?, String>>(1)
            val th = if (dBudget <= 0) Thread {} else Thread {
                dRes[0] = try { with(routes) { luksAutOf(g, seedS2, dBudget, log = { say("   D: $it") }) } }
                          catch (e: Throwable) { null to "D: ${e.javaClass.simpleName} ${e.message ?: ""}" }
            }.apply { isDaemon = true; start() }
            if (dBudget > 0) th.join(dBudget)   // PB_D_FRAC=0: (D) skipped (join(0) would wait forever)
            if (th.isAlive) th.interrupt()
            var (aut, detail) = dRes[0] ?: (null to "D abandoned after ${dBudget / 1000}s")
            var route = "D"
            say("S2 (D) route: ${if (aut != null) "|Aut| = ${aut.order}" else "failed"} ($detail) ${el()}")
            // S2c (2026-11-23): the star route at the chain's node. Rerun the chain on G with the same root rule to depth kc
            // (PB_STAR_DEPTH, default the last depth S1 reached), level solve ONLY there (solveFrom = kc), group phase and
            // every orbit-phase query by the star route (starIsoBatch). The upper levels are the chain's orbit phase as in S1.
            // default: max(last S1 depth, A*'s d = floor(log2(n)^1.5)) (paper 4's hand-over depth)
            val dAstar = Math.floor(Math.pow(Math.log(g.n.toDouble()) / Math.log(2.0), 1.5)).toInt()
            val kc = System.getenv("PB_STAR_DEPTH")?.toIntOrNull() ?: maxOf(dAstar, lastStop?.groupValues?.get(1)?.toIntOrNull() ?: maxDepth)
            if (aut == null && System.getenv("PB_STAR_CHAIN") != "0" && componentsOf(g).size == 1) {
                val left = deadline - dBudget
                say("S2c star at the chain node: depth $kc, budget ${left / 1000}s ${el()}")
                val tEnd = System.currentTimeMillis() + left
                // the chain runs two budget passes with the same roots; a STOP of the star level is final, so it is cached
                // (keyed by the node colouring) and the second pass does not repeat it
                val stopped = HashMap<Int, dialysis.solver.ParityResult>()
                levelHook = { gg, dom, nx, og -> val key = dom.map { it.serialize() }.hashCode()
                    stopped[key] ?: with(routes) { starIsoBatch(gg, dom, nx, og, left, log = { say("   S2c: $it") }) }.also { if (it.status != "EXACT") stopped[key] = it } }
                val out = arrayOfNulls<ChainOutcome>(1)
                val th = Thread { out[0] = try { runChain(g, col, kc, 0, false, false, {}, solveFrom = kc) } catch (e: Throwable) { say("   S2c: ${e.javaClass.simpleName} ${e.message ?: ""}"); null } }
                    .apply { isDaemon = true; start() }
                th.join(maxOf(1L, tEnd - System.currentTimeMillis()))
                levelHook = null
                val rc = out[0]
                if (rc != null) {
                    val dl = Regex("depth (\\d+): [^\\n]*ours=([A-Z_]+[^ ]*)").findAll(rc.log).lastOrNull()
                    rc.log.lines().filter { it.contains("orbit of r") }.take(50).forEach { say("   S2c:$it") }
                    if (rc.total != null && rc.ok && !rc.total.isNaN()) {
                        val bad = verified(rc.gens)
                        say("RESULT ${if (bad == 0) "solved" else "WRONG ($bad generators fail)"} route=star-at-chain-depth-$kc |Aut|=${if (rc.total.isInfinite()) ">1e308" else "%.6g".format(rc.total)} ${rc.gens.size} generators ${el()}")
                        continue
                    }
                    say("S2c: not exact (depth ${dl?.groupValues?.get(1)} ${dl?.groupValues?.get(2)}) ${el()}")
                } else say("S2c: no outcome within the budget ${el()}")
            }
            if (aut == null && System.getenv("PB_STAR_TOP") == "1") {
                route = "star"
                val r2 = try { with(routes) { luksStarAutOf(g, seedS2, deadline - dBudget, log = { say("   star: $it") }) } }
                         catch (e: Throwable) { null to "star: ${e.javaClass.simpleName} ${e.message ?: ""}" }
                aut = r2.first; detail = r2.second
                say("S2 star route: ${if (aut != null) "|Aut| = ${aut.order}" else "failed"} ($detail) ${el()}")
            }
            if (aut != null) {
                val bad = verified(aut.generators)
                say("RESULT ${if (bad == 0) "solved" else "WRONG ($bad generators fail)"} route=$route |Aut|=${aut.order} ${el()}")
            } else say("RESULT not solved (S3 local tests not implemented yet) ${el()}")
        }
    }
}
