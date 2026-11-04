package dialysis.campaign

import dialysis.luks.MuzychukRoute
import dialysis.graph.Graph
import dialysis.group.PermGroup
import dialysis.util.GraphIO
import java.io.File
import java.math.BigInteger

/** Driver: MuzychukRoute on every file of INSTANCES_FILE (MUZ_DEADLINE_S, default 1800; MUZ_TRACES=1 adds the Traces oracle). */
class MuzychukCampaign {
    fun muzFullAut() {
        val files = System.getenv("INSTANCES_FILE")?.let { f -> File(f).readLines().filter { it.isNotBlank() } } ?: return
        val deadline = (System.getenv("MUZ_DEADLINE_S")?.toLongOrNull() ?: 1800) * 1000
        for (path in files) {
            val g = GraphIO.loadDimacs(File(path).toPath()); val name = File(path).name
            val (aut, detail) = try { MuzychukRoute.autOf(g, deadline) { println("MUZ $name $it") } }
                catch (e: Exception) { null to "exception: ${e.javaClass.simpleName} ${e.message}" }
            val tr = if (System.getenv("MUZ_TRACES") == "1") " | Traces ${"%.6g".format(dialysis.cl.TracesJni().stats(g, listOf(IntArray(g.n) { it })).autOrder)}" else ""
            println("MUZ $name ${if (aut == null) "FAILED: $detail" else "|Aut(G)| = ${aut.order} (generators verified) | $detail"}$tr")
        }
    }
}
