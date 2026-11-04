package dialysis.campaign

import dialysis.chain.mix
import dialysis.chain.hashSorted
import dialysis.content.serialize
import dialysis.decomposition.dialysisPerSpec
import dialysis.util.GraphIO
import java.io.File

/** Paper 3, Section "How to refute": exhaustive search for a class C whose candidate set T_C is not a group. */
class GroupConjectureSearch {
    // ───────────── slice helpers ─────────────
    internal val tracesJni by lazy { dialysis.cl.TracesJni() }

    internal fun classCount(c: LongArray) = c.toSet().size

    internal fun wl1(h: dialysis.graph.Graph, c0: LongArray): LongArray {
        var c = c0.copyOf(); var k = classCount(c)
        while (true) {
            val nx = LongArray(h.n) { v -> mix(c[v], hashSorted(LongArray(h.adj[v].size) { c[h.adj[v][it]] })) }
            val k2 = classCount(nx); c = nx; if (k2 == k) return c; k = k2
        }
    }

    // ───────────── Is the refinement-derived candidate set T_C always a group? (2026-09-28) ─────────────
    internal fun parseG6(line: String): dialysis.graph.Graph {
        val n = line[0].code - 63
        val nb = Array(n) { mutableListOf<Int>() }
        var k = 0
        fun bit(idx: Int): Int { val c = line[1 + idx / 6].code - 63; return (c shr (5 - idx % 6)) and 1 }
        for (j in 1 until n) for (i in 0 until j) { if (bit(k) == 1) { nb[i].add(j); nb[j].add(i) }; k++ }
        return dialysis.graph.Graph(n, Array(n) { nb[it].sorted().toIntArray() }, Array(n) { "$it" })
    }

    /** Candidate restrictions to class [c] exactly as the solver builds them (rule 0 base until C discrete, admissible =
     *  same colour multiset on C at every prefix depth), with 1-WL from [chi]. Returns (T, base discretises V?). */
    internal class TooMany : RuntimeException()

    internal fun candidateSet(h: dialysis.graph.Graph, chi: LongArray, c: IntArray, cap: Int = 20000): Pair<Set<List<Int>>, Boolean> {
        fun ref(tuple: List<Int>): LongArray = wl1(h, LongArray(h.n) { v -> val i = tuple.indexOf(v); if (i >= 0) mix(chi[v], 1000L + i) else chi[v] })
        val pos = HashMap<Int, Int>(); c.forEachIndexed { i, v -> pos[v] = i }
        val base = mutableListOf(c[0]); val refC = mutableListOf<LongArray>()
        while (true) {
            val col = ref(base); refC.add(LongArray(c.size) { col[c[it]] })
            val blocks = c.indices.groupBy { refC.last()[it] }
            if (blocks.values.all { it.size == 1 }) break
            base.add(c[blocks.values.first { it.size > 1 }.min()])
        }
        val discreteV = classCount(ref(base)) == h.n
        val sortedRef = refC.map { it.sorted() }
        val out = HashSet<List<Int>>()
        fun dfs(t: MutableList<Int>) {
            val d = t.size
            if (d > 0) {
                val col = ref(t); val onC = LongArray(c.size) { col[c[it]] }
                if (onC.sorted() != sortedRef[d - 1]) return
                if (d == base.size) { val where = HashMap<Long, Int>(); onC.forEachIndexed { i, x -> where[x] = i }; out.add(List(c.size) { where.getValue(refC.last()[it]) }); if (out.size > cap) throw TooMany(); return }
                val want = refC[d - 1][pos.getValue(base[d])]
                for (i in c.indices) if (onC[i] == want && c[i] !in t) { t.add(c[i]); dfs(t); t.removeAt(t.size - 1) }
            } else for (v in c) { t.add(v); dfs(t); t.removeAt(t.size - 1) }
        }
        dfs(mutableListOf())
        return out to discreteV
    }

    /** Env GS_G6 (file of graph6 lines, e.g. from nauty-geng) or GS_FILES (DIMACS). Colouring chi = 1-WL. */
    fun candidateGroupSearch() {
        val g6 = System.getenv("GS_G6"); val dimacs = System.getenv("GS_FILES")
        val graphs: Sequence<Pair<String, dialysis.graph.Graph>> = when {
            g6 != null -> File(g6).bufferedReader().lineSequence().filter { it.isNotBlank() }.map { it to parseG6(it.trim()) }
            dimacs != null -> dimacs.split(",").filter { it.isNotBlank() }.asSequence().map { p -> val g0 = GraphIO.loadDimacs(File(p).toPath()); p to (if (g0.bipartition() == null) g0.subdivided() else g0) }
            else -> return
        }
        var skipped = 0L
        var nG = 0L; var nC = 0L; var nonGroup = 0L; var bigger = 0L; var discV = 0L; var biggerNotDiscV = 0L
        val examples = mutableListOf<String>()
        val t0 = System.currentTimeMillis()
        for ((name, h) in graphs) {
            nG++
            val chi = wl1(h, LongArray(h.n))
            val classes = (0 until h.n).groupBy { chi[it] }.values.filter { it.size > 1 }.map { it.toIntArray() }
            if (classes.isEmpty()) continue
            val aut = tracesJni.certifyAll(h, (0 until h.n).groupBy { chi[it] }.toSortedMap().values.map { it.toIntArray() }, getcanon = false).stats.autOrder
            for (c in classes) {
                nC++
                val (t, dv) = try { candidateSet(h, chi, c) } catch (e: TooMany) { skipped++; continue }
                if (dv) discV++
                val closed = isGroupFast(t, c.size)
                val cset = c.toHashSet()
                val cells = c.map { intArrayOf(it) } + (0 until h.n).filter { it !in cset }.groupBy { chi[it] }.toSortedMap().values.map { it.toIntArray() }
                val stab = tracesJni.certifyAll(h, cells, getcanon = false).stats.autOrder
                val proj = Math.round(aut / stab)
                if (t.size.toLong() != proj) { bigger++; if (!dv) biggerNotDiscV++ }
                if (!closed) { nonGroup++; if (examples.size < 20) examples.add("$name class=${c.toList()} |T|=${t.size} |projAut|=$proj discreteV=$dv") }
            }
            if (dimacs != null) println("GS instance $name classes=${classes.size} cumulative nonGroup=$nonGroup T>proj=$bigger skipped=$skipped")
            if (nG % 50000 == 0L) println("GS progress graphs=$nG classes=$nC nonGroup=$nonGroup T>proj=$bigger (${(System.currentTimeMillis() - t0) / 1000}s)")
        }
        println("GS DONE skipped(|T|>cap)=$skipped graphs=$nG classes=$nC nonGroup=$nonGroup T_bigger_than_projAut=$bigger (of which base not discrete on V: $biggerNotDiscV) baseDiscretisesV=$discV (${(System.currentTimeMillis() - t0) / 1000.0}s)")
        examples.forEach { println("GS NONGROUP $it") }
        System.getenv("GS_OUT")?.let { File(it).appendText("${g6 ?: "dimacs"},$nG,$nC,$nonGroup,$bigger,$biggerNotDiscV,$discV,$skipped\n" + examples.joinToString("") { e -> "NONGROUP,$e\n" }) }
    }

    /** T is a group iff the group generated by a greedy generating set S of T equals T (BFS closure by right
     *  multiplication with S, aborted as soon as it leaves T). O(|T| |S| n). */
    internal fun isGroupFast(t: Set<List<Int>>, n: Int): Boolean {
        val id = List(n) { it }
        if (id !in t) return false
        fun comp(x: List<Int>, y: List<Int>) = List(n) { x[y[it]] }
        val gens = mutableListOf<List<Int>>(); var k = hashSetOf(id)
        for (x in t) if (x !in k) {
            gens.add(x)
            val cl = hashSetOf(id); val q = ArrayDeque(listOf(id))
            while (q.isNotEmpty()) { val y = q.removeFirst(); for (g in gens) { val z = comp(y, g); if (z !in t) return false; if (cl.add(z)) q.add(z) } }
            k = cl
        }
        return k.size == t.size
    }
}
