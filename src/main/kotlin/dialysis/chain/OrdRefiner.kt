package dialysis.chain

import dialysis.graph.Graph

/**
 * SC_TRACEREF=1 (2026-11-10, loop family; Traces-style node test). Equitable refinement of an ORDERED partition,
 * incremental from the individualised vertex, recording a trace of split events; with a reference trace it aborts at
 * the first differing event.
 *
 * Why: Traces solves cml-243 in ~4,000 nodes at ~1 ms per node (3,543 nodes "interrupted"); the chain's fast node test
 * (SC_FASTNODE) refines the whole 60k-vertex graph from scratch per node (0.2-3 s) and compares colour multisets only at
 * the end.
 *
 * Colourings are exchanged as LongArray c with c[v] = start position of v's cell (cells are contiguous position ranges,
 * ordered canonically). Every decision depends only on cell positions and neighbour counts (never on vertex labels), so
 * an automorphism carrying the domain prefix onto the image prefix carries the domain run onto the image run event for
 * event: equal traces are necessary, and pruning on a differing event is sound. Equal traces give partitions with the
 * same cell positions and sizes, i.e. the old multiset test passes.
 */
class OrdRefiner(private val g: Graph) {
    private val n = g.n
    private val lab = IntArray(n); private val posOf = IntArray(n)
    private val cellOf = IntArray(n); private val cellEnd = IntArray(n)
    private val cnt = IntArray(n); private val cellMark = BooleanArray(n); private val inQueue = BooleanArray(n)
    private val queue = java.util.TreeSet<Int>()
    private val touchedV = IntArray(n); private var nTouchedV = 0
    private val tmp = IntArray(n)
    var aborts = 0L; var events = 0L

    private fun mix(h: Long, x: Long): Long { var z = h * -0x61c8864680b583ebL + x; z = (z xor (z ushr 31)) * -0x40a7b892e31b1a47L; return z xor (z ushr 29) }

    private fun load(c: LongArray) {
        val size = IntArray(n); for (v in 0 until n) size[c[v].toInt()]++
        val next = IntArray(n); for (s in 0 until n) if (size[s] > 0) { next[s] = s; cellEnd[s] = s + size[s] }
        for (v in 0 until n) { val s = c[v].toInt(); val p = next[s]++; lab[p] = v; posOf[v] = p; cellOf[v] = s }
    }
    private fun export(): LongArray = LongArray(n) { cellOf[it].toLong() }

    /** initial ordered partition from arbitrary colour values (cells ordered by value), refined to equitable */
    fun initial(colour: LongArray, trace: LongArrayBuilder? = null): LongArray {
        val vals = colour.toSortedSet().toLongArray(); val idx = HashMap<Long, Int>(vals.size * 2)
        val count = IntArray(vals.size); for (v in 0 until n) count[java.util.Arrays.binarySearch(vals, colour[v])]++
        var s = 0; val start = IntArray(vals.size); for (i in vals.indices) { start[i] = s; s += count[i] }
        load(LongArray(n) { start[java.util.Arrays.binarySearch(vals, colour[it])].toLong() })
        queue.clear(); for (i in vals.indices) { queue.add(start[i]); inQueue[start[i]] = true }
        check(refine(null, trace))
        return export()
    }

    /** individualise v in colouring c and refine; with [ref], null as soon as an event differs (pruned) */
    fun extend(c: LongArray, v: Int, ref: LongArray?, trace: LongArrayBuilder? = null): LongArray? {
        load(c)
        val s = cellOf[v]; val e = cellEnd[s]
        val ev = mix(mix(0x51ED270B27A3L, s.toLong()), e.toLong())
        var k = 0
        if (ref != null) { if (ref.isEmpty() || ref[0] != ev) { aborts++; return null } }
        trace?.add(ev); k = 1
        if (e - s > 1) {
            val p = posOf[v]; val u = lab[s]; lab[p] = u; posOf[u] = p; lab[s] = v; posOf[v] = s
            cellEnd[s] = s + 1; cellEnd[s + 1] = e; for (q in s + 1 until e) cellOf[lab[q]] = s + 1
            queue.clear(); queue.add(s); inQueue[s] = true
            if (!refine(ref, trace, k)) { aborts++; return null }
        } else if (ref != null && ref.size != 1) { aborts++; return null }
        return export()
    }

    private fun refine(ref: LongArray?, trace: LongArrayBuilder?, k0: Int = 0): Boolean {
        var k = k0
        val touchedCells = ArrayList<Int>()
        while (queue.isNotEmpty()) {
            val ws = queue.pollFirst()!!; inQueue[ws] = false
            val we = cellEnd[ws]; val wlen = we - ws
            System.arraycopy(lab, ws, tmp, 0, wlen)
            nTouchedV = 0; touchedCells.clear()
            for (i in 0 until wlen) for (u in g.adj[tmp[i]]) {
                if (cnt[u] == 0) touchedV[nTouchedV++] = u
                cnt[u]++
                val cs = cellOf[u]; if (!cellMark[cs]) { cellMark[cs] = true; touchedCells.add(cs) }
            }
            touchedCells.sort()
            var ok = true
            for (cs in touchedCells) {
                cellMark[cs] = false
                if (!ok) continue
                val ce = cellEnd[cs]
                var mn = Int.MAX_VALUE; var mx = Int.MIN_VALUE
                for (q in cs until ce) { val x = cnt[lab[q]]; if (x < mn) mn = x; if (x > mx) mx = x }
                // 2026-11-10: a touched cell that does not split (singleton or uniform count) still records its count: the
                // quotient entry (splitter -> cell) is an invariant, and without it traces missed differences that the
                // hash refinement saw (cml gen2: 70 + 20 extra leaf queries)
                if (mn == mx) {
                    val h0 = mix(mix(0x0C0DEL, cs.toLong()), mn.toLong()); events++
                    if (ref != null && (k >= ref.size || ref[k] != h0)) { ok = false; continue }
                    trace?.add(h0); k++; continue
                }
                // stable sort of the cell by count (counting sort over the distinct counts)
                val cellV = lab.copyOfRange(cs, ce)   // counting sort by count; order inside a run is irrelevant
                val bucket = IntArray(mx - mn + 2); for (u in cellV) bucket[cnt[u] - mn + 1]++
                for (b in 1 until bucket.size) bucket[b] += bucket[b - 1]
                for (u in cellV) { val q = cs + bucket[cnt[u] - mn]++; lab[q] = u; posOf[u] = q }
                var h = mix(mix(0x7A11L, cs.toLong()), ce.toLong())
                val wasQ = inQueue[cs]
                var a = cs; var bestStart = cs; var bestLen = -1
                val runs = ArrayList<Int>()
                while (a < ce) {
                    val x = cnt[lab[a]]; var b = a + 1; while (b < ce && cnt[lab[b]] == x) b++
                    cellEnd[a] = b; for (q in a until b) cellOf[lab[q]] = a
                    h = mix(mix(h, x.toLong()), (b - a).toLong())
                    if (b - a > bestLen) { bestLen = b - a; bestStart = a }
                    runs.add(a); a = b
                }
                events++
                if (ref != null && (k >= ref.size || ref[k] != h)) { ok = false; continue }
                trace?.add(h); k++
                for (r in runs) if (wasQ || r != bestStart) { if (!inQueue[r]) { inQueue[r] = true; queue.add(r) } }
            }
            for (i in 0 until nTouchedV) cnt[touchedV[i]] = 0
            if (!ok) { for (q in queue) inQueue[q] = false; queue.clear(); return false }
        }
        if (ref != null && k != ref.size) return false
        return true
    }
}

/** minimal growable LongArray */
class LongArrayBuilder { private var a = LongArray(16); var size = 0; private set
    fun add(x: Long) { if (size == a.size) a = a.copyOf(size * 2); a[size++] = x }
    fun toArray(): LongArray = a.copyOf(size) }
