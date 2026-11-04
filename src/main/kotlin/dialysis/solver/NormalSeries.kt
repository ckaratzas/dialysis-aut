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

/** Per class: a normal series T = N_0 > N_1 > ... > N_L = 1, factor N_(l-1)/N_l elementary abelian
 *  with prime [primes][l] (possibly trivial), and every element's digit vector per level. */
internal class Series(val elems: List<List<Int>>, val digits: Map<List<Int>, List<IntArray>>, val k: IntArray,
                     val na: Map<Int, List<List<Int>>> = emptyMap()) {   // non-abelian level -> factor elements (index 0 = id)
    val byDigits: Map<String, List<Int>> = elems.associateBy { key(digits.getValue(it)) }
    /** Digit lookup by object IDENTITY first (the allowed pairs hold the very list objects of [elems]); falls back to the
     *  content-hashed map. Profile 2026-09-29: content hashing of permutation lists was over half of the witness search. */
    private val byId = java.util.IdentityHashMap<List<Int>, List<IntArray>>().also { m -> for (x in elems) m[x] = digits.getValue(x) }
    fun dig(x: List<Int>): List<IntArray> = byId[x] ?: digits.getValue(x)
    companion object { fun key(d: List<IntArray>) = d.joinToString("|") { it.joinToString(",") } }
}

/**
 * General-prime normal series: cycle through [primeCycle]; each step divides out the verbal subgroup
 * N^q[N,N] (elementary-abelian q-quotient, possibly trivial). One full cycle removes the whole
 * abelianisation, so a SOLVABLE T reaches 1; if a full cycle makes no progress while |N| > 1, N is
 * perfect and T is NOT solvable. Returns the series over the flattened prime sequence, or a reason.
 */
internal fun buildSeriesGeneral(t: Set<List<Int>>, n: Int, primeCycle: List<Int>, maxCycles: Int): Pair<Series?, String> {
    val id = Perm.id(n)
    if (!Perm.isGroup(t, n)) return null to "candidate set T_C (|T|=${t.size}) is NOT a group"
    var cur: Set<List<Int>> = t
    for (cycle in 0 until maxCycles) {
        val before = cur.size
        for (q in primeCycle) {
            val gens = Perm.generators(cur, n)
            val seeds = gens.map { Perm.pow(it, q) } + gens.flatMap { x -> gens.map { y -> Perm.comp(Perm.comp(x, y), Perm.comp(Perm.inv(x), Perm.inv(y))) } }
            cur = Perm.closure(n, seeds.filter { it != id }.distinct(), gens)
        }
        if (cur.size == 1) return (buildSeries(t, n, List(maxCycles) { primeCycle }.flatten()) ?: return null to "series construction failed after reaching 1 (internal)") to ""
        if (cur.size == before) return null to "T_C (|T|=${t.size}) is NOT solvable: it contains a perfect subgroup of order ${cur.size}"
    }
    return null to "T_C (|T|=${t.size}): derived length exceeds $maxCycles cycles"
}

/**
 * Mixed normal series with a NON-ABELIAN stage (2026-09-27). Layout: [maxCycles] x (primeCycle, then one
 * non-abelian slot, marked by prime 0). Abelian slots divide out N^q[N,N] as in [buildSeriesGeneral]. At the
 * non-abelian slot of a cycle that made no progress, N is perfect (all primes dividing |T_C| are in the cycle);
 * the slot then takes N itself as ONE factor (N -> 1), its "digit" being the element's index in a fixed list
 * of N with the identity at index 0. Every term is characteristic in its predecessor, hence normal in T_C, so
 * the coset-mode argument (liftable level-l digits = coset of L_l) carries over with the factor group in
 * place of F_q^k. This is not Luks's semisimple machinery: the whole perfect part is one factor.
 */
internal fun buildSeriesMixed(t: Set<List<Int>>, n: Int, primeCycle: List<Int>, maxCycles: Int): Pair<Series?, String> {
    val id = Perm.id(n)
    if (!Perm.isGroup(t, n)) return null to "candidate set T_C (|T|=${t.size}) is NOT a group"
    val layout = List(maxCycles) { primeCycle + 0 }.flatten()
    var cur: Set<List<Int>> = t
    val repOf = mutableListOf<Map<List<Int>, List<Int>>>(); val coordOf = mutableListOf<Map<List<Int>, IntArray>>()
    val k = IntArray(layout.size); val na = HashMap<Int, List<List<Int>>>()
    var cycleStart = cur.size
    for ((l, q) in layout.withIndex()) {
        if (q == 0) {
            if (cur.size > 1 && cur.size == cycleStart) {
                val list = listOf(id) + cur.filter { it != id }.sortedBy { it.toString() }
                na[l] = list; k[l] = 1
                repOf.add(list.associateWith { it }); coordOf.add(list.withIndex().associate { (i, x) -> x to intArrayOf(i) })
                cur = setOf(id)
            } else { repOf.add(cur.associateWith { id }); coordOf.add(mapOf(id to IntArray(0))) }
            cycleStart = cur.size
            continue
        }
        val gens = Perm.generators(cur, n)
        val seeds = gens.map { Perm.pow(it, q) } + gens.flatMap { x -> gens.map { y -> Perm.comp(Perm.comp(x, y), Perm.comp(Perm.inv(x), Perm.inv(y))) } }
        val next = Perm.closure(n, seeds.filter { it != id }.distinct(), gens)
        if (!cur.containsAll(next)) return null to "series construction failed (internal)"
        val rep = HashMap<List<Int>, List<Int>>(); val reps = mutableListOf<List<Int>>()
        for (x in cur) if (x !in rep) {
            val coset = next.map { Perm.comp(x, it) }
            val r = if (id in coset) id else coset.minWith(compareBy<List<Int>> { it.toString() })
            reps.add(r); for (y in coset) rep[y] = r
        }
        if (!reps.all { a -> reps.all { b -> rep.getValue(Perm.comp(a, b)) == rep.getValue(Perm.comp(b, a)) } && rep.getValue(Perm.pow(a, q)) == rep.getValue(id) }) return null to "abelian factor check failed (internal)"
        var qc = LinkedHashMap<List<Int>, IntArray>().apply { put(rep.getValue(id), IntArray(0)) }
        for (r in reps) if (r !in qc) {
            val nx = LinkedHashMap<List<Int>, IntArray>()
            for (e in 0 until q) { val re = Perm.pow(r, e); for ((h, v) in qc) nx[rep.getValue(Perm.comp(re, h))] = v + e }
            qc = nx
        }
        if (qc.size != reps.size) return null to "abelian coordinates failed (internal)"
        k[l] = qc.values.first().size
        repOf.add(rep); coordOf.add(qc)
        cur = next
    }
    if (cur.size != 1) return null to "T_C (|T|=${t.size}): series longer than $maxCycles cycles"
    val digits = HashMap<List<Int>, List<IntArray>>()
    for (x in t) {
        var y = x; val d = mutableListOf<IntArray>()
        for (l in layout.indices) { val r = repOf[l].getValue(y); d.add(coordOf[l].getValue(r)); y = Perm.comp(y, Perm.inv(r)) }
        if (y != id) return null to "digit decomposition failed (internal)"
        digits[x] = d
    }
    return Series(t.toList(), digits, k, na) to ""
}

internal fun buildSeries(t: Set<List<Int>>, n: Int, primes: List<Int>): Series? {
    val id = Perm.id(n)
    if (!Perm.isGroup(t, n)) return null
    var cur: Set<List<Int>> = t
    val repOf = mutableListOf<Map<List<Int>, List<Int>>>(); val coordOf = mutableListOf<Map<List<Int>, IntArray>>()
    val k = IntArray(primes.size)
    for ((l, q) in primes.withIndex()) {
        val gens = Perm.generators(cur, n)
        val seeds = gens.map { Perm.pow(it, q) } + gens.flatMap { x -> gens.map { y -> Perm.comp(Perm.comp(x, y), Perm.comp(Perm.inv(x), Perm.inv(y))) } }
        val next = Perm.closure(n, seeds.filter { it != id }.distinct(), gens)
        if (!cur.containsAll(next)) return null
        val rep = HashMap<List<Int>, List<Int>>(); val reps = mutableListOf<List<Int>>()
        for (x in cur) if (x !in rep) {
            val coset = next.map { Perm.comp(x, it) }
            // the identity represents its own coset: then the identity's digits are 0 at EVERY level
            // (coset mode relies on that); other representatives are arbitrary but fixed.
            val r = if (id in coset) id else coset.minWith(compareBy<List<Int>> { it.toString() })
            reps.add(r); for (y in coset) rep[y] = r
        }
        // factor must be elementary abelian q (true by construction; verified)
        if (!reps.all { a -> reps.all { b -> rep.getValue(Perm.comp(a, b)) == rep.getValue(Perm.comp(b, a)) } && rep.getValue(Perm.pow(a, q)) == rep.getValue(id) }) return null
        var qc = LinkedHashMap<List<Int>, IntArray>().apply { put(rep.getValue(id), IntArray(0)) }
        for (r in reps) if (r !in qc) {
            val nx = LinkedHashMap<List<Int>, IntArray>()
            for (e in 0 until q) { val re = Perm.pow(r, e); for ((h, v) in qc) nx[rep.getValue(Perm.comp(re, h))] = v + e }
            qc = nx
        }
        if (qc.size != reps.size) return null
        k[l] = qc.values.first().size
        repOf.add(rep); coordOf.add(qc)
        cur = next
    }
    if (cur.size != 1) return null
    val digits = HashMap<List<Int>, List<IntArray>>()
    for (x in t) {
        var y = x; val d = mutableListOf<IntArray>()
        for (l in primes.indices) { val r = repOf[l].getValue(y); d.add(coordOf[l].getValue(r)); y = Perm.comp(y, Perm.inv(r)) }
        if (y != id) return null
        digits[x] = d
    }
    return Series(t.toList(), digits, k)
}
