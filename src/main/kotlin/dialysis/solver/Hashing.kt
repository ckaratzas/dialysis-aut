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

/** All k-element subsets of the list, in lexicographic order of positions. */
internal fun <T> List<T>.combinations(k: Int): List<List<T>> =
    if (k == 0) listOf(emptyList()) else if (size < k) emptyList()
    else drop(1).combinations(k - 1).map { listOf(first()) + it } + drop(1).combinations(k)

// ─────────────────────────── parity equations over GF(2) ───────────────────────────

internal fun sha64(x: String): Long {
    val d = java.security.MessageDigest.getInstance("SHA-256").digest(x.toByteArray())
    var r = 0L; for (i in 0 until 8) r = (r shl 8) or (d[i].toLong() and 0xff); return r
}

internal fun mix64(x0: Long): Long {   // splitmix64 finaliser
    var x = x0 + -0x61c8864680b583ebL
    x = (x xor (x ushr 30)) * -0x40a7b892e31b1a47L
    x = (x xor (x ushr 27)) * -0x6b2fb644ecceee15L
    return x xor (x ushr 31)
}

/** Hash-based 1-WL, canonical BY CONSTRUCTION (colour = hash of own colour + commutative sum of
 *  neighbour hashes), so colours are comparable across different seeds when run for the SAME
 *  number of rounds [rounds]. Returns (colours, round at which the partition stopped changing). */
internal fun hashWl(g: Graph, seed: LongArray, rounds: Int, stopWhenStable: Boolean = false): Pair<LongArray, Int> {
    var col = seed.copyOf()
    var classes = col.toHashSet().size
    var stableAt = -1
    val nb = LongArray(g.n)
    for (r in 1..rounds) {
        for (v in 0 until g.n) { var sum = 0L; for (w in g.adj[v]) sum += mix64(col[w]); nb[v] = sum }
        val next = LongArray(g.n) { v -> mix64(col[v] * 0x9E3779B97F4A7C15uL.toLong() + nb[v]) }
        val c = next.toHashSet().size
        col = next
        if (stableAt < 0 && c == classes) stableAt = r
        classes = c
        if (stopWhenStable && stableAt >= 0) break
    }
    return col to stableAt
}

internal fun adjTotal(g: Graph): Long { var e = 0L; for (a in g.adj) e += a.size; return e }

/** Primes dividing [order]. */
internal fun primeFactors(order: Int): List<Int> {
    val out = mutableListOf<Int>(); var m = order; var d = 2
    while (d * d <= m) { if (m % d == 0) { out.add(d); while (m % d == 0) m /= d }; d++ }
    if (m > 1) out.add(m); return out
}

// ─────────── generic two-layer solver: T_C = N_C . Q_C, N_C elementary abelian p, Q_C elementary abelian q ───────────

internal object Perm {
    fun comp(x: List<Int>, y: List<Int>) = List(x.size) { x[y[it]] }      // x after y
    fun inv(x: List<Int>): List<Int> { val r = IntArray(x.size); x.forEachIndexed { i, v -> r[v] = i }; return r.toList() }
    fun id(n: Int) = List(n) { it }
    fun pow(x: List<Int>, e: Int): List<Int> { var r = id(x.size); repeat(e) { r = comp(x, r) }; return r }
    /** Closure of [gens] under composition (+ conjugation by [conj] if given): a (normal) subgroup. */
    fun closure(n: Int, gens: Collection<List<Int>>, conj: Collection<List<Int>> = emptyList()): Set<List<Int>> {
        val out = LinkedHashSet<List<Int>>().apply { add(id(n)) }
        val queue = ArrayDeque<List<Int>>(); for (x in gens) if (out.add(x)) queue.add(x)
        val conjInv = conj.map { inv(it) }
        while (queue.isNotEmpty()) {
            val x = queue.removeFirst()
            val next = gens.map { comp(x, it) } + conj.indices.map { i -> comp(conj.elementAt(i), comp(x, conjInv[i])) }
            for (y in next) if (out.add(y)) queue.add(y)
            // closure under products with everything found so far is implied by generator products for finite groups
        }
        return out
    }
    /** Closure of [gens] under composition, or null as soon as it exceeds [cap] elements. */
    fun closureCapped(n: Int, gens: List<List<Int>>, cap: Int): Set<List<Int>>? {
        val out = LinkedHashSet<List<Int>>().apply { add(id(n)) }
        val queue = ArrayDeque<List<Int>>(); for (x in gens) if (out.add(x)) queue.add(x)
        if (out.size > cap) return null
        while (queue.isNotEmpty()) {
            val x = queue.removeFirst()
            for (gg in gens) { val y = comp(x, gg); if (out.add(y)) { if (out.size > cap) return null; queue.add(y) } }
        }
        return out
    }
    /** EXACT group test in O(|T| * |S|^2) instead of O(|T|^2): grow a generating set S <= T greedily; T is a
     *  group iff every closure <S> stays inside T and the final <S> equals T (then T = <S>). */
    fun isGroup(t: Set<List<Int>>, n: Int): Boolean {
        if (id(n) !in t) return false
        val gens = mutableListOf<List<Int>>(); var span: Set<List<Int>> = setOf(id(n))
        for (x in t) if (x !in span) {
            gens.add(x)
            span = closureCapped(n, gens, t.size) ?: return false
            if (!t.containsAll(span)) return false
        }
        return span.size == t.size
    }
    fun generators(t: Set<List<Int>>, n: Int): List<List<Int>> {
        val gens = mutableListOf<List<Int>>(); var span: Set<List<Int>> = setOf(id(n))
        for (x in t) if (x !in span) { gens.add(x); span = closure(n, gens) ; if (span.size == t.size) break }
        return gens
    }
    /** GF(p) coordinates of an elementary abelian p-group (as a map element -> vector). */
    fun coords(s: Set<List<Int>>, p: Int, n: Int): Map<List<Int>, IntArray> {
        var coord = LinkedHashMap<List<Int>, IntArray>().apply { put(id(n), IntArray(0)) }
        for (x in s) if (x !in coord) {
            val next = LinkedHashMap<List<Int>, IntArray>()
            for (e in 0 until p) { val xe = pow(x, e); for ((h, v) in coord) next[comp(xe, h)] = v + e }
            coord = next
        }
        return coord
    }
}
