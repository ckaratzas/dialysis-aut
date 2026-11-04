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

/** Small GF(2) helpers on bit vectors packed in LongArray. */
internal class Gf2System(val nVars: Int) {
    val words = (nVars + 63) / 64
    val rows = mutableListOf<Pair<LongArray, Boolean>>()   // (coefficients, rhs)
    fun add(coeff: LongArray, rhs: Boolean) { rows.add(coeff to rhs) }
    /** Gaussian elimination; returns (rank, consistent, one solution or null). */
    fun solve(): Triple<Int, Boolean, BooleanArray?> {
        val m = rows.map { it.first.copyOf() to it.second }.toMutableList()
        val pivotCol = IntArray(m.size) { -1 }
        var rank = 0
        for (col in 0 until nVars) {
            val w = col / 64; val bit = 1L shl (col % 64)
            val p = (rank until m.size).firstOrNull { (m[it].first[w] and bit) != 0L } ?: continue
            val tmp = m[p]; m[p] = m[rank]; m[rank] = tmp
            for (i in m.indices) if (i != rank && (m[i].first[w] and bit) != 0L) {
                val a = m[i].first; val b = m[rank].first
                for (j in 0 until words) a[j] = a[j] xor b[j]
                m[i] = a to (m[i].second xor m[rank].second)
            }
            pivotCol[rank] = col; rank++
        }
        val consistent = (rank until m.size).none { i -> m[i].second && m[i].first.all { it == 0L } }
        if (!consistent) return Triple(rank, false, null)
        val x = BooleanArray(nVars)
        for (i in 0 until rank) x[pivotCol[i]] = m[i].second   // free variables = 0
        return Triple(rank, true, x)
    }
}

/** Dense Gaussian elimination mod a prime [p]. Rows = coefficient IntArray (length nVars) + rhs. */
internal class ModPSystem(val p: Int, val nVars: Int) {
    val rows = mutableListOf<Pair<IntArray, Int>>()
    fun add(coeff: IntArray, rhs: Int) { rows.add(coeff to ((rhs % p) + p) % p) }
    private fun inv(a: Int): Int { var r = 1; repeat(p - 2) { r = r * a % p }; return r }   // Fermat
    fun solve(): Triple<Int, Boolean, IntArray?> {
        val m = rows.map { it.first.copyOf() to it.second }.toMutableList()
        val pivotCol = IntArray(m.size) { -1 }
        var rank = 0
        for (col in 0 until nVars) {
            val piv = (rank until m.size).firstOrNull { m[it].first[col] != 0 } ?: continue
            val t = m[piv]; m[piv] = m[rank]; m[rank] = t
            val iv = inv(m[rank].first[col])
            val pr = m[rank].first; for (j in 0 until nVars) pr[j] = pr[j] * iv % p
            m[rank] = pr to (m[rank].second * iv % p)
            for (i in m.indices) if (i != rank && m[i].first[col] != 0) {
                val f = m[i].first[col]; val a = m[i].first
                for (j in 0 until nVars) if (pr[j] != 0) a[j] = ((a[j] - f * pr[j]) % p + p) % p
                m[i] = a to (((m[i].second - f * m[rank].second) % p + p) % p)
            }
            pivotCol[rank] = col; rank++
        }
        val consistent = (rank until m.size).none { i -> m[i].second != 0 && m[i].first.all { it == 0 } }
        if (!consistent) return Triple(rank, false, null)
        val x = IntArray(nVars)
        for (i in 0 until rank) x[pivotCol[i]] = m[i].second
        lastRref = m.take(rank).map { it.first }; lastPivots = pivotCol.take(rank); lastRhs = m.take(rank).map { it.second }
        return Triple(rank, true, x)
    }
    private var lastRref: List<IntArray> = emptyList(); private var lastPivots: List<Int> = emptyList(); private var lastRhs: List<Int> = emptyList()
    /** Rank/consistency of (this system after a consistent [solve]) + [extra] rows, without redoing the
     *  base elimination: extra rows are reduced against the stored RREF, then eliminated among themselves. */
    fun extend(extra: List<Pair<IntArray, Int>>): Pair<Int, Boolean> {
        val red = extra.map { (row0, rhs0) ->
            val row = row0.copyOf(); var rhs = ((rhs0 % p) + p) % p
            for ((i, pc) in lastPivots.withIndex()) { val f = row[pc]; if (f != 0) { val pr = lastRref[i]; for (j in 0 until nVars) if (pr[j] != 0) row[j] = ((row[j] - f * pr[j]) % p + p) % p; rhs = ((rhs - f * lastRhs[i]) % p + p) % p } }
            row to rhs
        }
        val small = ModPSystem(p, nVars); for ((r, h) in red) small.add(r, h)
        val (r2, ok, _) = small.solve()
        return (lastPivots.size + r2) to ok
    }
    /** Basis of the homogeneous solution space (call after a consistent [solve]). */
    fun nullBasis(): List<IntArray> {
        val pivots = lastPivots.toHashSet()
        return (0 until nVars).filter { it !in pivots }.map { free ->
            val v = IntArray(nVars); v[free] = 1
            for ((i, pc) in lastPivots.withIndex()) v[pc] = ((-lastRref[i][free]) % p + p) % p
            v
        }
    }
}

/** One class's candidate group T_C over GF(p)^k: permutation (positions in C) <-> coordinates. */
internal class ClassGroup(val p: Int, val k: Int, val perms: List<List<Int>>, val coordOf: Map<List<Int>, IntArray>) {
    fun permOf(x: IntArray): List<Int> = perms.first { coordOf.getValue(it).contentEquals(x) }
}

/** Dual (annihilator) basis of a set S of vectors in GF(p)^m: all y with y.x = 0 (mod p) for x in S,
 *  reduced to a linearly independent basis. Enumerates p^m candidates (m is tiny here). */
/** Reduced row basis of span(S) over GF(p), built incrementally (at most m rows kept): O(|S| m^2). */
internal fun rowBasis(p: Int, m: Int, s: Collection<IntArray>): List<IntArray> {
    val basisRows = mutableListOf<IntArray>(); val pivotOf = mutableListOf<Int>()
    if (m == 0) return basisRows
    for (x0 in s) {
        val x = IntArray(m) { ((x0[it] % p) + p) % p }
        for ((bi, br) in basisRows.withIndex()) { val pc = pivotOf[bi]; val f = x[pc]; if (f != 0) for (j in 0 until m) x[j] = ((x[j] - f * br[j]) % p + p) % p }
        val pc = (0 until m).firstOrNull { x[it] != 0 } ?: continue
        var inv = 1; repeat(p - 2) { inv = inv * x[pc] % p }
        for (j in 0 until m) x[j] = x[j] * inv % p
        for (br in basisRows) { val f = br[pc]; if (f != 0) for (j in 0 until m) br[j] = ((br[j] - f * x[j]) % p + p) % p }
        basisRows.add(x); pivotOf.add(pc)
        if (basisRows.size == m) break
    }
    return basisRows
}

internal fun dualBasis(p: Int, m: Int, s: Collection<IntArray>): List<IntArray> {
    // Annihilator of span(S) in GF(p)^m = null space of the matrix whose rows are the vectors of S.
    if (m == 0) return emptyList()
    val sys = ModPSystem(p, m)
    for (x in rowBasis(p, m, s)) sys.add(x, 0)   // at most m rows: a huge S costs O(|S| m^2)
    val (_, ok, _) = sys.solve()
    check(ok) { "homogeneous system cannot be inconsistent" }
    return sys.nullBasis()
}
