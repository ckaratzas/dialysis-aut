package dialysis.chain

import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.defaultRootRule
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.refinement.colorRefine1WL
import dialysis.util.GraphIO
import java.io.File

// Net and plane invariants (paper 1, Section "Invariants"): net test, relative net invariant, root invariant.

/** True iff s's dialysis is a NET: no remainder, one slice, >= 3 branches of equal size q >= 2, q^2 orphans each meeting
 *  every branch exactly once. The plane invariants read R_x from this structure and are only invariant when it holds:
 *  on affine planes the decomposition has no remainder and one slice but is not a net, and rootInvariant
 *  then depends on the numbering (2026-09-30: split true orbits on ag2-7 / ag2-9, chain gave |Aut| = 42 for 98,784). */
internal fun isNet(g: Graph, s: Int): Boolean {
    val d = dialysisPerSpec(g, s)
    if (d.remainderComps.isNotEmpty() || d.slices.size != 1) return false
    val children = d.treeVerts.filter { d.depth[it] == 1 }.sorted(); val k = children.size
    if (k < 3) return false
    val branchOf = IntArray(g.n) { -1 }; children.forEachIndexed { i, ch -> branchOf[ch] = i }
    for (v in d.treeVerts.sortedBy { d.depth[it] }) if (d.depth[v] >= 2) branchOf[v] = branchOf[d.parent[v]]
    val sizes = IntArray(k); for (v in d.treeVerts) if (d.depth[v] >= 2) sizes[branchOf[v]]++
    val q = sizes[0]
    if (q < 2 || sizes.any { it != q } || d.orphans.size != q * q) return false
    val att = Array(d.orphans.size) { IntArray(k) { -1 } }
    for ((oi, o) in d.orphans.withIndex()) { val hit = IntArray(k)
        for (w in g.adj[o]) { val b = branchOf[w]; if (b < 0 || d.depth[w] < 2) return false; hit[b]++; att[oi][b] = w }
        if (hit.any { it != 1 }) return false }
    return fullNet(att, k, g.n)
}

/**
 * Net axiom (N2), 2026-10-03: two attachments in different branches have exactly one common orphan. With (N1) (every
 * orphan meets every branch once) and q^2 orphans this says that for every two branches X, Y the attachment pairs
 * (x, y) of the orphans are pairwise distinct; then every R_x : Y -> Z of the net invariants is a bijection read off
 * the slice alone. Without it R could be overwritten or left stale, i.e. depend on the numbering (cf. AG(2,7)).
 * On projective planes it always holds (Proposition net), so no plane result changes.
 */
internal fun fullNet(att: Array<IntArray>, k: Int, n: Int): Boolean {
    val seen = HashSet<Long>(att.size * 2)
    for (x in 0 until k) for (y in x + 1 until k) {
        seen.clear()
        for (a in att) if (!seen.add(a[x].toLong() * n + a[y])) return false
    }
    return true
}

internal fun relPlaneInv0(g: Graph, c: LongArray, s: Int): Long? {
    val d = dialysisPerSpec(g, s)
    if (d.remainderComps.isNotEmpty() || d.slices.size != 1) return null
    val children = d.treeVerts.filter { d.depth[it] == 1 }.sorted(); val k = children.size
    if (k < 3) return null
    val branchOf = IntArray(g.n) { -1 }; children.forEachIndexed { i, ch -> branchOf[ch] = i }
    for (v in d.treeVerts.sortedBy { d.depth[it] }) if (d.depth[v] >= 2) branchOf[v] = branchOf[d.parent[v]]
    val pts = List(k) { b -> d.treeVerts.filter { branchOf[it] == b && d.depth[it] >= 2 }.sorted() }
    val q = pts[0].size
    if (q < 2 || pts.any { it.size != q } || d.orphans.size != q * q) return null
    val idx = IntArray(g.n) { -1 }; for (pl in pts) pl.forEachIndexed { i, v -> idx[v] = i }
    val coord = Array(d.orphans.size) { IntArray(k) { -1 } }
    for ((oi, o) in d.orphans.withIndex()) for (w in g.adj[o]) { val b = branchOf[w]; if (b < 0 || d.depth[w] < 2 || coord[oi][b] != -1) return null; coord[oi][b] = idx[w] }
    if (coord.any { cd -> cd.any { it < 0 } }) return null
    if (!fullNet(coord, k, q)) return null   // net axiom (N2): every R_x below is a bijection
    val cB = LongArray(k) { c[children[it]] }; val cP = Array(k) { b -> LongArray(q) { c[pts[b][it]] } }
    val R = Array(q) { IntArray(q) }; val Rinv = Array(q) { IntArray(q) }; val seen = BooleanArray(q)
    val memBuf = LongArray(q); val cycBuf = LongArray(q); val pairBuf = LongArray(q * (q - 1) / 2)
    val tripleH = ArrayList<Long>()
    // 2026-09-30 speed (order-27 planes spent > 40 min here, once per candidate image): evaluate only a canonical
    // subset of the branch triples -- whole groups of triples with equal sorted branch-colour triple under c, taken in
    // increasing colour order until the cost cap below is reached. The branch colours are c-colours of the
    // root's children, preserved by every automorphism fixing the prefix, so the subset is canonical and the value
    // stays an invariant; the full multiset of branch colours is hashed in as well. (Only the smallest group was too
    // weak at order 16: 2.5x slower through extra fingerprints; all triples too slow at order 27.)
    fun key(a: Int, b: Int, cc: Int): Triple<Long, Long, Long> { val t = longArrayOf(cB[a], cB[b], cB[cc]); t.sort(); return Triple(t[0], t[1], t[2]) }
    val groupSize = HashMap<Triple<Long, Long, Long>, Int>()
    for (a in 0 until k) for (b in a + 1 until k) for (cc in b + 1 until k) groupSize.merge(key(a, b, cc), 1, Int::plus)
    val chosen = HashSet<Triple<Long, Long, Long>>(); var taken = 0
    // cost per triple ~ 3 q^3 (6 role choices x q^2/2 row pairs x q); all triples when that fits REL_COST (the cost of
    // all 680 triples at order 16, where the full invariant is what makes the witness search fast), else a canonical
    // subset of that cost (order 27: ~140 of 3,276 triples). Depends only on q, so root and candidates agree.
    val maxTriples = maxOf(1L, REL_COST / (3L * q * q * q))
    for (kk in groupSize.keys.sortedWith(compareBy({ it.first }, { it.second }, { it.third }))) { if (taken >= maxTriples) break; chosen.add(kk); taken += groupSize.getValue(kk) }
    for (a in 0 until k) for (b in a + 1 until k) for (cc in b + 1 until k) {
        if (key(a, b, cc) !in chosen) continue
        val roles = LongArray(6); var ri = 0
        for ((X, Y, Z) in listOf(Triple(a, b, cc), Triple(a, cc, b), Triple(b, a, cc), Triple(b, cc, a), Triple(cc, a, b), Triple(cc, b, a))) {
            for (cd in coord) { R[cd[X]][cd[Y]] = cd[Z]; Rinv[cd[X]][cd[Z]] = cd[Y] }
            // 2026-10-01: same value structure as before (sorted at every level), computed in reusable primitive buffers
            // with arithmetic mixing instead of per-cycle lists and string hashing (the inner loop runs ~q^3 per triple)
            val cPY = cP[Y]; val cPX = cP[X]; var pi = 0
            for (x in 0 until q) { val rInvX = Rinv[x]
                for (x2 in x + 1 until q) { val rX2 = R[x2]
                    java.util.Arrays.fill(seen, false); var nc = 0
                    for (y0 in 0 until q) if (!seen[y0]) {
                        var y = y0; var len = 0
                        while (!seen[y]) { seen[y] = true; memBuf[len++] = cPY[y]; y = rInvX[rX2[y]] }
                        java.util.Arrays.sort(memBuf, 0, len)
                        var h = len.toLong() * -7046029254386353131L; for (i in 0 until len) h = h * 1000003L xor memBuf[i]
                        cycBuf[nc++] = h
                    }
                    java.util.Arrays.sort(cycBuf, 0, nc)
                    val lo = minOf(cPX[x], cPX[x2]); val hi = maxOf(cPX[x], cPX[x2])
                    var h = lo * 31L xor hi; for (i in 0 until nc) h = h * 1000003L xor cycBuf[i]
                    pairBuf[pi++] = h
                }
            }
            java.util.Arrays.sort(pairBuf, 0, pi)
            var h = cB[X] * 1000003L xor cB[Y] * 7919L xor cB[Z]; for (i in 0 until pi) h = h * 1000003L xor pairBuf[i]
            roles[ri++] = h
        }
        roles.sort(); var h = 0x51L; for (z in roles) h = h * 1000003L xor z; tripleH.add(h)
    }
    tripleH.sort(); var h = c[s]; for (z in cB.sortedArray()) h = h * 1000003L xor z; for (z in tripleH) h = h * 1000003L xor z
    return h
}

internal fun mix(h: Long, x: Long): Long { var z = h xor (x + -0x61c8864680b583ebL + (h shl 6) + (h ushr 2)); z = (z xor (z ushr 30)) * -0x40a7b892e31b1a47L; z = (z xor (z ushr 27)) * -0x6b2fb644ecceee15L; return z xor (z ushr 31) }

internal fun hashSorted(xs: LongArray): Long { xs.sort(); var h = 0x1234L; for (x in xs) h = mix(h, x); return h }

/** [withSide] = false drops the point/line side term: then the value is invariant under ALL automorphisms, dualities
 *  included (2026-09-29: with the side term it is invariant only under side-preserving automorphisms, and used as an
 *  orbit fingerprint it halved |Aut| of the self-dual planes pp-9-1 and pp-9-4). */
internal fun rootInvariant(g: dialysis.graph.Graph, r: Int, side0: Set<Int>, withSide: Boolean = true): Long {
            val dec = dialysisPerSpec(g, r)
            val branchOf = IntArray(g.n) { -1 }
            val children = dec.treeVerts.filter { dec.depth[it] == 1 }.sorted()
            children.forEachIndexed { i, c -> branchOf[c] = i }
            for (v in dec.treeVerts.sortedBy { dec.depth[it] }) if (dec.depth[v] >= 2) branchOf[v] = branchOf[dec.parent[v]]
            val k = children.size
            val pts = List(k) { b -> dec.treeVerts.filter { branchOf[it] == b && dec.depth[it] >= 2 }.sorted() }
            val q = pts[0].size
            val idx = IntArray(g.n) { -1 }; for (p in pts) p.forEachIndexed { i, v -> idx[v] = i }
            val coord = Array(dec.orphans.size) { o -> IntArray(k).also { c -> for (w in g.adj[dec.orphans[o]]) c[branchOf[w]] = idx[w] } }
            val tripleH = LongArray(k * (k - 1) * (k - 2) / 6); var ti = 0
            val R = Array(q) { IntArray(q) }; val Rinv = Array(q) { IntArray(q) }
            val seen = BooleanArray(q); val cyc = IntArray(q); val pairH = LongArray(q * (q - 1) / 2)
            for (a in 0 until k) for (b in a + 1 until k) for (c in b + 1 until k) {
                val roles = LongArray(3)
                for ((ri, xyz) in listOf(intArrayOf(a, b, c), intArrayOf(b, a, c), intArrayOf(c, a, b)).withIndex()) {
                    val (X, Y, Z) = Triple(xyz[0], xyz[1], xyz[2])
                    for (cd in coord) { R[cd[X]][cd[Y]] = cd[Z]; Rinv[cd[X]][cd[Z]] = cd[Y] }
                    var pi = 0
                    for (x in 0 until q) for (x2 in x + 1 until q) {
                        java.util.Arrays.fill(seen, false); var nc = 0
                        for (y0 in 0 until q) if (!seen[y0]) { var y = y0; var len = 0; while (!seen[y]) { seen[y] = true; len++; y = Rinv[x][R[x2][y]] }; cyc[nc++] = len }
                        java.util.Arrays.sort(cyc, 0, nc); var h = 77L; for (j in 0 until nc) h = mix(h, cyc[j].toLong()); pairH[pi++] = h
                    }
                    roles[ri] = hashSorted(pairH.copyOf(pi))
                }
                tripleH[ti++] = hashSorted(roles)
            }
            return if (withSide) mix(hashSorted(tripleH), if (r in side0) 1L else 2L) else hashSorted(tripleH)
}
