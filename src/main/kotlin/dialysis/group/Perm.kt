package dialysis.group

/**
 * (2026-11-24, sparse refactor) A permutation of {0..n-1} stored densely (an IntArray of images) or sparsely (sorted
 * moved points and their images). Generators lifted from a small support into a large degree (direct products of class
 * groups in the star route: ~7000 strong generators moving <= 184 points each at degree ~14,000 on pcon-K4-m200) cost
 * 2k ints instead of n. Same right-action convention as [Perms]: x^(gh) = (x^g)^h.
 * [toArray] of a sparse permutation is cached by a SoftReference (the JVM clears it before an OutOfMemoryError); the
 * returned array must not be modified.
 */
abstract class Perm(val n: Int) {
    abstract operator fun get(x: Int): Int
    /** Dense images (shared or cached: read-only). */
    abstract fun toArray(): IntArray
    /** Moved points, increasing. */
    abstract fun support(): IntArray
    abstract fun inverse(): Perm
    open val isId: Boolean get() = support().isEmpty()

    companion object {
        /** Sparse when at most n/[SPARSE_DIV] points move (PERM_SPARSE=0: always dense). */
        val SPARSE_DIV: Int = System.getenv("PERM_SPARSE_DIV")?.toIntOrNull() ?: 8
        val sparseOn: Boolean = dialysis.util.Flags.on("PERM_SPARSE")

        /** The permutation with images [a] (not copied when dense: the caller must not modify [a] afterwards). */
        fun of(a: IntArray): Perm {
            if (!sparseOn) return DensePerm(a)
            var k = 0; for (i in a.indices) if (a[i] != i) { k++; if (k * SPARSE_DIV > a.size) return DensePerm(a) }
            val pts = IntArray(k); val img = IntArray(k); var j = 0
            for (i in a.indices) if (a[i] != i) { pts[j] = i; img[j] = a[i]; j++ }
            return SparsePerm(a.size, pts, img)
        }
        /** The permutation of degree [n] moving pts[i] to img[i] (pts increasing, img a permutation of pts). */
        fun sparse(n: Int, pts: IntArray, img: IntArray): Perm =
            if (!sparseOn || pts.size * SPARSE_DIV > n) DensePerm(IntArray(n) { it }.also { for (i in pts.indices) it[pts[i]] = img[i] }) else SparsePerm(n, pts, img)
        fun id(n: Int): Perm = SparsePerm(n, IntArray(0), IntArray(0))
        /** g then h. */
        fun mul(g: Perm, h: Perm): Perm {
            if (g is SparsePerm && h is SparsePerm) {
                // support of gh lies in supp(g) u supp(h)
                val u = mergeSorted(g.pts, h.pts); val img = IntArray(u.size) { h[g[u[it]]] }
                var k = 0; for (i in u.indices) if (img[i] != u[i]) k++
                if (k == u.size) return sparse(g.n, u, img)
                val p2 = IntArray(k); val i2 = IntArray(k); var j = 0
                for (i in u.indices) if (img[i] != u[i]) { p2[j] = u[i]; i2[j] = img[i]; j++ }
                return sparse(g.n, p2, i2)
            }
            val a = g.toArray(); return of(IntArray(g.n) { h[a[it]] })
        }
        private fun mergeSorted(a: IntArray, b: IntArray): IntArray {
            val out = IntArray(a.size + b.size); var i = 0; var j = 0; var k = 0
            while (i < a.size || j < b.size) {
                val v = if (j >= b.size || i < a.size && a[i] < b[j]) a[i++] else if (i >= a.size || b[j] < a[i]) b[j++] else { j++; a[i++] }
                out[k++] = v }
            return out.copyOf(k)
        }
    }
}

class DensePerm(val a: IntArray) : Perm(a.size) {
    override fun get(x: Int) = a[x]
    override fun toArray() = a
    override fun support(): IntArray { var k = 0; for (i in a.indices) if (a[i] != i) k++; val s = IntArray(k); var j = 0; for (i in a.indices) if (a[i] != i) s[j++] = i; return s }
    // no allocation (2026-11-24: isId via support() allocated per call, GC churn in windowSplitComponents)
    override val isId: Boolean get() { for (i in a.indices) if (a[i] != i) return false; return true }
    override fun inverse(): Perm = DensePerm(Perms.inv(a))
}

class SparsePerm(n: Int, val pts: IntArray, val img: IntArray) : Perm(n) {
    override fun get(x: Int): Int { val i = java.util.Arrays.binarySearch(pts, x); return if (i >= 0) img[i] else x }
    private var cache: java.lang.ref.SoftReference<IntArray>? = null
    override fun toArray(): IntArray = cache?.get() ?: IntArray(n) { it }.also { for (i in pts.indices) it[pts[i]] = img[i]; cache = java.lang.ref.SoftReference(it) }
    override fun support() = pts
    override fun inverse(): Perm {
        // x -> img[x] inverted: img[i] -> pts[i], sorted by img
        val ord = pts.indices.sortedBy { img[it] }
        return SparsePerm(n, IntArray(pts.size) { img[ord[it]] }, IntArray(pts.size) { pts[ord[it]] })
    }
}
