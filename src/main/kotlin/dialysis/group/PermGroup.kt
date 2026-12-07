package dialysis.group

import java.math.BigInteger

/**
 * Permutation groups given by generators (Luks integration, phase L0, 2026-10-10; CLOSURE_BOUND_SPEC "Luks
 * machinery"). Permutations are IntArrays of images on {0..n-1} with GAP's RIGHT action convention:
 * x^(gh) = (x^g)^h, i.e. [mul] (g, h) = "g then h". This keeps every result directly comparable with GAP.
 *
 * Core: deterministic Schreier-Sims (Holt, Eick, O'Brien, Handbook of CGT, Alg. SCHREIERSIMS) producing a base and
 * strong generating set with Schreier vectors (no explicit transversals: memory O(n) per level). On top: order,
 * membership, sifting, coset representatives, pointwise stabiliser chains with a prescribed base prefix, orbits,
 * minimal block systems (Atkinson's union-find method) and induced actions on orbits and block systems.
 * Orders are exact: [of] is deterministic Schreier-Sims; [ofOrder] is randomised Schreier-Sims that is only called with
 * a KNOWN target order and stops exactly when the chain reaches it (an overshoot is an error), so an order is never a
 * lower bound. (Comment corrected 2026-10-12: it used to say "no randomisation".)
 */
object Perms {
    fun id(n: Int) = IntArray(n) { it }
    /** g then h. */
    fun mul(g: IntArray, h: IntArray) = IntArray(g.size) { h[g[it]] }
    fun inv(g: IntArray): IntArray { val r = IntArray(g.size); for (i in g.indices) r[g[i]] = i; return r }
    fun isId(g: IntArray): Boolean { for (i in g.indices) if (g[i] != i) return false; return true }
    /** +1 for an even permutation, -1 for an odd one (cycle count) */
    fun sign(g: IntArray): Int { val seen = BooleanArray(g.size); var par = 0
        for (i in g.indices) if (!seen[i]) { var j = i; var len = 0; while (!seen[j]) { seen[j] = true; j = g[j]; len++ }; par += len - 1 }
        return if (par % 2 == 0) 1 else -1 }
    fun movedPoint(g: IntArray): Int { for (i in g.indices) if (g[i] != i) return i; return -1 }

    /** Orbits of <gens> on {0..n-1}: orbit id per point (smallest point of the orbit). */
    fun orbits(n: Int, gens: List<IntArray>): IntArray {
        val id = IntArray(n) { -1 }
        for (s in 0 until n) {
            if (id[s] >= 0) continue
            id[s] = s; val q = ArrayDeque<Int>(); q.add(s)
            while (q.isNotEmpty()) { val x = q.removeFirst(); for (g in gens) { val y = g[x]; if (id[y] < 0) { id[y] = s; q.add(y) } } }
        }
        return id
    }

    fun orbit(n: Int, gens: List<IntArray>, start: Int): IntArray {
        val seen = BooleanArray(n); seen[start] = true; val out = ArrayList<Int>(); out.add(start); var i = 0
        while (i < out.size) { val x = out[i++]; for (g in gens) { val y = g[x]; if (!seen[y]) { seen[y] = true; out.add(y) } } }
        return out.toIntArray()
    }

    // blocks need only generators (no stabiliser chain): static so callers need no Schreier-Sims
    fun minimalBlocks(generators: List<IntArray>, orbit: IntArray, alpha: Int, beta: Int): Map<Int, Int> {
        val pos = HashMap<Int, Int>(orbit.size * 2); orbit.forEachIndexed { i, x -> pos[x] = i }
        val par = IntArray(orbit.size) { it }
        fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
        val queue = ArrayDeque<Pair<Int, Int>>()
        fun union(a: Int, b: Int) { val ra = find(a); val rb = find(b); if (ra != rb) { par[maxOf(ra, rb)] = minOf(ra, rb); queue.add(ra to rb) } }
        union(pos.getValue(alpha), pos.getValue(beta))
        while (queue.isNotEmpty()) {
            val (a, b) = queue.removeFirst()
            for (g in generators) union(pos.getValue(g[orbit[a]]), pos.getValue(g[orbit[b]]))
        }
        val out = HashMap<Int, Int>(); for (i in orbit.indices) out[orbit[i]] = find(i); return out
    }

    /** Primitive on the (transitive) orbit [orbit]: every minimal block through orbit[0] is trivial or everything. */
    fun isPrimitive(generators: List<IntArray>, orbit: IntArray): Boolean {
        if (orbit.size <= 2) return true
        val a = orbit[0]
        for (b in orbit) if (b != a) { val blk = minimalBlocks(generators, orbit, a, b); if (blk.values.toSet().size != 1) return false }
        return true
    }

    /** A nontrivial block system on [orbit] (block id per point, ids 0..k-1), or null if primitive. Smallest blocks first
     *  over the choices beta, i.e. a minimal block system. */
    fun minimalBlockSystem(generators: List<IntArray>, orbit: IntArray): Map<Int, Int>? {
        if (orbit.size <= 2) return null
        val a = orbit[0]; var best: Map<Int, Int>? = null; var bestSize = Int.MAX_VALUE
        for (b in orbit) if (b != a) {
            val blk = minimalBlocks(generators, orbit, a, b); val k = blk.values.toSet().size
            if (k == 1) continue
            val size = orbit.size / k
            if (size < bestSize) { bestSize = size; best = blk }
        }
        val b = best ?: return null
        val ids = b.values.toSortedSet().withIndex().associate { (i, v) -> v to i }
        return b.mapValues { ids.getValue(it.value) }
    }
}

/**
 * A level of the stabiliser chain: base point [point], strong generators [gens] (all fixing the earlier base points),
 * and a Schreier vector over the orbit of [point] under [gens]: for an orbit point x != point, [label] x = index of the
 * generator g with y^g = x for the parent y = x^(g^-1) (stored via [invGens]).
 */
class ChainLevel(val n: Int, val point: Int) {
    companion object {
        /** ints per representative cache (per level, per direction): default 4M ints = 16 MB. The bound is PER LEVEL, so a
         *  chain with many levels at large degree multiplies it (A5-K33, 22,680 points: ~1.8 GB over the levels,
         *  2026-10-12) -- GROUP_CACHE_INTS overrides it. */
        val CACHE_INTS: Long = System.getenv("GROUP_CACHE_INTS")?.toLongOrNull() ?: 4_000_000L
        val fullExtend: Boolean = System.getenv("PERM_FULL_EXTEND") == "1"
        val CHECK_COPY: Boolean = System.getenv("LUKS_WS_CHECK") == "1"
        val COPY_ON: Boolean = dialysis.util.Flags.on("LUKS_WS_COPY")
        val dpCopyOn: Boolean = dialysis.util.Flags.on("PERM_DP_COPY")
    }
    /** (2026-11-24) [gens]/[invGens] may share a read-only tail with other levels ([GenList]): a direct product or a
     *  window split gives every level all later generators, which as copies cost (levels x generators) references. */
    var gens: MutableList<Perm> = ArrayList()
    var invGens: MutableList<Perm> = ArrayList()
    /** -1 outside the orbit, -2 at the base point, else generator index. Sparse while the orbit is small (2026-11-24:
     *  one dense IntArray(n) per level was 730 MB on hj3-u30, ~10k levels at n = 18,300). */
    var label = Labels(n)
    var orbit = IntArray(0)

    fun addGen(g: Perm, gInv: Perm = g.inverse()) {
        gens.add(g); invGens.add(gInv)
        // 2026-11-23: the old orbit is closed under the old generators, so only the new generator is applied to it; all
        // generators are applied to the newly reached points (same orbit, same labels for old points; exact)
        if (orbit.isEmpty() || fullExtend) { extendOrbit(); return }
        val gi = gens.size - 1
        // 2026-11-24 (par regression): no boxed copy of the orbit, and a sparse g is applied through its support only
        // (points outside supp(g) are fixed, hence already in the orbit). Same orbit; a valid Schreier vector.
        val old = orbit.size
        var out = IntArray(0); var sz = 0
        fun push(y: Int) { if (sz == out.size) out = out.copyOf(maxOf(16, 2 * sz)); out[sz++] = y }
        if (g is SparsePerm && g.pts.size < old) { val pts = g.pts; val img = g.img
            for (j in pts.indices) if (label[pts[j]] != -1) { val y = img[j]; if (label[y] == -1) { label[y] = gi; push(y) } } }
        else for (k in 0 until old) { val y = g[orbit[k]]; if (label[y] == -1) { label[y] = gi; push(y) } }
        if (sz == 0) return
        var i = 0
        val sc = scan(); val cnt = sc?.size ?: gens.size
        while (i < sz) { val x = out[i++]; for (t in 0 until cnt) { val gj = sc?.get(t) ?: t; val y = gens[gj][x]; if (label[y] == -1) { label[y] = gj; push(y) } } }
        val o2 = orbit.copyOf(old + sz); System.arraycopy(out, 0, o2, old, sz); orbit = o2
    }

    /** Extend the Schreier tree after new generators: existing labels (hence existing coset representatives) are kept,
     *  only new orbit points get labels. Needed for the incremental Schreier-Sims: a Schreier generator tested once
     *  stays valid because its representatives never change. */
    fun extendOrbit() {
        if (orbit.isEmpty()) { recomputeOrbit(); return }
        val out = ArrayList<Int>(orbit.size + 16); orbit.forEach { out.add(it) }; var i = 0; val sc = scan(); val cnt = sc?.size ?: gens.size
        while (i < out.size) {
            val x = out[i++]
            for (t in 0 until cnt) { val gi = sc?.get(t) ?: t; val y = gens[gi][x]; if (label[y] == -1) { label[y] = gi; out.add(y) } }
        }
        orbit = out.toIntArray()
    }

    /** Orbit and Schreier labels of [src] (same point), when this level's generator list starts with src's generators at
     *  the same indices and every further generator fixes src's orbit pointwise. O(|orbit|). */
    fun copySameOrbit(src: ChainLevel) {
        require(src.point == point)
        repCache.clear(); invRepCache.clear()
        val lab = Labels(n); for (x in src.orbit) lab[x] = src.label[x]
        label = lab; orbit = src.orbit.copyOf()
        if (CHECK_COPY) { val o1 = orbit.sorted(); recomputeOrbit(); check(orbit.sorted() == o1) { "copySameOrbit: orbit differs at point $point" } }
    }

    fun recomputeOrbit() {
        repCache.clear(); invRepCache.clear()
        label = Labels(n); label[point] = -2
        val out = ArrayList<Int>(); out.add(point); var i = 0; val sc = scan(); val cnt = sc?.size ?: gens.size
        while (i < out.size) {
            val x = out[i++]
            for (t in 0 until cnt) { val gi = sc?.get(t) ?: t; val y = gens[gi][x]; if (label[y] == -1) { label[y] = gi; out.add(y) } }
        }
        orbit = out.toIntArray()
    }

    /** (2026-11-25, ATTACK_R S3: windowSplit rebuilt every level by a full orbit search, the top cost of the Luks pass)
     *  Orbit and Schreier labels taken from [src] (same point) when this level's generators are the generators of [src]
     *  that can move [point]'s orbit, plus generators fixing it: the orbit is then the same set and every label generator
     *  of [src] is present here; labels are remapped by identity. Returns false (caller recomputes) if a label generator
     *  is not among this level's scanned generators. LUKS_WS_CHECK=1 compares with [recomputeOrbit]. */
    fun copyOrbitFrom(src: ChainLevel): Boolean {
        val sc = scan(); val idx = java.util.IdentityHashMap<Perm, Int>()
        if (sc == null) for (i in gens.indices) idx[gens[i]] = i else for (i in sc) idx[gens[i]] = i
        val lab = Labels(n); val memo = HashMap<Int, Int>()
        for (x in src.orbit) {
            val old = src.label[x]
            if (old < 0) { lab[x] = old; continue }
            val ni = memo.getOrPut(old) { idx[src.gens[old]] ?: -1 }
            if (ni < 0) return false
            lab[x] = ni
        }
        repCache.clear(); invRepCache.clear(); label = lab; orbit = src.orbit.copyOf()
        if (CHECK_COPY) {
            val o1 = orbit.sorted(); recomputeOrbit()
            check(orbit.sorted() == o1) { "copyOrbitFrom: orbit differs at point $point (${o1.size} vs ${orbit.size})" }
        }
        return true
    }

    fun inOrbit(x: Int) = label[x] != -1
    /** Generator indices orbit computations apply; null = all (2026-11-24: no per-call IntArray(|gens|) -- addGen runs
     *  once per level per new generator, so that allocation was quadratic in the generator count, par regression). */
    private fun scan(): IntArray? = (gens as? GenList)?.scanIndices()

    // representatives never change once computed (incremental Schreier trees keep labels), so they can be cached
    // bounded (LRU): at most CACHE_INTS ints per cache, i.e. CACHE_INTS / n entries -- an unbounded cache cost 435 MB
    // per level on A5-K4 (orbit 3,600 at degree 15,120); small groups still keep every representative
    private val maxEntries = maxOf(16, (CACHE_INTS / maxOf(1, n)).toInt())
    // 2026-11-23: values are SoftReferences (the JVM clears them before an OutOfMemoryError): with ~1500 levels (a direct
    // product P on 3943 points, par) the per-level caps summed past the heap; a cleared entry is recomputed (exact)
    private val repCache = object : LinkedHashMap<Int, java.lang.ref.SoftReference<IntArray>>(64, 0.75f, true) { override fun removeEldestEntry(e: MutableMap.MutableEntry<Int, java.lang.ref.SoftReference<IntArray>>?) = size > maxEntries }
    private val invRepCache = object : LinkedHashMap<Int, java.lang.ref.SoftReference<IntArray>>(64, 0.75f, true) { override fun removeEldestEntry(e: MutableMap.MutableEntry<Int, java.lang.ref.SoftReference<IntArray>>?) = size > maxEntries }
    /** Cached coset representative and its inverse (sifting multiplies by the inverse). */
    fun repCached(x: Int): IntArray = repCache[x]?.get() ?: rep(x).also { repCache[x] = java.lang.ref.SoftReference(it) }
    fun invRep(x: Int): IntArray = invRepCache[x]?.get() ?: Perms.inv(repCached(x)).also { invRepCache[x] = java.lang.ref.SoftReference(it) }

    /** Coset representative u with point^u = x (x must be in the orbit). */
    fun rep(x: Int): IntArray {
        // walk back to the base point: x = y^g  =>  y = x^(g^-1); u_x = u_y * g
        val word = ArrayList<Int>(); var y = x
        while (label[y] != -2) { val gi = label[y]; word.add(gi); y = invGens[gi][y] }
        var u = Perms.id(n)
        // 2026-11-24: a sparse g changes u only where u's image is moved by g; tracking u^-1 makes that O(|supp g|)
        // (IntArray(n) { g[v[it]] } did a binary search per point for every sparse factor). Same u.
        var ui: IntArray? = null
        for (k in word.indices.reversed()) { val g = gens[word[k]]
            if (g is SparsePerm) {
                val inv = ui ?: Perms.inv(u).also { ui = it }
                val pts = g.pts; val img = g.img; val at = IntArray(pts.size) { inv[pts[it]] }
                for (j in pts.indices) { u[at[j]] = img[j]; inv[img[j]] = at[j] }
            } else { val v = u; u = IntArray(n) { g[v[it]] }; ui = null }
        }
        return u
    }
}

/** Schreier-vector labels: an open-addressing int map (default -1) that turns into a dense array once it holds more
 *  than n/16 entries. Same values as IntArray(n) { -1 }. */
class Labels(private val n: Int) {
    companion object { /** below this degree labels are dense from the start (2026-11-24: hashed lookups cost par's
     *  function steps ~2x; the sparse form is for memory at large n, hj3-u30 n = 18,300) */
        val DENSE_N: Int = System.getenv("PERM_LABELS_DENSE_N")?.toIntOrNull() ?: 8192 }
    private var dense: IntArray? = if (n <= DENSE_N) IntArray(n) { -1 } else null
    private var keys = IntArray(8) { -1 }; private var vals = IntArray(8); private var cnt = 0
    private fun slot(x: Int): Int { var i = (x * -0x61c88647).ushr(1) and (keys.size - 1); while (keys[i] != -1 && keys[i] != x) i = (i + 1) and (keys.size - 1); return i }
    operator fun get(x: Int): Int { dense?.let { return it[x] }; val i = slot(x); return if (keys[i] == x) vals[i] else -1 }
    operator fun set(x: Int, v: Int) {
        dense?.let { it[x] = v; return }
        val i = slot(x); if (keys[i] == x) { vals[i] = v; return }
        keys[i] = x; vals[i] = v; cnt++
        if (cnt * 16 > n) { val d = IntArray(n) { -1 }; for (j in keys.indices) if (keys[j] != -1) d[keys[j]] = vals[j]; dense = d; keys = IntArray(0); vals = IntArray(0); return }
        if (cnt * 2 > keys.size) { val ok = keys; val ov = vals; keys = IntArray(ok.size * 2) { -1 }; vals = IntArray(ok.size * 2)
            for (j in ok.indices) if (ok[j] != -1) { val t = slot(ok[j]); keys[t] = ok[j]; vals[t] = ov[j] } }
    }
}

/** A generator list made of shared read-only segments base[from..] (views, not copies) plus appended extras; indices
 *  are stable under add (labels refer to them). A segment with scan = false fixes every point the level's orbit can
 *  reach, so orbit computations skip it (an add switches skipping off: the new generator may move other points). */
class GenList(private val segs: List<Seg>) : AbstractMutableList<Perm>() {
    class Seg(val base: List<Perm>, val from: Int, val scan: Boolean) { val size get() = base.size - from }
    constructor(head: List<Perm>, base: List<Perm>, from: Int, tailFixesOrbit: Boolean) :
        this(listOf(Seg(head, 0, true), Seg(base, from, !tailFixesOrbit)))
    private val extra = ArrayList<Perm>()
    private var skipping = true
    private val segStart = IntArray(segs.size + 1).also { for (i in segs.indices) it[i + 1] = it[i] + segs[i].size }
    private val segTotal = segStart[segs.size]
    override val size get() = segTotal + extra.size
    override fun get(index: Int): Perm {
        if (index >= segTotal) return extra[index - segTotal]
        var i = 0; while (segStart[i + 1] <= index) i++
        val sg = segs[i]; return sg.base[sg.from + index - segStart[i]]
    }
    override fun add(index: Int, element: Perm) { require(index == size) { "GenList: append only" }; skipping = false; extra.add(element); scanCache = null }
    override fun set(index: Int, element: Perm): Perm = throw UnsupportedOperationException("GenList")
    override fun removeAt(index: Int): Perm = throw UnsupportedOperationException("GenList")
    override fun iterator(): MutableIterator<Perm> = object : MutableIterator<Perm> {
        var si = 0; var j = 0; var e = 0
        override fun hasNext(): Boolean { while (si < segs.size && j >= segs[si].size) { si++; j = 0 }; return si < segs.size || e < extra.size }
        override fun next(): Perm { if (!hasNext()) throw NoSuchElementException(); return if (si < segs.size) segs[si].let { it.base[it.from + j++] } else extra[e++] }
        override fun remove() = throw UnsupportedOperationException("GenList")
    }
    /** Indices orbit computations must apply. */
    private var scanCache: IntArray? = null
    fun scanIndices(): IntArray = scanCache ?: computeScan().also { scanCache = it }
    private fun computeScan(): IntArray {
        val out = ArrayList<Int>()
        for (i in segs.indices) if (!skipping || segs[i].scan) for (j in segStart[i] until segStart[i + 1]) out.add(j)
        for (j in extra.indices) out.add(segTotal + j)
        return out.toIntArray()
    }
    /** This list followed by the non-scanned segment base[from..] (generators fixing the level's orbit). */
    fun withTail(base: List<Perm>, from: Int): GenList =
        GenList(segs.map { Seg(it.base, it.from, it.scan || !skipping) } + listOf(Seg(ArrayList(extra), 0, true), Seg(base, from, false)))
    /** The segments including the appended extras (as a last scanned segment). */
    fun segments(): List<Seg> = segs + listOf(Seg(extra, 0, true))
    /** Distinct shared bases (for one pass over every generator of a chain without visiting a base twice). */
    fun bases(): List<List<Perm>> = segs.map { it.base } + listOf(extra)
    /** The same list with every element mapped by [f]; each shared base is mapped once per [cache] (keyed by identity). */
    fun mapShared(f: (Perm) -> Perm, cache: java.util.IdentityHashMap<List<Perm>, List<Perm>>): GenList =
        GenList(segs.map { Seg(cache.getOrPut(it.base) { it.base.map(f) }, it.from, it.scan || !skipping) }).also { r -> extra.forEach { r.add(f(it)) } }
    /** The elements satisfying [keep], in order, still shared: each base is filtered once per [cache] (filtered list
     *  and prefix counts), a segment base[from..] becomes filtered[count(from)..]. [f] maps the kept elements (identity
     *  or the matching inverse). */
    fun filterShared(keep: (Perm) -> Boolean, f: (Perm) -> Perm, cache: java.util.IdentityHashMap<List<Perm>, Pair<List<Perm>, IntArray>>): GenList {
        val r = GenList(segs.map { sg -> val (fb, cnt) = cache.getOrPut(sg.base) {
            val fl = ArrayList<Perm>(); val c = IntArray(sg.base.size + 1)
            for ((i, g) in sg.base.withIndex()) { c[i] = fl.size; if (keep(g)) fl.add(f(g)) }; c[sg.base.size] = fl.size; fl to c }
            Seg(fb, cnt[sg.from], sg.scan || !skipping) })
        for (g in extra) if (keep(g)) r.add(f(g))
        return r
    }
}

class PermGroup private constructor(val n: Int, val levels: List<ChainLevel>, val perms: List<Perm>) {
    /** Dense view of [perms] (a sparse generator is densified on access, soft-cached: read-only). */
    val generators: List<IntArray> = object : AbstractList<IntArray>() { override val size get() = perms.size; override fun get(index: Int) = perms[index].toArray() }

    val base: IntArray get() = IntArray(levels.size) { levels[it].point }
    val order: BigInteger get() = levels.fold(BigInteger.ONE) { acc, l -> acc.multiply(BigInteger.valueOf(l.orbit.size.toLong())) }
    val isTrivial: Boolean get() = levels.isEmpty()

    /** Residue of g after sifting, and the level where sifting stopped (levels.size = through every level). */
    fun sift(g0: IntArray): Pair<IntArray, Int> {
        var g = g0
        for ((i, l) in levels.withIndex()) {
            val beta = g[l.point]
            if (!l.inOrbit(beta)) return g to i
            if (beta != l.point) g = Perms.mul(g, l.invRep(beta))
        }
        return g to levels.size
    }

    operator fun contains(g: IntArray): Boolean { val (r, lv) = sift(g); return lv == levels.size && Perms.isId(r) }

    /** The pointwise stabiliser of base points 0..k-1 (strong generators of level k). */
    fun stabiliserGens(k: Int): List<IntArray> = if (k >= levels.size) emptyList() else levels[k].gens.map { it.toArray() }

    /** Pointwise stabiliser of [points] (any order): a new BSGS whose base starts with [points]. */
    fun pointwiseStabiliser(points: IntArray): PermGroup {
        val g = schreierSims(n, generators, points)
        val k = points.size
        return PermGroup(n, g.levels.drop(k).map { l -> ChainLevel(n, l.point).also { nl -> l.gens.forEach { nl.gens.add(it); nl.invGens.add(it.inverse()) }; nl.recomputeOrbit() } },
            if (k >= g.levels.size) emptyList() else g.levels[k].gens.toList())
    }

    fun orbits(): IntArray {
        val id = IntArray(n) { -1 }
        for (s0 in 0 until n) { if (id[s0] >= 0) continue; id[s0] = s0; val q = ArrayDeque<Int>(); q.add(s0)
            while (q.isNotEmpty()) { val x = q.removeFirst(); for (g in perms) { val y = g[x]; if (id[y] < 0) { id[y] = s0; q.add(y) } } } }
        return id
    }

    /** A uniformly random element: one random coset representative per level, multiplied up the chain. */
    fun randomElement(rnd: java.util.Random): IntArray {
        var g = Perms.id(n)
        for (i in levels.indices.reversed()) { val l = levels[i]; g = Perms.mul(g, l.repCached(l.orbit[rnd.nextInt(l.orbit.size)])) }
        return g
    }

    /**
     * The same group (same BSGS) with a short generating list: a few uniformly random elements, verified to generate by
     * the exact known-order build (ofOrder reaches |G| only if they generate G); falls back to the old list. Strong
     * generators of lifted kernels otherwise accumulate through the Luks recursion (orbit closures, block quotients).
     */
    fun withFewGenerators(seed: Long = 7L): PermGroup {
        if (fewGensThreshold <= 0 || generators.size <= fewGensThreshold || levels.isEmpty()) return this
        val rnd = java.util.Random(seed); val cand = ArrayList<IntArray>()
        repeat(2) { cand.add(randomElement(rnd)) }
        while (cand.size < minOf(generators.size, 12)) {
            val ok = try { ofOrder(n, cand, order, base, maxRounds = 50 * levels.size + 200); true } catch (e: IllegalStateException) { false }
            if (ok) return PermGroup(n, levels, cand.map { Perm.of(it) })
            cand.add(randomElement(rnd))
        }
        return this
    }

    /**
     * The same group in an extended action on {0..dn-1} ([ext] maps a permutation of {0..n-1} to one of {0..dn-1}
     * whose action on the extra points is induced, e.g. on pairs). The base lies in {0..n-1} and the action there is
     * unchanged, so this BSGS -- same base, same Schreier trees -- is a complete BSGS of the extended action: no new
     * Schreier-Sims. Shared strong generators stay shared (one extended copy and one inverse each).
     */
    fun extendedAction(dn: Int, ext: (IntArray) -> IntArray): PermGroup {
        val done = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
        fun e(g: Perm) = done.getOrPut(g) { val x = Perm.of(ext(g.toArray())); x to x.inverse() }
        val cg = java.util.IdentityHashMap<List<Perm>, List<Perm>>(); val ci = java.util.IdentityHashMap<List<Perm>, List<Perm>>()
        val nl = levels.map { l -> ChainLevel(dn, l.point).also { c -> val lg = l.gens; val li = l.invGens
            // shared tails stay shared (2026-11-24, memory); the base lies in {0..n-1}, so the tail still fixes the orbit
            if (lg is GenList && li is GenList) { c.gens = lg.mapShared({ e(it).first }, cg); c.invGens = lg.mapShared({ e(it).second }, ci) }
            else for (g in lg) { val (x, xi) = e(g); c.gens.add(x); c.invGens.add(xi) }
            c.recomputeOrbit() } }
        return PermGroup(dn, nl, perms.map { e(it).first })
    }

    fun isTransitive(on: IntArray): Boolean {
        if (on.isEmpty()) return true
        val seen = BooleanArray(n); seen[on[0]] = true; val out = ArrayList<Int>(); out.add(on[0]); var i = 0
        while (i < out.size) { val x = out[i++]; for (g in perms) { val y = g[x]; if (!seen[y]) { seen[y] = true; out.add(y) } } }
        return out.size == on.size
    }

    /**
     * Minimal block containing alpha and beta for the action on the orbit [orbit] (Atkinson: union-find closure of the
     * relation {alpha ~ beta} under the generators). Returns block id per point of [orbit] (index into [orbit] -> class).
     */
    fun minimalBlocks(orbit: IntArray, alpha: Int, beta: Int): Map<Int, Int> = Perms.minimalBlocks(generators, orbit, alpha, beta)
    fun isPrimitive(orbit: IntArray): Boolean = Perms.isPrimitive(generators, orbit)
    fun minimalBlockSystem(orbit: IntArray): Map<Int, Int>? = Perms.minimalBlockSystem(generators, orbit)

    /** Action on a union-closed set of points (an orbit or union of orbits): generators as permutations of 0..|on|-1. */
    fun actionOn(on: IntArray): List<IntArray> {
        val pos = HashMap<Int, Int>(on.size * 2); on.forEachIndexed { i, x -> pos[x] = i }
        return perms.map { g -> IntArray(on.size) { i -> pos.getValue(g[on[i]]) } }
    }

    /** Action on a block system (block id per point, ids 0..k-1): generators as permutations of the k blocks. */
    fun actionOnBlocks(blockOf: Map<Int, Int>): List<IntArray> {
        val k = blockOf.values.max() + 1
        val rep = IntArray(k) { -1 }; for ((x, b) in blockOf) if (rep[b] < 0) rep[b] = x
        // 2026-11-23: identities and repeated block permutations dropped (same group; a direct product P has thousands of
        // generators, most trivial on the blocks, and the exact Schreier-Sims on the quotient ran out of heap on par)
        val seen = HashSet<List<Int>>()
        return perms.map { g -> IntArray(k) { b -> blockOf.getValue(g[rep[b]]) } }.filter { q -> !Perms.isId(q) && seen.add(q.toList()) }
    }

    companion object {
        /** LUKS_FEWGENS: generator lists longer than this are shortened by [withFewGenerators] (default 0 = off: the
         *  verification costs more than it saves on S3 group CFI, 28.8 s vs 5.1 s on rc20). */
        val fewGensThreshold: Int = System.getenv("LUKS_FEWGENS")?.toInt() ?: 0
        /** PERM_OFORDER_LOG=1: one stderr line per randomised build (diagnostic, 2026-11-24 par regression). */
        val ofOrderLog: Boolean = System.getenv("PERM_OFORDER_LOG") == "1"

        /** A generating set of <gens> with at most log2|G| elements: keep a generator only if it is not already in the
         *  group generated by the kept ones (membership by sifting). For redundant generator lists (e.g. the 472 leaf
         *  automorphisms of one A5 gadget). */
        /** (2026-11-23, playbook S2c) [reduceGenerators] without the restart per kept generator: ONE Schreier-Sims on all
         *  of [gens] gives the order; then the shortest prefix of length 1, 2, 4, ... generating a group of that order
         *  (O(log |gens|) Schreier-Sims runs). Returns the prefix and its group. Exact (same group); the prefix may be up
         *  to twice longer than reduceGenerators' set. */
        fun reduceFast(n: Int, gens0: List<IntArray>): Pair<List<IntArray>, PermGroup> {
            val gens = gens0.filter { !Perms.isId(it) }
            if (gens.isEmpty()) return emptyList<IntArray>() to schreierSims(n, emptyList(), IntArray(0))
            val full = schreierSims(n, gens, IntArray(0)); val target = full.order
            var k = 1
            while (k < gens.size) { val p = schreierSims(n, gens.take(k), IntArray(0)); if (p.order == target) return gens.take(k) to p; k *= 2 }
            return gens to full
        }

        fun reduceGenerators(n: Int, gens: List<IntArray>): List<IntArray> {
            val kept = ArrayList<IntArray>(); var G: PermGroup? = null
            for (g in gens) {
                if (Perms.isId(g)) continue
                val cur = G
                if (cur != null && g in cur) continue
                kept.add(g); G = schreierSims(n, kept, IntArray(0))
            }
            return kept
        }

        /**
         * Group generated by [gens] when its order [target] is KNOWN (e.g. a kernel of order |K|/|K^B|, or the same group
         * in a faithful extended action). Randomised Schreier-Sims: sift random elements (product replacement) and add the
         * residues as strong generators until the order equals [target]. Exact on return: the chain's order equals the
         * true order, so the BSGS is complete. Throws if [maxRounds] random elements do not reach the target (then the
         * target was wrong).
         */
        fun ofOrder(n: Int, gens: List<IntArray>, target: java.math.BigInteger, initialBase: IntArray = IntArray(0), seed: Long = 1L,
                    maxRounds: Int = 1_000_000, dropTrivial: Boolean = false, uniform: ((java.util.Random) -> IntArray)? = null): PermGroup {
            val tOf = System.currentTimeMillis()
            val g0 = gens.filter { !Perms.isId(it) }
            val g0p = g0.map { Perm.of(it) }
            val levels = ArrayList<ChainLevel>()
            val basePts = ArrayList<Int>(); initialBase.forEach { if (it !in basePts) basePts.add(it) }
            for (p in basePts) levels.add(ChainLevel(n, p).also { it.recomputeOrbit() })
            fun orderNow() = levels.fold(java.math.BigInteger.ONE) { a, l -> a.multiply(java.math.BigInteger.valueOf(l.orbit.size.toLong())) }
            fun addResidue(g: IntArray) {
                var h = g
                for (j in 0 until levels.size) {
                    val l = levels[j]; val beta = h[l.point]
                    if (!l.inOrbit(beta)) { val hp = Perm.of(h); val hi = hp.inverse(); for (k in 0..j) levels[k].addGen(hp, hi); return }
                    if (beta != l.point) h = Perms.mul(h, l.invRep(beta))
                }
                if (!Perms.isId(h)) { val l = ChainLevel(n, Perms.movedPoint(h)); l.recomputeOrbit(); levels.add(l); val hp = Perm.of(h); val hi = hp.inverse(); for (k in 0 until levels.size) levels[k].addGen(hp, hi) }
            }
            if (target == java.math.BigInteger.ONE || g0.isEmpty()) return PermGroup(n, if (dropTrivial) levels.filter { it.orbit.size > 1 } else { val ib = initialBase.toHashSet(); levels.filter { it.orbit.size > 1 || it.point in ib } }, g0p)
            val rnd = java.util.Random(seed)
            // (2026-11-26) [uniform]: uniformly random elements of the group (e.g. from an existing chain of it, for a base
            // change; Z3 m96: sifting 5500 generators and product replacement over a 5500-element pool cost ~20 s per base
            // change on 7014 points). No initial sift, no product replacement; exact by the same order check.
            if (uniform != null) {
                var rounds = 0
                while (orderNow() < target) { if (++rounds > maxRounds) error("ofOrder: target $target not reached (order ${orderNow()}) -- wrong target?"); addResidue(uniform(rnd)) }
                check(orderNow() == target) { "ofOrder overshoot: ${orderNow()} > $target" }
                if (ofOrderLog) System.err.println("OFORDER uniform n=$n gens=${g0.size} base0=${initialBase.size} levels=${levels.size} rounds=$rounds ms=${System.currentTimeMillis() - tOf} bits=${target.bitLength()}")
                return PermGroup(n, if (dropTrivial) levels.filter { it.orbit.size > 1 } else { val ib = initialBase.toHashSet(); levels.filter { it.orbit.size > 1 || it.point in ib } }, g0p)
            }
            for (g in g0) addResidue(g)
            val pool = ArrayList<IntArray>(); repeat(maxOf(10, g0.size)) { pool.add(g0[it % g0.size]) }
            var acc = Perms.id(n)
            var rounds = 0
            while (orderNow() < target) {
                if (++rounds > maxRounds) error("ofOrder: target $target not reached (order ${orderNow()}) -- wrong target?")
                val i = rnd.nextInt(pool.size); var j = rnd.nextInt(pool.size - 1); if (j >= i) j++
                pool[i] = if (rnd.nextBoolean()) Perms.mul(pool[i], pool[j]) else Perms.mul(pool[i], Perms.inv(pool[j]))
                acc = Perms.mul(acc, pool[i])
                addResidue(acc)
            }
            check(orderNow() == target) { "ofOrder overshoot: ${orderNow()} > $target" }
            if (ofOrderLog) System.err.println("OFORDER n=$n gens=${g0.size} base0=${initialBase.size} levels=${levels.size} rounds=$rounds ms=${System.currentTimeMillis() - tOf} bits=${target.bitLength()} from=${Thread.currentThread().stackTrace.getOrNull(3)?.let { "${it.methodName}:${it.lineNumber}" }}")
            return PermGroup(n, if (dropTrivial) levels.filter { it.orbit.size > 1 } else { val ib = initialBase.toHashSet(); levels.filter { it.orbit.size > 1 || it.point in ib } }, g0p)
        }

        /** (2026-11-23, playbook S2c) Direct product of groups with disjoint supports: factor i acts on the points
         *  [supports][i] of {0..n-1} (local point x = global supports[i][x]). The stabiliser chain is the concatenation of
         *  the factors' chains: level j of factor i keeps factor i's level-j strong generators plus ALL strong generators of
         *  the later factors (they fix factor i's points, so these generate the stabiliser of the earlier base points).
         *  Exact; no Schreier-Sims and no random elements. */
        /** The subgroup of [g] given by its chain from level [k] on (the pointwise stabiliser of the first k base points);
         *  the level objects are shared (same generators, same Schreier trees). */
        fun suffix(g: PermGroup, k: Int): PermGroup =
            PermGroup(g.n, g.levels.drop(k), if (k < g.levels.size) distinctGens(g.levels.drop(k)).map { it.first } else emptyList())

        /** Distinct strong generators (with their stored inverses) of [levels]: exactly the union of the levels' lists.
         *  A shared base is read once, from the smallest offset any level uses (the levels' segments of one base are
         *  suffixes of it, so their union is the suffix from the smallest offset). */
        fun distinctGens(levels: List<ChainLevel>): List<Pair<Perm, Perm>> {
            val minFrom = java.util.IdentityHashMap<List<Perm>, Int>(); val invBase = java.util.IdentityHashMap<List<Perm>, List<Perm>>()
            val order = ArrayList<List<Perm>>()
            val out = ArrayList<Pair<Perm, Perm>>(); val seen = java.util.IdentityHashMap<Perm, Boolean>()
            for (l in levels) { val lg = l.gens; val li = l.invGens
                if (lg is GenList && li is GenList) { val sg = lg.segments(); val si = li.segments()
                    for (t in sg.indices) { val bse = sg[t].base; val f = sg[t].from
                        val old = minFrom[bse]; if (old == null) { order.add(bse); invBase[bse] = si[t].base; minFrom[bse] = f } else if (f < old) minFrom[bse] = f } }
                else for ((j, h) in lg.withIndex()) if (seen.put(h, true) == null) out.add(h to li[j]) }
            for (bse in order) { val ib = invBase.getValue(bse); for (j in minFrom.getValue(bse) until bse.size) { val h = bse[j]; if (seen.put(h, true) == null) out.add(h to ib[j]) } }
            return out
        }

        /** (2026-11-26) G restricted to {0..n2-1}, when every generator preserves that set and every base point lies in it
         *  (an extended action's kernel that fixes the added points). Same levels: generators restricted (shared lists
         *  mapped once), Schreier vectors reused (generator indices unchanged); same order. Exact; no Schreier-Sims. */
        fun restrictTo(g: PermGroup, n2: Int): PermGroup {
            val pm = java.util.IdentityHashMap<Perm, Perm>()
            fun f(p: Perm): Perm = pm.getOrPut(p) {
                if (p is SparsePerm) { val keep = p.pts.indices.filter { p.pts[it] < n2 }
                    Perm.sparse(n2, IntArray(keep.size) { p.pts[keep[it]] }, IntArray(keep.size) { p.img[keep[it]] }) }
                else { val a = p.toArray(); require((n2 until a.size).all { a[it] >= n2 }) { "restrictTo: a generator moves {0..${n2 - 1}}" }; Perm.of(a.copyOf(n2)) } }
            val cache = java.util.IdentityHashMap<List<Perm>, List<Perm>>()
            val levels = g.levels.map { l -> require(l.point < n2) { "restrictTo: base point ${l.point} >= $n2" }
                val l2 = ChainLevel(n2, l.point); val lg = l.gens; val li = l.invGens
                l2.gens = if (lg is GenList) lg.mapShared(::f, cache) else lg.mapTo(ArrayList()) { f(it) }
                l2.invGens = if (li is GenList) li.mapShared(::f, cache) else li.mapTo(ArrayList()) { f(it) }
                l2.label = l.label; l2.orbit = l.orbit; l2 }
            return PermGroup(n2, levels, distinctGens(levels).map { it.first })
        }

        /** (2026-11-24) G on n points from G^U = S and the kernel K = G_(U): [sLevels] = per S-level its base point (in
         *  {0..n-1}, a point of U) and lifted strong generators with inverses (elements of G restricting to S's strong
         *  generators of that level), [kernel] = a chain of K on n points (every generator fixes U pointwise). Chain = the
         *  U-levels (lifted generators + all kernel generators as a non-scanned tail: they fix U, so the orbits are S's)
         *  then K's levels; |G| = |S| |K|. Exact; no Schreier-Sims. */
        fun extendByKernel(n: Int, sLevels: List<Pair<Int, List<Pair<Perm, Perm>>>>, kernel: PermGroup): PermGroup {
            val kg = distinctGens(kernel.levels); val kG = kg.map { it.first }; val kI = kg.map { it.second }
            val levels = ArrayList<ChainLevel>()
            for ((pt, gs) in sLevels) { val l = ChainLevel(n, pt)
                l.gens = GenList(listOf(GenList.Seg(gs.map { it.first }, 0, true), GenList.Seg(kG, 0, false)))
                l.invGens = GenList(listOf(GenList.Seg(gs.map { it.second }, 0, true), GenList.Seg(kI, 0, false)))
                l.recomputeOrbit(); levels.add(l) }
            levels.addAll(kernel.levels)
            val sG = ArrayList<Perm>(); val seen = java.util.IdentityHashMap<Perm, Boolean>()
            for ((_, gs) in sLevels) for ((h, _) in gs) if (seen.put(h, true) == null) sG.add(h)
            return PermGroup(n, levels, sG + kG)
        }

        fun directProduct(n: Int, factors: List<Pair<PermGroup, IntArray>>): PermGroup {
            // lifted generator: moves only c[supp(h)] -- sparse (2026-11-24)
            fun lift(h: Perm, c: IntArray): Perm { val sp = h.support(); val ord = sp.indices.sortedBy { c[sp[it]] }
                return Perm.sparse(n, IntArray(sp.size) { c[sp[ord[it]]] }, IntArray(sp.size) { c[h[sp[ord[it]]]] }) }
            val fs = factors.filter { it.first.levels.isNotEmpty() }
            // one lifted copy (and one inverse) per distinct strong generator, shared by reference across levels
            val liftedLevels = fs.map { (grp, c) -> val memo = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
                // identity support on all n points (a kernel factor): reuse the arrays and their stored inverses (2026-11-24, memory)
                val idc = c.size == n && c.indices.all { c[it] == it }
                if (idc && grp.levels.all { it.gens is GenList && it.invGens is GenList }) grp.levels.map { l -> c[l.point] to emptyList<Pair<Perm, Perm>>() }
                else if (idc || System.getenv("PERM_DP_REDUCE") != "1")   // 2026-11-24: reduction default off (par 4.8x slower to its marker step); PERM_DP_REDUCE=1 enables
                    grp.levels.map { l -> c[l.point] to l.gens.mapIndexed { gi, h -> memo.getOrPut(h) { if (idc) h to l.invGens[gi] else { val q = lift(h, c); q to q.inverse() } } } }
                else {
                    // (2026-11-24, memory: every lifted strong generator costs 2n ints) a smaller strong generating set,
                    // bottom-up: level i keeps the generators kept below it and adds its own until the orbit of its base
                    // point reaches the old orbit size. Exact: <S_i> lies in the old level-i group and has the same orbit
                    // sizes at every level below, so it has the same order, i.e. it is that group.
                    val d = grp.n; val kept = ArrayList<Perm>(); val cnt = IntArray(grp.levels.size)
                    for (i in grp.levels.indices.reversed()) {
                        val l = grp.levels[i]
                        // orbit of the base point under the kept generators, extended as generators are added
                        val seen = BooleanArray(d); val orb = ArrayList<Int>(); seen[l.point] = true; orb.add(l.point)
                        fun close(from: Int) { var j = from; while (j < orb.size) { val x = orb[j++]; for (h in kept) { val y = h[x]; if (!seen[y]) { seen[y] = true; orb.add(y) } } } }
                        close(0)
                        for (h in l.gens) {
                            if (orb.size >= l.orbit.size) break
                            if (orb.all { seen[h[it]] }) continue          // the orbit is closed under h: h adds nothing here
                            kept.add(h); val before = orb.size
                            for (j in 0 until before) { val y = h[orb[j]]; if (!seen[y]) { seen[y] = true; orb.add(y) } }
                            close(0)
                        }
                        check(orb.size == l.orbit.size) { "directProduct: reduced orbit ${orb.size} != ${l.orbit.size}" }
                        cnt[i] = kept.size
                    }
                    grp.levels.mapIndexed { i, l -> c[l.point] to kept.subList(0, cnt[i]).map { h -> memo.getOrPut(h) { val q = lift(h, c); q to q.inverse() } } }
                } }
            // a factor kept as is (identity support, GenList levels): its levels' lists are reused below, its distinct
            // generators are read once per shared base
            val keepAs = fs.map { (grp, c) -> c.size == n && c.indices.all { c[it] == it } && grp.levels.all { it.gens is GenList && it.invGens is GenList } }
            val allStrong = fs.indices.map { i -> if (keepAs[i]) distinctGens(fs[i].first.levels) else liftedLevels[i].flatMap { it.second }.distinctBy { System.identityHashCode(it.first) } }
            // later factors' strong generators: one flat list, each level takes a suffix view (2026-11-24, memory)
            val flatG = ArrayList<Perm>(); val flatI = ArrayList<Perm>(); val start = IntArray(fs.size + 1)
            for (i in fs.indices) { start[i] = flatG.size; for ((h, hi) in allStrong[i]) { flatG.add(h); flatI.add(hi) } }
            start[fs.size] = flatG.size
            val levels = ArrayList<ChainLevel>()
            for (i in fs.indices) {
                if (keepAs[i]) { for (ol in fs[i].first.levels) { val l = ChainLevel(n, ol.point)
                    l.gens = (ol.gens as GenList).withTail(flatG, start[i + 1]); l.invGens = (ol.invGens as GenList).withTail(flatI, start[i + 1])
                    // (2026-11-26, Z4 m96: half of the refine pass was this orbit search) ol's generators keep their indices
                    // and the appended ones (later factors) fix this factor's points: same orbit, same labels. PERM_DP_COPY=0:
                    // recompute.
                    if (ChainLevel.dpCopyOn) l.copySameOrbit(ol) else l.recomputeOrbit(); levels.add(l) }; continue }
                for ((pt, gs) in liftedLevels[i]) {
                    val l = ChainLevel(n, pt)
                    l.gens = GenList(gs.map { it.first }, flatG, start[i + 1], true); l.invGens = GenList(gs.map { it.second }, flatI, start[i + 1], true)
                    l.recomputeOrbit(); levels.add(l)
                }
            }
            return PermGroup(n, levels, allStrong.flatten().map { it.first })
        }

        /** (2026-11-23) [k] relabelled onto the window [w] (local point i = global w[i]) when every generator of [k] fixes
         *  every point outside [w] and every base point lies in [w]: the chain is transported level by level (same
         *  orbits, same order); no Schreier-Sims. Returns null if the condition fails. */
        fun transport(k: PermGroup, w: IntArray): PermGroup? {
            val loc = IntArray(k.n) { -1 }; for (i in w.indices) loc[w[i]] = i
            if (k.levels.any { loc[it.point] < 0 }) return null
            if (k.perms.any { g -> g.support().any { x -> loc[x] < 0 } }) return null
            val memo = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
            fun tr(g: Perm) = memo.getOrPut(g) { val q = relabel(g, loc, w.size); q to q.inverse() }
            if (w.size == k.n && w.indices.all { w[it] == it }) return k   // identity relabelling (2026-11-24, memory)
            val cg = java.util.IdentityHashMap<List<Perm>, List<Perm>>(); val ci = java.util.IdentityHashMap<List<Perm>, List<Perm>>()
            val levels = k.levels.map { l -> ChainLevel(w.size, loc[l.point]).also { nl ->
                // level generators lie in <generators>, so they fix the points outside w as well (checked above)
                val lg = l.gens
                val li = l.invGens
                if (lg is GenList && li is GenList) { nl.gens = lg.mapShared({ tr(it).first }, cg); nl.invGens = li.mapShared({ tr(it).first }, ci) }
                else for (h in lg) { val (q, qi) = tr(h); nl.gens.add(q); nl.invGens.add(qi) }
                nl.recomputeOrbit() } }
            return PermGroup(w.size, levels, k.perms.map { tr(it).first })
        }

        /** (2026-11-23) Window split = base change without Schreier-Sims when [k] splits along the window [w]: every
         *  strong generator (any level) moves only points of w or only points outside w. Then K = K1 x K2 (K1 supported
         *  in w, K2 outside), and a chain with the w-levels first is the old chain reordered: a w-level keeps its w-
         *  generators plus ALL outside generators (they fix w, so its orbit is unchanged), an outside level keeps its
         *  outside generators (K1 is stabilised to 1 by the w-levels). Returns (chain with w first, number of w-levels,
         *  K^w on local points, kernel K_(w) = K2 on n points), or null if some strong generator straddles w or an order
         *  check fails. */
        class WindowSplit(val kb: PermGroup, val nl: Int, val kw: PermGroup, val kernel: PermGroup)
        fun windowSplit(k: PermGroup, w: IntArray): WindowSplit? {
            val n = k.n; val loc = IntArray(n) { -1 }; for (i in w.indices) loc[w[i]] = i
            val side = java.util.IdentityHashMap<Perm, Int>()   // 1 = inside w, 2 = outside, 0 = identity
            fun sideOf(g: Perm): Int = side.getOrPut(g) { var a = false; var b = false
                for (x in g.support()) { if (loc[x] >= 0) a = true else b = true; if (a && b) break }
                if (a && b) -1 else if (a) 1 else if (b) 2 else 0 }
            // every generator once: shared bases of GenList levels are visited once (2026-11-24: per-level scans of the
            // shared tails were quadratic on parz-m110)
            val dg = distinctGens(k.levels); val allG = dg.map { it.first }
            val invOf = java.util.IdentityHashMap<Perm, Perm>(); for ((h, hi) in dg) invOf[h] = hi
            for (g in allG) if (sideOf(g) < 0) return null
            val outAll = allG.filter { sideOf(it) == 2 }
            val wLevels = k.levels.filter { loc[it.point] >= 0 }; val oLevels = k.levels.filter { loc[it.point] < 0 }
            val outAllI = outAll.map { invOf.getOrPut(it) { it.inverse() } }
            val fc1 = java.util.IdentityHashMap<List<Perm>, Pair<List<Perm>, IntArray>>(); val fi1 = java.util.IdentityHashMap<List<Perm>, Pair<List<Perm>, IntArray>>()
            val fc2 = java.util.IdentityHashMap<List<Perm>, Pair<List<Perm>, IntArray>>(); val fi2 = java.util.IdentityHashMap<List<Perm>, Pair<List<Perm>, IntArray>>()
            // the level's generators on one side, shared where the level's list is
            fun sideGens(l: ChainLevel, sd: Int): Pair<MutableList<Perm>, MutableList<Perm>> {
                val lg = l.gens; val li = l.invGens
                // the stored inverse lists are filtered by their own elements (same support, so same side; same order):
                // no new inverses (2026-11-24: computing them for whole shared lists ran pcon-K4-m40 out of heap)
                return if (lg is GenList && li is GenList) lg.filterShared({ sideOf(it) == sd }, { it }, if (sd == 1) fc1 else fc2) to
                                          li.filterShared({ sideOf(it) == sd }, { it }, if (sd == 1) fi1 else fi2)
                else lg.indices.filter { sideOf(lg[it]) == sd }.let { ix -> ix.map { lg[it] }.toMutableList() to ix.map { li[it] }.toMutableList() }
            }
            val wSide = wLevels.map { sideGens(it, 1) }
            val newW = wLevels.mapIndexed { j, l -> ChainLevel(n, l.point).also { c ->
                val (own, ownI) = wSide[j]
                // outAll fixes the w-orbit: a non-scanned segment
                c.gens = GenList(listOf(GenList.Seg(own, 0, true), GenList.Seg(outAll, 0, false)))
                c.invGens = GenList(listOf(GenList.Seg(ownI, 0, true), GenList.Seg(outAllI, 0, false)))
                if (!(ChainLevel.COPY_ON && c.copyOrbitFrom(l))) c.recomputeOrbit() } }
            val newO = oLevels.map { l -> ChainLevel(n, l.point).also { c ->
                val (og, oi) = sideGens(l, 2); c.gens = og; c.invGens = oi
                if (!(ChainLevel.COPY_ON && c.copyOrbitFrom(l))) c.recomputeOrbit() } }
            val kb = PermGroup(n, newW + newO, k.perms)
            if (kb.order != k.order) return null
            val memo = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
            fun tr(g: Perm) = memo.getOrPut(g) { val q = relabel(g, loc, w.size); q to q.inverse() }
            val tc = java.util.IdentityHashMap<List<Perm>, List<Perm>>(); val ti = java.util.IdentityHashMap<List<Perm>, List<Perm>>()
            val kwLevels = wLevels.mapIndexed { j, l -> ChainLevel(w.size, loc[l.point]).also { c ->
                val (own, ownI) = wSide[j]
                if (own is GenList && ownI is GenList) { c.gens = own.mapShared({ tr(it).first }, tc); c.invGens = ownI.mapShared({ tr(it).first }, ti) }
                else for (g in own) { val (q, qi) = tr(g); c.gens.add(q); c.invGens.add(qi) }
                c.recomputeOrbit() } }
            val wGens = allG.filter { sideOf(it) == 1 }
            val kw = PermGroup(w.size, kwLevels, wGens.map { tr(it).first })
            val kernel = PermGroup(n, newO, outAll)
            if (kw.order.multiply(kernel.order) != k.order) return null
            return WindowSplit(kb, wLevels.size, kw, kernel)
        }

        /**
         * (2026-11-24) Base change with the window [w] first, without a global randomised Schreier-Sims. The strong
         * generators of [k] fall into components (points joined when one generator moves both); K is the direct product
         * of the subgroups K_C generated by each component's generators (disjoint supports), and K_C's chain is k's levels
         * with base points in C, restricted to C's generators. A component inside w or outside w keeps its levels; a
         * component that straddles w gets a new chain with its w-points first by a base change in C's own coordinates
         * (randomised Schreier-Sims with KNOWN order |K_C|, exact on return, degree |C|). The result interleaves:
         * all w-levels (component by component), then all other levels; each level keeps its own generators and, as a
         * non-scanned tail, the generators of the stabiliser in the other components (they fix its orbit). K^w and the
         * kernel K_(w) follow. Returns null if w is not a union of K-orbits on the moved points or an order check fails.
         * Exact: same group, orders checked.
         */
        fun windowSplitComponents(k: PermGroup, w: IntArray): WindowSplit? {
            val n = k.n; val loc = IntArray(n) { -1 }; for (i in w.indices) loc[w[i]] = i
            val dg = distinctGens(k.levels).filter { !it.first.isId }
            if (dg.isEmpty()) return null
            val par = IntArray(n) { it }
            fun find(x: Int): Int { var y = x; while (par[y] != y) { par[y] = par[par[y]]; y = par[y] }; return y }
            for ((g, _) in dg) { val sp = g.support(); val r0 = find(sp[0]); for (x in sp) { val r = find(x); if (r != r0) par[r] = r0 } }
            val compOf = HashMap<Int, Int>(); val compPts = ArrayList<ArrayList<Int>>()
            for ((g, _) in dg) for (x in g.support()) compOf.getOrPut(find(x)) { compPts.add(ArrayList()); compPts.size - 1 }
            val inC = IntArray(n) { -1 }; for (x in 0 until n) { val c = compOf[find(x)]; if (c != null) inC[x] = c }
            for (x in 0 until n) if (inC[x] >= 0) compPts[inC[x]].add(x)
            val nc = compPts.size
            val gensOf = Array(nc) { ArrayList<Pair<Perm, Perm>>() }; for (p in dg) gensOf[inC[p.first.support()[0]]].add(p)
            // levels of each component (base point in C, orbit > 1), with the component's level generators
            val compLevels = Array(nc) { ArrayList<Pair<Int, List<Pair<Perm, Perm>>>>() }
            val cacheG = HashMap<Int, java.util.IdentityHashMap<List<Perm>, Pair<List<Perm>, IntArray>>>()
            val cacheI = HashMap<Int, java.util.IdentityHashMap<List<Perm>, Pair<List<Perm>, IntArray>>>()
            for (l in k.levels) { if (l.orbit.size <= 1) continue; val c = inC[l.point]; if (c < 0) return null
                val lg = l.gens; val li = l.invGens
                val own: List<Pair<Perm, Perm>> = if (lg is GenList && li is GenList) {
                    val fg = lg.filterShared({ !it.isId && inC[it.support()[0]] == c }, { it }, cacheG.getOrPut(c) { java.util.IdentityHashMap() })
                    val fi = li.filterShared({ !it.isId && inC[it.support()[0]] == c }, { it }, cacheI.getOrPut(c) { java.util.IdentityHashMap() })
                    // filterShared filters li by li's own elements (the inverses): same support, same component, same order
                    fg.indices.map { fg[it] to fi[it] }
                } else lg.indices.filter { !lg[it].isId && inC[lg[it].support()[0]] == c }.map { lg[it] to li[it] }
                compLevels[c].add(l.point to own) }
            // classify: 0 = no w point, 1 = all moved points in w, 2 = straddles
            val kind = IntArray(nc) { c -> val a = compPts[c].count { loc[it] >= 0 }; if (a == 0) 0 else if (a == compPts[c].size) 1 else 2 }
            // per component: (w-levels, other levels) as (point, own generators)
            val wL = Array(nc) { ArrayList<Pair<Int, List<Pair<Perm, Perm>>>>() }; val oL = Array(nc) { ArrayList<Pair<Int, List<Pair<Perm, Perm>>>>() }
            for (c in 0 until nc) {
                when (kind[c]) {
                    0 -> oL[c].addAll(compLevels[c])
                    1 -> wL[c].addAll(compLevels[c])
                    else -> {
                        val pts = compPts[c].toIntArray(); val lc = IntArray(n) { -1 }; for (i in pts.indices) lc[pts[i]] = i
                        val ordC = compLevels[c].fold(BigInteger.ONE) { a, (pt, _) -> a.multiply(BigInteger.valueOf(k.levels.first { it.point == pt }.orbit.size.toLong())) }
                        val gl = gensOf[c].map { relabel(it.first, lc, pts.size).toArray() }
                        val wb = pts.filter { loc[it] >= 0 }.map { lc[it] }.toIntArray()
                        if (System.getenv("PERM_COMP_DIAG") == "1") {
                            // cost profile for a base swap: levels of C, w-points of C, inversions (non-w base point before a w base point)
                            val lv = compLevels[c]; var nonW = 0L; var inv = 0L
                            for ((pt, _) in lv) if (loc[pt] >= 0) inv += nonW else nonW++
                            val supp = gensOf[c].map { it.first.support().size }
                            System.err.println("COMPDIAG n=$n |w|=${w.size} comps=$nc kinds=${(0..2).map { kd -> kind.count { it == kd } }} straddle C: |C|=${pts.size} |C n w|=${wb.size} " +
                                "levels=${lv.size} wLevels=${lv.count { loc[it.first] >= 0 }} inversions=$inv gens=${gensOf[c].size} supp(min/med/max)=${supp.minOrNull()}/${supp.sorted().getOrNull(supp.size / 2)}/${supp.maxOrNull()} " +
                                "log10|K_C|=${"%.1f".format(ordC.toString().length - 1.0)}")
                        }
                        val gc = ofOrder(pts.size, gl, ordC, wb, dropTrivial = true)
                        val back = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
                        fun up(h: Perm) = back.getOrPut(h) { val q = relabel(h, pts, n); q to q.inverse() }
                        for (lv in gc.levels) { if (lv.orbit.size <= 1) continue
                            val e = pts[lv.point] to distinctGens(listOf(lv)).map { up(it.first) }
                            if (loc[pts[lv.point]] >= 0) wL[c].add(e) else oL[c].add(e) }
                        if (gc.order != ordC) return null
                    }
                }
            }
            // w-levels must come before other levels inside each component: check every w-level base point precedes
            // (true by construction: kinds 1, 0 trivially; kind 2 by the prescribed base) and the w-part fixes w after it
            val wComps = (0 until nc).filter { wL[it].isNotEmpty() }
            val oComps = (0 until nc).filter { oL[it].isNotEmpty() }
            fun kern0(c: Int): List<Pair<Perm, Perm>> = if (oL[c].isNotEmpty()) oL[c][0].second else emptyList()
            fun allOf(c: Int): List<Pair<Perm, Perm>> = gensOf[c]
            // tails. W-level of wComps[i]: kern0 of wComps[0..i-1] (as a suffix of the reversed list), all gens of
            // wComps[i+1..] and of components without w-levels.
            // kRev = kern0(w_{m-1}) ... kern0(w_0): the components w_0..w_{i-1} are its suffix from kFrom[i]
            val kRev = ArrayList<Pair<Perm, Perm>>(); for (i in wComps.indices.reversed()) kRev.addAll(kern0(wComps[i]))
            val kFrom = IntArray(wComps.size + 1); run { var acc = 0; for (i in 0..wComps.size) { kFrom[i] = kRev.size - acc; if (i < wComps.size) acc += kern0(wComps[i]).size } }
            val allW = ArrayList<Pair<Perm, Perm>>(); val aStart = IntArray(wComps.size + 1)
            for ((i, c) in wComps.withIndex()) { aStart[i] = allW.size; allW.addAll(allOf(c)) }; aStart[wComps.size] = allW.size
            val outOnly = (0 until nc).filter { wL[it].isEmpty() }.flatMap { allOf(it) }
            val kRevG = kRev.map { it.first }; val kRevI = kRev.map { it.second }
            val allWG = allW.map { it.first }; val allWI = allW.map { it.second }
            val outG = outOnly.map { it.first }; val outI = outOnly.map { it.second }
            val levels = ArrayList<ChainLevel>()
            for ((i, c) in wComps.withIndex()) for ((pt, own) in wL[c]) { val l = ChainLevel(n, pt)
                l.gens = GenList(listOf(GenList.Seg(own.map { it.first }, 0, true), GenList.Seg(kRevG, kFrom[i], false), GenList.Seg(allWG, aStart[i + 1], false), GenList.Seg(outG, 0, false)))
                l.invGens = GenList(listOf(GenList.Seg(own.map { it.second }, 0, true), GenList.Seg(kRevI, kFrom[i], false), GenList.Seg(allWI, aStart[i + 1], false), GenList.Seg(outI, 0, false)))
                l.recomputeOrbit(); levels.add(l) }
            val nlW = levels.size
            // other levels, component by component: own + kern0 of the later components (suffix of a flat list)
            val k0 = ArrayList<Pair<Perm, Perm>>(); val k0Start = IntArray(oComps.size + 1)
            for ((j, c) in oComps.withIndex()) { k0Start[j] = k0.size; k0.addAll(kern0(c)) }; k0Start[oComps.size] = k0.size
            val k0G = k0.map { it.first }; val k0I = k0.map { it.second }
            for ((j, c) in oComps.withIndex()) for ((pt, own) in oL[c]) { val l = ChainLevel(n, pt)
                l.gens = GenList(own.map { it.first }, k0G, k0Start[j + 1], true); l.invGens = GenList(own.map { it.second }, k0I, k0Start[j + 1], true)
                l.recomputeOrbit(); levels.add(l) }
            val kb = PermGroup(n, levels, k.perms)
            if (kb.order != k.order) return null
            // K^w: w-levels restricted to w (own generators restricted; tail: later w-components' generators restricted)
            val rmemo = java.util.IdentityHashMap<Perm, Pair<Perm, Perm>>()
            fun rw(h: Perm) = rmemo.getOrPut(h) { val sp = h.support().filter { loc[it] >= 0 }.sortedBy { loc[it] }
                val q = Perm.sparse(w.size, IntArray(sp.size) { loc[sp[it]] }, IntArray(sp.size) { loc[h[sp[it]]] }); q to q.inverse() }
            val wAllR = ArrayList<Pair<Perm, Perm>>(); val rStart = IntArray(wComps.size + 1)
            for ((i, c) in wComps.withIndex()) { rStart[i] = wAllR.size; for ((g, _) in allOf(c)) { val r = rw(g); if (!r.first.isId) wAllR.add(r) } }; rStart[wComps.size] = wAllR.size
            val wAllRG = wAllR.map { it.first }; val wAllRI = wAllR.map { it.second }
            val kwLevels = ArrayList<ChainLevel>()
            for ((i, c) in wComps.withIndex()) for ((pt, own) in wL[c]) { val l = ChainLevel(w.size, loc[pt])
                val o = own.map { rw(it.first) }.filter { !it.first.isId }
                l.gens = GenList(o.map { it.first }, wAllRG, rStart[i + 1], true); l.invGens = GenList(o.map { it.second }, wAllRI, rStart[i + 1], true)
                l.recomputeOrbit(); kwLevels.add(l) }
            val kw = PermGroup(w.size, kwLevels, wAllRG)
            val kernel = suffix(kb, nlW)
            if (kw.order.multiply(kernel.order) != k.order) return null
            if (kernel.perms.any { g -> g.support().any { loc[it] >= 0 } }) return null
            return WindowSplit(kb, nlW, kw, kernel)
        }

        /** (2026-11-24) K^w when [k]'s chain already has the window first: levels 0..t-1 have base points in w and the
         *  stabiliser after them (level t's group) fixes w pointwise. Returns K^w (the prefix levels' generators restricted
         *  to w, local indices; same orbits, same Schreier structure) or null if the condition fails. Then k itself is a
         *  w-first chain with nl = t and kernel = suffix(k, t). Exact. */
        fun windowPrefix(k: PermGroup, w: IntArray): PermGroup? {
            val loc = IntArray(k.n) { -1 }; for (i in w.indices) loc[w[i]] = i
            var t = 0; while (t < k.levels.size && loc[k.levels[t].point] >= 0) t++
            if (t == 0) return null
            if (t < k.levels.size && k.levels[t].gens.any { g -> g.support().any { loc[it] >= 0 } }) return null
            val memo = java.util.IdentityHashMap<Perm, Perm>()
            fun rw(h: Perm) = memo.getOrPut(h) { val sp = h.support().filter { loc[it] >= 0 }.sortedBy { loc[it] }
                Perm.sparse(w.size, IntArray(sp.size) { loc[sp[it]] }, IntArray(sp.size) { loc[h[sp[it]]] }) }
            val cg = java.util.IdentityHashMap<List<Perm>, List<Perm>>(); val ci = java.util.IdentityHashMap<List<Perm>, List<Perm>>()
            val levels = k.levels.take(t).map { l -> ChainLevel(w.size, loc[l.point]).also { c -> val lg = l.gens; val li = l.invGens
                if (lg is GenList && li is GenList) { c.gens = lg.mapShared({ rw(it) }, cg); c.invGens = li.mapShared({ rw(it) }, ci) }
                else for ((j, h) in lg.withIndex()) { c.gens.add(rw(h)); c.invGens.add(rw(li[j])) }
                c.recomputeOrbit() } }
            val kw = PermGroup(w.size, levels, k.perms.map { rw(it) }.filter { !it.isId })
            if (kw.order.multiply(suffix(k, t).order) != k.order) return null
            return kw
        }

        /** Group generated by [gens] on {0..n-1}; the base starts with [initialBase] (prescribed prefix). */
        fun of(n: Int, gens: List<IntArray>, initialBase: IntArray = IntArray(0)): PermGroup = schreierSims(n, gens, initialBase)
        /** Generators only, NO stabiliser chain (order/membership meaningless): for callers that only read .generators
         *  (LuksRoutes.ambientAut with STAR_GENS_ONLY=1, 2026-11-22: Schreier-Sims on a 4k-point star ran out of heap). */
        fun gensOnly(n: Int, gens: List<IntArray>): PermGroup = PermGroup(n, emptyList(), gens.map { Perm.of(it) })

        /** [g] relabelled by [loc] (old point -> new point in {0..m-1}; every moved point must have one). */
        fun relabel(g: Perm, loc: IntArray, m: Int): Perm {
            if (g is SparsePerm) { val ord = g.pts.indices.sortedBy { loc[g.pts[it]] }
                return Perm.sparse(m, IntArray(g.pts.size) { loc[g.pts[ord[it]]] }, IntArray(g.pts.size) { loc[g.img[ord[it]]] }) }
            val q = IntArray(m) { it }; for (x in 0 until g.n) if (loc[x] >= 0) q[loc[x]] = loc[g[x]]; return Perm.of(q)
        }

        /**
         * Deterministic Schreier-Sims. Invariant on exit: for every level i, every Schreier generator of level i sifts
         * to the identity through levels i+1.. -- so the strong generators generate each stabiliser and the order is
         * exact.
         */
        internal fun schreierSims(n: Int, gens0: List<IntArray>, initialBase: IntArray): PermGroup {
            val gens = gens0.filter { !Perms.isId(it) }.map { Perm.of(it.copyOf()) }
            val levels = ArrayList<ChainLevel>()
            val basePts = ArrayList<Int>(); initialBase.forEach { if (it !in basePts) basePts.add(it) }
            // make sure every generator moves some base point
            for (g in gens) if (basePts.all { g[it] == it }) basePts.add(g.support()[0])
            for (p in basePts) levels.add(ChainLevel(n, p))
            // S_i = generators fixing base points 0..i-1
            for ((i, l) in levels.withIndex()) {
                for (g in gens) if ((0 until i).all { g[levels[it].point] == levels[it].point }) { l.gens.add(g); l.invGens.add(g.inverse()) }
                l.recomputeOrbit()
            }
            fun siftFrom(start: Int, g0: IntArray): Pair<IntArray, Int> {
                var g = g0
                for (j in start until levels.size) {
                    val l = levels[j]; val beta = g[l.point]
                    if (!l.inOrbit(beta)) return g to j
                    g = Perms.mul(g, l.invRep(beta))
                }
                return g to levels.size
            }
            // tested[i] = Schreier generators (orbit index of beta, generator index) of level i already shown to lie in the
            // stabiliser chain below; valid forever because orbits only grow and representatives never change
            val tested = ArrayList<HashSet<Long>>(); repeat(levels.size) { tested.add(HashSet()) }
            var i = levels.size - 1
            while (i >= 0) {
                val l = levels[i]
                var restart = false
                loop@ for ((bi, beta) in l.orbit.withIndex()) {
                    var uBeta: IntArray? = null
                    for (si in 0 until l.gens.size) {
                        val key = bi.toLong() * 1_000_003L + si
                        if (key in tested[i]) continue
                        val s = l.gens[si]; val gamma = s[beta]
                        val u = uBeta ?: l.repCached(beta).also { uBeta = it }
                        // Schreier generator u_beta * s * u_gamma^-1 (fixes the base point of level i)
                        val us = IntArray(n) { s[u[it]] }
                        val h = Perms.mul(us, l.invRep(gamma))
                        val (res, j) = siftFrom(i + 1, h)
                        if (j < levels.size || !Perms.isId(res)) {
                            if (j == levels.size) { levels.add(ChainLevel(n, Perms.movedPoint(res))); tested.add(HashSet()) }
                            val rp = Perm.of(res); val ri = rp.inverse(); for (k in i + 1..j) { levels[k].gens.add(rp); levels[k].invGens.add(ri); levels[k].extendOrbit() }
                            i = j; restart = true; break@loop
                        }
                        tested[i].add(key)
                    }
                }
                if (!restart) i--
            }
            // drop trailing levels with trivial orbit (base points fixed by the whole remaining stabiliser)
            val kept = levels.filter { it.orbit.size > 1 || initialBase.contains(it.point) }
            return PermGroup(n, kept, gens)
        }
    }
}
