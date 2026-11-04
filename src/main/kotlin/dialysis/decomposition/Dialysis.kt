package dialysis.decomposition

import dialysis.graph.Graph

/**
 * Dialysis decomposition D(G, r).
 * Vertex partition: V = V(T) + Orphans + V(R).
 */
class Decomposition(
    val root: Int,
    val treeVerts: IntArray,            // V(T)
    val parent: IntArray,               // parent[v] in T, -1 for root / non-tree
    val depth: IntArray,                // BFS depth for ALL vertices (slices are per-level!)
    val orphans: IntArray,              // isolated vertices of G - V(T)
    val slices: List<Slice>,            // see [Slice] below
    val remainderComps: List<IntArray>, // connected components of R(r)
    val connectorEdges: List<Pair<Int, Int>> // (tree, remainder) — used ONLY for interface colorings
)

/**
 * Slice: at each BFS level, form the bipartite graph between the orphans of that level and
 * the tree vertices they attach to; a slice is each CONNECTED COMPONENT of it.
 * Private attachments give disconnected stars; shared attachments give composite slices of
 * arbitrary bipartite structure. Orphans of different levels never share a slice (attachments
 * are level-adjacent).
 */
class Slice(
    val level: Int,
    val orphans: IntArray,
    val attachments: IntArray           // tree-side vertices of this component
) {
    val isStar: Boolean get() = orphans.size == 1
}

/**
 * O(n+m), deterministic, isomorphism-equivariant.
 * Tree rule (layer rule): v in L_{i+1} joins T iff it has exactly one neighbour in L_i and that neighbour is in T;
 * edges inside a layer are ignored. Orphans = vertices outside T all of whose neighbours (in G) are in T.
 */
fun dialysis(g: Graph, root: Int): Decomposition {
    val n = g.n
    val lt = layerTree(g, root)
    val depth = lt.depth; val parent = lt.parent; val inTree = lt.inTree
    val treeVerts = (0 until n).filter { inTree[it] }.toIntArray()
    val orphans = lt.orphans

    // ---- Connector edges: tree -> remainder ----
    val connectorEdges = mutableListOf<Pair<Int, Int>>()
    for (v in treeVerts) for (w in g.adj[v]) if (lt.inRemainder[w]) connectorEdges.add(v to w)

    val remainderComps = componentsOfRemainder(g, lt)

    // ---- Slices: per level, connected components of the bipartite
    // orphan<->attachment graph. Orphans have no orphan-orphan edges (they are
    // isolated in G - V(T)), so components are found by alternating BFS through
    // shared tree attachments. ----
    val orphansByLevel = orphans.groupBy { depth[it] }
    val slices = mutableListOf<Slice>()
    for (level in orphansByLevel.keys.sorted()) {
        val levelOrphans = orphansByLevel.getValue(level)
        val attachmentToOrphans = HashMap<Int, MutableList<Int>>()
        for (o in levelOrphans) for (att in g.adj[o]) attachmentToOrphans.getOrPut(att) { mutableListOf() }.add(o)

        val visited = HashSet<Int>()
        for (o in levelOrphans) {
            if (o in visited) continue
            val compOrphans = mutableListOf<Int>()
            val compAttachments = HashSet<Int>()
            val queue = ArrayDeque<Int>()
            queue.add(o); visited.add(o)
            while (queue.isNotEmpty()) {
                val cur = queue.removeFirst()
                compOrphans.add(cur)
                for (att in g.adj[cur]) {
                    if (compAttachments.add(att)) {
                        for (sibling in attachmentToOrphans[att].orEmpty()) {
                            if (visited.add(sibling)) queue.add(sibling)
                        }
                    }
                }
            }
            slices.add(Slice(level, compOrphans.sorted().toIntArray(), compAttachments.sorted().toIntArray()))
        }
    }

    return Decomposition(
        root = root,
        treeVerts = treeVerts,
        parent = parent,
        depth = depth,
        orphans = orphans.toIntArray(),
        slices = slices,
        remainderComps = remainderComps,
        connectorEdges = connectorEdges,
    )
}

/** BFS depths, the layer tree T (inTree, parent), the orphans and the remainder of D(G, r); shared by [dialysis] and
 *  [remainderComponents]. */
private class LayerTree(val depth: IntArray, val parent: IntArray, val inTree: BooleanArray, val orphans: List<Int>,
                        val remainder: List<Int>, val inRemainder: BooleanArray)

private fun layerTree(g: Graph, root: Int): LayerTree {
    val n = g.n
    // ---- BFS levels + depth for ALL reachable vertices ----
    // BFS order in a primitive array; level i is bfs[levelStart[i] until levelStart[i + 1]] (same vertices, same order
    // as the former boxed List<List<Int>>).
    val depth = IntArray(n) { -1 }
    val bfs = IntArray(n)
    var reached = 0
    bfs[reached++] = root
    depth[root] = 0
    run {
        var head = 0
        while (head < reached) {
            val v = bfs[head++]
            for (w in g.adj[v]) {
                if (depth[w] == -1) {
                    depth[w] = depth[v] + 1
                    bfs[reached++] = w
                }
            }
        }
    }
    val levelCount = depth[bfs[reached - 1]] + 1
    val levelStart = IntArray(levelCount + 1)
    for (i in 0 until reached) levelStart[depth[bfs[i]] + 1]++
    for (i in 0 until levelCount) levelStart[i + 1] += levelStart[i]

    // ---- Tree rule ----
    val inTree = BooleanArray(n)
    val parent = IntArray(n) { -1 }
    inTree[root] = true
    // One reused primitive membership buffer for "is v in this level's band" across all levels,
    // instead of a fresh boxed HashSet<Int> (plus a boxed filtered List<Int>) per level per root
    // -- this loop runs once per vertex needing work (DecompositionStore.build's own measured
    // dominant cost), so the boxing/hashing there was real, not incidental.
    val inBand = BooleanArray(n)
    // 2026-10-04: layer rule. v in L_{i+1} is admitted iff it has exactly one neighbour in L_i and that neighbour is in T;
    // edges inside L_{i+1} are not counted (the tree of the layer graph G_r, paper Definition dialysis). On a bipartite
    // graph this equals the old band rule (no edges inside a layer), so bipartite results are unchanged; on a
    // non-bipartite graph Pi_D is now computed on G itself instead of on its subdivision.
    for (i in 0 until levelCount - 1) {
        for (j in levelStart[i] until levelStart[i + 1]) inBand[bfs[j]] = true
        for (j in levelStart[i + 1] until levelStart[i + 2]) {
            val v = bfs[j]
            var count = 0
            var candidate = -1
            for (w in g.adj[v]) if (inBand[w]) { count++; candidate = w }
            if (count != 1) continue
            if (inTree[candidate]) {
                inTree[v] = true
                parent[v] = candidate
            }
        }
        for (j in levelStart[i] until levelStart[i + 1]) inBand[bfs[j]] = false
    }
    // ---- Orphans / remainder classification of V \ T ----
    val orphans = mutableListOf<Int>()
    val remainder = mutableListOf<Int>()
    for (v in 0 until n) {
        if (inTree[v]) continue
        val hasNonTreeNeighbor = g.adj[v].any { !inTree[it] }
        if (hasNonTreeNeighbor) remainder.add(v) else orphans.add(v)
    }
    val inRemainder = BooleanArray(n)
    for (element in remainder) {
        inRemainder[element] = true
    }

    return LayerTree(depth, parent, inTree, orphans, remainder, inRemainder)
}

/** The remainder components of D(G, [root]), as in [dialysis] (same components, same order), without the slices and
 *  connector edges: what Phase 2 of the initial phase reads when there is no DecompositionStore. */
fun remainderComponents(g: Graph, root: Int): List<IntArray> = componentsOfRemainder(g, layerTree(g, root))

/** Connected components of G[remainder], ordered by least vertex, each in ascending order. Components are labelled
 *  by BFS and then filled by one ascending scan (2026-11-03; the boxed sort per component was the largest Phase 1
 *  cost in the m19 hidden-STS profile). A component's least vertex is the first remainder vertex that reaches it, so
 *  the order is the one of the former start-by-start BFS. */
private fun componentsOfRemainder(g: Graph, lt: LayerTree): List<IntArray> {
    val n = g.n; val inRemainder = lt.inRemainder
    val compOf = IntArray(n) { -1 }
    val sizes = ArrayList<Int>()
    val queue = IntArray(lt.remainder.size)
    for (start in lt.remainder) {
        if (compOf[start] >= 0) continue
        val id = sizes.size
        var head = 0; var tail = 0
        queue[tail++] = start; compOf[start] = id
        while (head < tail) {
            val v = queue[head++]
            for (w in g.adj[v]) if (inRemainder[w] && compOf[w] < 0) { compOf[w] = id; queue[tail++] = w }
        }
        sizes.add(tail)
    }
    val comps = List(sizes.size) { IntArray(sizes[it]) }
    val fill = IntArray(sizes.size)
    for (v in 0 until n) { val c = compOf[v]; if (c >= 0) comps[c][fill[c]++] = v }
    return comps
}
