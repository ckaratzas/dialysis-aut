"""Does 2-WL kill the dead nodes of the class-2 tuple search? (graph 2-WL on the Latin square graph; laptop notes 2026-11-07)

Same search as extension_depth.py (root element sequence g_1..g_k, survival = g_j -> h_j extends to an injective
homomorphism of <g_1..g_i>). Each node is turned into a node test on the Latin square graph: root side marks the cells
(e,e), (e,g_1), ..., (e,g_i) (mark = position), image side (e,e), (e,h_1), ..., (e,h_i). 1-WL and 2-WL refine both
marked graphs in lockstep with shared colour names; the node is "split" if the colour histograms differ.
Expected: alive nodes never split (soundness), 1-WL splits no node (Lemma 5). Question: which dead nodes does 2-WL split?

2-WL: colour of (u,v) starts from (mark u, mark v, u==v / edge / non-edge); a round maps (u,v) to (col(u,v), multiset over
w of (col(u,w), col(w,v))). The multiset is hashed by sum_w r1[col(u,w)] * r2[col(w,v)] mod P for random r1, r2 (two
independent hashes; a bilinear polynomial in the r, Schwartz-Zippel), computed as one float64 matrix product (exact: values
< 2^21, sums < 2^52). Usage: python3 -I wl2_node_test.py <dir of gen_class2_stress.py> p d e seed [seq_seed] [max_tests]
"""
import sys, random, itertools, collections, time
import numpy as np
sys.path.insert(0, sys.argv[1])
import gen_class2_stress as gc

p, d, e, seed = (int(x) for x in sys.argv[2:6])
seq_seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
max_tests = int(sys.argv[7]) if len(sys.argv) > 7 else 400
P = 2097143

beta = gc.random_beta(p, d, e, seed)
T = np.array(gc.table(p, d, e, beta), dtype=np.int64); n = len(T); E = 0   # gc.table: element 0 is the identity
order = np.zeros(n, dtype=np.int64)
for i in range(n):
    x, k = i, 1
    while x != E: x = T[x, i]; k += 1
    order[i] = k

def closure(gens):
    K = [E]; seen = {E}; tree = {E: None}; q = collections.deque([E])
    while q:
        x = q.popleft()
        for s, g in enumerate(gens):
            y = int(T[x, g])
            if y not in seen: seen.add(y); tree[y] = (x, s); K.append(y); q.append(y)
    return K, tree

rnd = random.Random(seq_seed); gseq = []; K = [E]
while len(K) < n:
    out = [x for x in range(n) if x not in set(K)]; gseq.append(rnd.choice(out)); K = closure(gseq)[0]
k = len(gseq)
levels = []
for i in range(1, k + 1):
    Kl, tree = closure(gseq[:i]); pos = -np.ones(n, dtype=np.int64); pos[Kl] = np.arange(len(Kl))
    par = [pos[tree[x][0]] if tree[x] else -1 for x in Kl]; gen = [tree[x][1] if tree[x] else -1 for x in Kl]
    levels.append((np.array(Kl), par, gen, [(np.arange(len(Kl)), pos[T[np.array(Kl), gseq[s]]]) for s in range(i)]))

def survives(i, hs):
    Kl, par, gen, edges = levels[i - 1]; psi = np.empty(len(Kl), dtype=np.int64); psi[0] = E
    for t in range(1, len(Kl)): psi[t] = T[psi[par[t]], hs[gen[t]]]
    for s in range(i):
        src, dst = edges[s]
        if not np.array_equal(psi[dst], T[psi[src], hs[s]]): return False
    return np.unique(psi).size == len(Kl)

cands = [np.nonzero(order == order[g])[0] for g in gseq]
nodes = []   # (level, hs tuple, alive, height)
def dfs(i, hs):
    if i == k: return True, k
    alive = False; deepest = i
    for h in cands[i]:
        hs.append(int(h))
        if survives(i + 1, hs):
            a, dl = dfs(i + 1, hs); nodes.append((i + 1, tuple(hs), a, dl - (i + 1)))
            alive |= a; deepest = max(deepest, dl)
        hs.pop()
    return alive, deepest
dfs(0, [])

# Latin square graph: cell (a,b) = a*n + b, adjacent iff same row, same column or same symbol
N = n * n
row = np.repeat(np.arange(n), n); col = np.tile(np.arange(n), n); sym = T.reshape(-1)
A = ((row[:, None] == row[None, :]) | (col[:, None] == col[None, :]) | (sym[:, None] == sym[None, :])).astype(np.int64)
np.fill_diagonal(A, 0)

def marks(seq):
    m = np.zeros(N, dtype=np.int64); m[E * n + E] = 1
    for j, g in enumerate(seq): m[E * n + g] = j + 2
    return m

def wl1_split(m1, m2):
    c = [m1.copy(), m2.copy()]; nc = len(set(m1) | set(m2))
    while True:
        names = {}; new = []
        for x in c:
            sig = [(x[u], tuple(sorted(collections.Counter(x[A[u] == 1]).items()))) for u in range(N)]
            new.append(np.array([names.setdefault(s, len(names)) for s in sig]))
        if collections.Counter(new[0]) != collections.Counter(new[1]): return True
        if len(names) == nc: return False
        c, nc = new, len(names)

def wl2_split(m1, m2, rs):
    eye = np.eye(N, dtype=np.int64)
    c = []
    for m in (m1, m2):
        c.append(m[:, None] * 1000003 + m[None, :] * 1009 + A * 2 + eye * 3)   # atomic type of (u,v)
    names = {}; c = [np.vectorize(lambda z: names.setdefault(z, len(names)))(x) for x in c]; nc = len(names)
    while True:
        r = [rs.integers(1, P, size=nc).astype(np.float64) for _ in range(4)]
        hs = []
        for x in c:
            h1 = np.mod((r[0][x] @ r[1][x]).astype(np.int64), P); h2 = np.mod((r[2][x] @ r[3][x]).astype(np.int64), P)
            hs.append(x.astype(np.int64) * P * P + h1 * P + h2)
        allv, inv = np.unique(np.concatenate([hs[0].reshape(-1), hs[1].reshape(-1)]), return_inverse=True)
        new = [inv[:N * N].reshape(N, N), inv[N * N:].reshape(N, N)]
        if not np.array_equal(np.bincount(new[0].reshape(-1), minlength=len(allv)), np.bincount(new[1].reshape(-1), minlength=len(allv))):
            return True
        if len(allv) == nc: return False
        c, nc = new, len(allv)

rs = np.random.default_rng(5)
dead = [x for x in nodes if not x[2]]; alive = [x for x in nodes if x[2]]
hmax = max((x[3] for x in dead), default=0)
pick = rnd.sample
tests = sorted(dead, key=lambda x: -x[3])[:max_tests // 2]                  # the deepest dead nodes first
tests += pick(dead, min(len(dead), max_tests // 4)) + pick(alive, min(len(alive), max_tests // 4))
seen = set(); res = collections.Counter(); t0 = time.time()
for lev, hs, a, h in tests:
    if (lev, hs) in seen: continue
    seen.add((lev, hs))
    m1, m2 = marks(gseq[:lev]), marks(list(hs))
    s1 = wl1_split(m1, m2) if len(seen) <= 20 else None    # Lemma 5 check on the first 20 only (slow, pure Python)
    s2 = wl2_split(m1, m2, rs)
    res[("alive" if a else f"dead h={h}", "wl1 " + ("-" if s1 is None else ("split" if s1 else "same")), "wl2 " + ("split" if s2 else "same"))] += 1
print(f"class2 p={p} d={d} e={e} seed={seed} n={n} N={N} seq_seed={seq_seed} k={k} nodes={len(nodes)} dead={len(dead)} "
      f"maxDeadHeight={hmax} tested={len(seen)} {time.time() - t0:.0f}s")
for key in sorted(res): print("   ", key, res[key])
