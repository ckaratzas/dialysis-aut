"""Group 2-WL as the node test of the class-2 tuple search (paper 5, Section sec:class2gpi, 2026-11-07).

Same search as extension_depth.py / wl2_node_test.py. Node test on the group instead of the Latin square graph: classical
2-WL on pairs (x,y) of elements, refining (x,y) by the multiset over g of (col(x,g), col(g,y)) (hashed by random bilinear
forms mod P, two hashes, float64 matrix products), from the initial colour (mark x, mark y, marked isomorphism type of <x,y>; see below) where the marks are the positions in the tuple (g_1..g_i) on the root side and (h_1..h_i) on the image side. So isomorphic marked groups get equal
colours: alive nodes are never split. Both sides are refined in lockstep with shared names; "split" = histograms differ.
Tested: the dead nodes whose parent is alive (the tops of the dead subtrees; if 2-WL splits all of them the extension depth
under 2-WL is 0), deepest first, then random alive nodes.
Usage: python3 -I group_wl2_test.py <dir of gen_class2_stress.py> p d e seed [seq_seed] [max_tests]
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

# NONCENTRAL=1: roots only from G \ Z(G) (non-central elements generate G). Non-square central roots are invisible to
# pair types (paper 5, Proposition prop:anon). BASIS=1: every root lies outside <roots so far> Z, so the
# roots map to a basis of G/Z (k = d) and no product of roots is central. ROOTS=i,j,..: explicit root sequence.
import os
central = set(int(x) for x in range(n) if np.array_equal(T[x, :], T[:, x]))
nonc = os.environ.get("NONCENTRAL") == "1"; basis = os.environ.get("BASIS") == "1"
rnd = random.Random(seq_seed); gseq = []; K = [E]
while len(K) < n:
    KZ = set(int(T[a, z]) for a in K for z in central) if basis else set(K)
    out = [x for x in range(n) if x not in KZ and not (nonc and x in central)]
    if not out: out = [x for x in range(n) if x not in set(K)]   # G/Z spanned: finish with central roots (never for class 2 with Z = Phi)
    gseq.append(rnd.choice(out)); K = closure(gseq)[0]
if os.environ.get('ROOTS'): gseq = [int(x) for x in os.environ['ROOTS'].split(',')]   # explicit root sequence
print(f"roots {gseq} central {[g in central for g in gseq]}", flush=True)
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
nodes = []   # (level, hs tuple, alive, height, parent alive)
def dfs(i, hs):
    if i == k: return True, k, []
    alive = False; deepest = i; kids = []
    for h in cands[i]:
        hs.append(int(h))
        if survives(i + 1, hs):
            a, dl, _ = dfs(i + 1, hs); kids.append([i + 1, tuple(hs), a, dl - (i + 1)])
            alive |= a; deepest = max(deepest, dl)
        hs.pop()
    for kd in kids: nodes.append(tuple(kd) + (alive,))
    return alive, deepest, kids
dfs(0, [])

inv = np.array([int(np.nonzero(T[x] == E)[0][0]) for x in range(n)])
X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
XY = T[X, Y]; XiY = T[inv[X], Y]; COMM = T[T[inv[X], inv[Y]], XY]
# initial colour = marked isomorphism type of (x,y) (Brachter-Schweitzer Version II). In class 2 every element of <x,y> is
# x^a y^b c^k with c = [x,y] central, and the multiplication of such words is the same in every class-2 group, so the
# marked type is fixed by o(x), o(y), o(c) and the relations {(a,b,k) : x^a y^b c^k = e, a < o(x), b < o(y), k < o(c)}.
ex = int(order.max())
POW = np.zeros((n, ex + 1), dtype=np.int64); POW[:, 0] = E
for a in range(1, ex + 1): POW[:, a] = T[POW[:, a - 1], np.arange(n)]
OX, OY, OC = order[X], order[Y], order[COMM]
feats = [X == Y, OX, OY, OC]
for a in range(ex):
    for b in range(ex):
        XaYb = T[POW[X, a], POW[Y, b]]
        for kk in range(ex):
            W = T[XaYb, POW[COMM, kk]]
            feats.append((W == E) & (a < OX) & (b < OY) & (kk < OC))
base = np.stack(feats, axis=-1).reshape(n * n, -1)
_, base = np.unique(base, axis=0, return_inverse=True); base = base.reshape(n, n).astype(np.int64)
print(f"marked pair types: {base.max() + 1}", flush=True)

def marks(seq):
    m = np.zeros(n, dtype=np.int64)
    for j, g in enumerate(seq): m[g] = j + 1
    return m

def wl2_split(m1, m2, rs):
    c = [base * 10007 * 10007 + m[:, None] * 10007 + m[None, :] for m in (m1, m2)]
    allv, invv = np.unique(np.concatenate([c[0].reshape(-1), c[1].reshape(-1)]), return_inverse=True)
    c = [invv[:n * n].reshape(n, n), invv[n * n:].reshape(n, n)]; nc = len(allv)
    if not np.array_equal(np.bincount(c[0].reshape(-1), minlength=nc), np.bincount(c[1].reshape(-1), minlength=nc)): return True, 0
    rounds = 0
    while True:
        rounds += 1
        r = [rs.integers(1, P, size=nc).astype(np.float64) for _ in range(4)]
        hs = []
        for x in c:
            h1 = np.mod((r[0][x] @ r[1][x]).astype(np.int64), P); h2 = np.mod((r[2][x] @ r[3][x]).astype(np.int64), P)
            hs.append(x.astype(np.int64) * P * P + h1 * P + h2)
        allv, invv = np.unique(np.concatenate([hs[0].reshape(-1), hs[1].reshape(-1)]), return_inverse=True)
        new = [invv[:n * n].reshape(n, n), invv[n * n:].reshape(n, n)]
        if not np.array_equal(np.bincount(new[0].reshape(-1), minlength=len(allv)), np.bincount(new[1].reshape(-1), minlength=len(allv))):
            return True, rounds
        if len(allv) == nc: return False, rounds
        c, nc = new, len(allv)

rs = np.random.default_rng(5)
dead = [x for x in nodes if not x[2]]; alive = [x for x in nodes if x[2]]
tops = sorted([x for x in dead if x[4]], key=lambda x: -x[3])
hmax = max((x[3] for x in dead), default=0)
tests = tops[:max_tests] + rnd.sample(alive, min(len(alive), max(10, max_tests // 10)))
res = collections.Counter(); rmax = 0; t0 = time.time()
for lev, hs, a, h, _ in tests:
    s, rr = wl2_split(marks(gseq[:lev]), marks(list(hs)), rs); rmax = max(rmax, rr)
    res[("alive" if a else f"dead top h={h}", "group-wl2 " + ("split" if s else "same"))] += 1
print(f"class2 p={p} d={d} e={e} seed={seed} n={n} seq_seed={seq_seed} k={k} nodes={len(nodes)} dead={len(dead)} "
      f"deadTops={len(tops)} maxDeadHeight={hmax} tested={len(tests)} maxRounds={rmax} {time.time() - t0:.0f}s", flush=True)
for key in sorted(res): print("   ", key, res[key], flush=True)
