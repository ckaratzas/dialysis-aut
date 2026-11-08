"""Tuple-search survival on group tables (paper 5, Lemma lem:survival, the checked converse).

Root side tuple (c0, c1, ..., cm), image side (c0, s1, ..., sm), c0 = (e,e). Claim (=>): if x_i -> x'_i, y_i -> y'_i
extends to an isomorphism K = <root coords> -> K' = <image coords>, then 1-WL gives both sides the same colour multiset
(the node passes the refinement filters). Tested, with the converse, by 1-WL on the disjoint union of two copies of the
Latin square graph, one marked with each tuple. Usage: python3 -I survival_check.py <dir of gen_class2_stress.py> [pairs]
"""
import sys, random, itertools, collections
sys.path.insert(0, sys.argv[1])
import gen_class2_stress as gc

def class2(p, d, e, seed):
    beta = gc.random_beta(p, d, e, seed)
    els = [(v, w) for v in itertools.product(range(p), repeat=d) for w in itertools.product(range(p), repeat=e)]
    idx = {x: i for i, x in enumerate(els)}
    def mul(a, b):
        v = tuple((x + y) % p for x, y in zip(a[0], b[0]))
        bb = [sum(beta[k][i][j] * a[0][i] * b[0][j] for i in range(d) for j in range(d)) % p for k in range(e)]
        return (v, tuple((x + y + z) % p for x, y, z in zip(a[1], b[1], bb)))
    n = len(els)
    return n, [[idx[mul(els[i], els[j])] for j in range(n)] for i in range(n)]

def marked_iso(n, T, e, gens, imgs):
    """Does gens[i] -> imgs[i] extend to an isomorphism <gens> -> <imgs>? Returns (ok, |K|)."""
    psi = {e: e}
    for g, h in zip(gens, imgs):
        if psi.get(g, h) != h: return False, 0
        psi[g] = h
    ch = True
    while ch:
        ch = False
        for a, fa in list(psi.items()):
            for b, fb in list(psi.items()):
                c, fc = T[a][b], T[fa][fb]
                if c in psi:
                    if psi[c] != fc: return False, 0
                else: psi[c] = fc; ch = True
    return len(set(psi.values())) == len(psi), len(psi)

def lsg_adj(n, T):
    N = n * n; adj = [[] for _ in range(N)]
    for a in range(n):
        for b in range(n):
            i = a * n + b
            for x in range(n):
                if x != b: adj[i].append(a * n + x)
                if x != a: adj[i].append(x * n + b)
            s = T[a][b]
            for x in range(n):
                if x != a:
                    y = next(y for y in range(n) if T[x][y] == s)
                    adj[i].append(x * n + y)
    return adj

def refine_union(adj, N, marks1, marks2):
    col = [0] * (2 * N)
    for i, c in enumerate(marks1): col[c] = i + 1
    for i, c in enumerate(marks2): col[N + c] = i + 1
    k = len(set(col))
    while True:
        sig = [(col[v], tuple(sorted(col[w] for w in adj[v % N]))) if v < N else
               (col[v], tuple(sorted(col[N + w] for w in adj[v - N]))) for v in range(2 * N)]
        names = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [names[s] for s in sig]
        if len(set(new)) == k: break
        col, k = new, len(set(new))
    return collections.Counter(col[:N]) == collections.Counter(col[N:])

rnd = random.Random(11)
pairs = int(sys.argv[2]) if len(sys.argv) > 2 else 60
for (p, d, e_, s) in [(2, 3, 2, 1), (2, 3, 2, 2), (3, 2, 1, 1)]:
    n, T = class2(p, d, e_, s); N = n * n
    e = next(i for i in range(n) if all(T[i][j] == j for j in range(n)))
    adj = lsg_adj(n, T)
    stat = collections.Counter()
    for _ in range(pairs):
        m = rnd.choice([1, 1, 2])
        # distinct cells, none equal to c_0 = (e,e): a vertex carries one mark, so repeats would overwrite marks
        cells = [(a, b) for a in range(n) for b in range(n) if (a, b) != (e, e)]
        roots = rnd.sample(cells, m)
        imgs = rnd.sample(cells, m)
        gens = [c for r in roots for c in r]; ims = [c for r in imgs for c in r]
        iso, k = marked_iso(n, T, e, gens, ims)
        # the 6 paratopisms fixing (e,e): (x,y,z=xy) -> permuted/inverted triples; image cell (a,b) -> first two coords
        inv = [next(j for j in range(n) if T[i][j] == e) for i in range(n)]
        sig6 = [lambda a, b: (a, b), lambda a, b: (inv[b], inv[a]), lambda a, b: (T[a][b], inv[b]),
                lambda a, b: (inv[a], T[a][b]), lambda a, b: (b, inv[T[a][b]]), lambda a, b: (inv[T[a][b]], a)]
        iso6 = any(marked_iso(n, T, e, gens, [c for (a2, b2) in imgs for c in f(a2, b2)])[0] for f in sig6)
        same = refine_union(adj, N, [e * n + e] + [a * n + b for a, b in roots], [e * n + e] + [a * n + b for a, b in imgs])
        stat[(iso6, same)] += 1
    print(f"class2-p{p}-d{d}-e{e_}-s{s} n={n}: (marked iso up to the 6 paratopisms, same colours) -> counts {dict(stat)}")
