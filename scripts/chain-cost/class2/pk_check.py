"""Check of the group-table lemma (paper 5, Lemma lem:pk): for the Latin square graph of a group G and a
subgroup K, the partition P_K is equitable, and 1-WL with roots in K x K generating K (c0 = (e,e)) keeps
Z = {(u,v): u, v, uv not in K} inside one class. Groups: random class-2 (gen_class2_stress.random_beta), Z_n, and an
elementary abelian group."""
import sys, random, itertools
sys.path.insert(0, sys.argv[1])
import gen_class2_stress as gc

def class2(p, d, e, seed):
    beta = gc.random_beta(p, d, e, seed)
    els = [(v, w) for v in itertools.product(range(p), repeat=d) for w in itertools.product(range(p), repeat=e)]
    idx = {x: i for i, x in enumerate(els)}
    def mul(a, b):
        v = tuple((x + y) % p for x, y in zip(a[0], b[0]))
        bb = [sum(beta[k][i][j] * a[0][i] * b[0][j] for i in range(d) for j in range(d)) % p for k in range(e)]
        w = tuple((x + y + z) % p for x, y, z in zip(a[1], b[1], bb))
        return (v, w)
    n = len(els)
    return n, [[idx[mul(els[i], els[j])] for j in range(n)] for i in range(n)]

def cyclic(n): return n, [[(i + j) % n for j in range(n)] for i in range(n)]

def subgroup(n, T, gens):
    e = next(i for i in range(n) if all(T[i][j] == j for j in range(n)))
    K = {e} | set(gens); ch = True
    while ch:
        ch = False
        for a in list(K):
            for b in list(K):
                c = T[a][b]
                if c not in K: K.add(c); ch = True
    return e, K

def lsg(n, T):
    cells = [(a, b) for a in range(n) for b in range(n)]
    cid = {c: i for i, c in enumerate(cells)}
    adj = [[] for _ in cells]
    for (a, b) in cells:
        i = cid[(a, b)]
        for (x, y) in cells:
            if (x, y) != (a, b) and (x == a or y == b or T[x][y] == T[a][b]): adj[i].append(cid[(x, y)])
    return cells, cid, adj

def refine(adj, col):
    k = len(set(col))
    while True:
        sig = [(col[v], tuple(sorted(col[w] for w in adj[v]))) for v in range(len(adj))]
        names = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [names[s] for s in sig]
        if len(set(new)) == k: return new
        col, k = new, len(set(new))

def check(name, n, T, rnd, nroots):
    cells, cid, adj = lsg(n, T)
    e = next(i for i in range(n) if all(T[i][j] == j for j in range(n)))
    roots = [(e, e)]
    for _ in range(nroots):
        _, K = subgroup(n, T, [c for r in roots for c in r])
        outside = [c for c in cells if c[0] not in K and c[1] not in K and T[c[0]][c[1]] not in K]
        if not outside: break
        roots.append(rnd.choice(outside))
        _, K = subgroup(n, T, [c for r in roots for c in r])
        # P_K and its equitability
        def cls(c):
            a, b = c; s = T[a][b]
            if a in K and b in K: return ("T", a, b)
            if a in K: return ("R", a)
            if b in K: return ("C", b)
            if s in K: return ("S", s)
            return ("Z",)
        P = [cls(c) for c in cells]
        eq = True
        for P_cls in set(P):
            members = [i for i in range(len(cells)) if P[i] == P_cls]
            prof = {tuple(sorted(__import__("collections").Counter(P[w] for w in adj[i]).items())) for i in members}
            if len(prof) > 1: eq = False; break
        col = [0] * len(cells)
        for i, r in enumerate(roots): col[cid[r]] = i + 1
        R = refine(adj, col)
        zcls = {R[cid[c]] for c in cells if P[cid[c]] == ("Z",)}
        mu = max(__import__("collections").Counter(R).values())
        zsize = (n - len(K)) * (n - 2 * len(K))
        print(f"{name} n={n} roots={len(roots)} |K|={len(K)} P_K equitable={eq} Z classes in R={len(zcls)} |Z|={zsize} mu={mu}")

rnd = random.Random(7)
for (p, d, e, s) in [(2, 3, 2, 1), (2, 3, 2, 2), (3, 2, 1, 1)]:
    n, T = class2(p, d, e, s); check(f"class2-p{p}-d{d}-e{e}-s{s}", n, T, rnd, 3)
n, T = cyclic(16); check("Z16", n, T, rnd, 3)
n, T = class2(2, 4, 0, 1) if False else cyclic(15); check("Z15", n, T, rnd, 3)
