"""Converse of Lemma lem:survival, exhaustive on small groups (paper 5, Section sec:class2gpi).

For every ordered pair of root cells (c_1, c_2), distinct and different from c_0 = (e,e), refine the Latin square graph
of P with c_0, c_1, c_2 marked (1-WL, canonical colour names shared by all tuples). Within each resulting colour class,
check that every tuple is marked-isomorphic to the first one, up to the 6 paratopisms fixing (e,e). The other
direction (marked-isomorphic => same colours) is proved in the paper.
Usage: python3 -I converse_small_groups.py D4 C2xC4 D5
"""
import itertools, collections, sys

GROUPS = {'D4': [(1, 2, 3, 0), (0, 3, 2, 1)], 'C2xC4': [(1, 0, 2, 3, 4, 5), (0, 1, 3, 4, 5, 2)],
          'D5': [(1, 2, 3, 4, 0), (0, 4, 3, 2, 1)], 'Q8': [(1, 3, 5, 6, 2, 7, 0, 4), (2, 4, 6, 1, 0, 3, 5, 7)]}

def permgroup(gens):
    n = len(gens[0]); e = tuple(range(n)); els = [e]; seen = {e}; i = 0
    while i < len(els):
        for g in gens:
            h = tuple(g[x] for x in els[i])
            if h not in seen: seen.add(h); els.append(h)
        i += 1
    idx = {x: i for i, x in enumerate(els)}
    return len(els), [[idx[tuple(b[a[x]] for x in range(n))] for b in els] for a in els]   # element 0 = identity

def lsg_adj(q, T):
    return [[c * q + d for c in range(q) for d in range(q)
             if (a, b) != (c, d) and (a == c or b == d or T[a][b] == T[c][d])] for a in range(q) for b in range(q)]

def marked_iso(T, gens, imgs):
    psi = {0: 0}
    for g, h in zip(gens, imgs):
        if psi.get(g, h) != h: return False
        psi[g] = h
    ch = True
    while ch:
        ch = False
        for a, fa in list(psi.items()):
            for b, fb in list(psi.items()):
                c, fc = T[a][b], T[fa][fb]
                if c in psi:
                    if psi[c] != fc: return False
                else: psi[c] = fc; ch = True
    return len(set(psi.values())) == len(psi)

NAMES = {}
def signature(A, N, marks):
    col = [0] * N
    for i, c in enumerate(marks): col[c] = i + 1           # marks are distinct cells, so no mark is overwritten
    hist = []; k = len(set(col))
    while True:
        new = [NAMES.setdefault((col[v], tuple(sorted(col[w] for w in A[v]))), len(NAMES)) for v in range(N)]
        hist.append(tuple(sorted(collections.Counter(new).items())))
        kk = len(set(new)); col = new
        if kk == k: break
        k = kk
    return tuple(hist)

for name in sys.argv[1:]:
    q, T = permgroup(GROUPS[name]); A = lsg_adj(q, T); N = q * q
    inv = [next(j for j in range(q) if T[i][j] == 0) for i in range(q)]
    par = [lambda a, b: (a, b), lambda a, b: (inv[b], inv[a]), lambda a, b: (T[a][b], inv[b]),
           lambda a, b: (inv[a], T[a][b]), lambda a, b: (b, inv[T[a][b]]), lambda a, b: (inv[T[a][b]], a)]
    tuples = [t for t in itertools.product(range(1, N), repeat=2) if t[0] != t[1]]
    by = collections.defaultdict(list)
    for t in tuples: by[signature(A, N, [0] + list(t))].append(t)
    bad = 0
    for ts in by.values():
        g1 = [x for c in ts[0] for x in divmod(c, q)]
        for t2 in ts[1:]:
            if not any(marked_iso(T, g1, [x for c in t2 for x in f(*divmod(c, q))]) for f in par): bad += 1
    print(f"{name} q={q}: {len(tuples)} tuples, {len(by)} 1-WL classes, {bad} tuples not marked-isomorphic "
          f"to their class representative", flush=True)
