#!/usr/bin/env python3
"""Loop family (2026-11-08): Latin square graphs of centrally nilpotent class-2 LOOPS, the non-associative analogue of
gen_class2_stress.py. Question: does the tuple-search cost tau grow on loops as on class-2 groups (obstruction = tensor
structure read through a Latin square), or does it stay flat (obstruction = groups)?

Elements (v, w) in F_p^d x F_p^e, product (v, w)(v', w') = (v + v', w + w' + f(v, v')) with f(0, .) = f(., 0) = 0.
Any such f gives a loop with identity (0, 0) (translations are w-shifts, so rows and columns are permutations);
Z = {(0, w)} is central and nuclear and Q/Z = F_p^d, so Q is centrally nilpotent of class <= 2. Kinds:
  grp  f = beta (random bilinear, as gen_class2_stress.random_beta)        -> the class-2 group (control)
  cub  f = beta + sum_k C_k(u, u, v) e_k, C_k random trilinear              -> non-associative, associator cubic
  cml  p = 3, f = sum_k t_k(u, v, u - v) e_k, t_k random alternating trilinear (Bruck) -> commutative Moufang loop of
       exponent 3 (Hall triple system); checked below
  rnd  f random on all pairs with u, v != 0                                 -> generic loop (rigid control)
Self-checks: Latin square, identity, non-associativity rate, commutativity / Moufang (sampled) where claimed.

Usage: python3 -I gen_loop_stress.py [--net] OUTDIR KIND:p,d,e,seed ...      (graph formats as gen_class2_stress.py)
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_class2_stress import random_beta, write_latin_graph, write_net_graph   # noqa: E402


def alt_trilinear(p, d, rng):
    T = [[[0] * d for _ in range(d)] for _ in range(d)]
    for i, j, k in itertools.combinations(range(d), 3):
        c = rng.randrange(p)
        for (a, b, cc), s in zip(itertools.permutations((i, j, k)), (1, -1, -1, 1, 1, -1)):
            # sign of the permutation (lexicographic order of permutations of 3 elements)
            T[a][b][cc] = (s * c) % p
    return T


def make_f(kind, p, d, e, seed):
    rng = random.Random(seed * 7_000_003 + 131 * p + 17 * d + e + sum(map(ord, kind)))
    if kind in ('grp', 'cub'):
        B = random_beta(p, d, e, seed)
    if kind == 'grp':
        return lambda u, v: [sum(u[i] * B[k][i][j] * v[j] for i in range(d) for j in range(d)) % p for k in range(e)]
    if kind == 'cub':
        C = [[[[rng.randrange(p) for _ in range(d)] for _ in range(d)] for _ in range(d)] for _ in range(e)]
        return lambda u, v: [(sum(u[i] * B[k][i][j] * v[j] for i in range(d) for j in range(d))
                              + sum(u[i] * u[j] * C[k][i][j][l] * v[l] for i in range(d) for j in range(d) for l in range(d)))
                             % p for k in range(e)]
    if kind == 'cml':
        assert p == 3
        # generalises the order-81 example (u3 - v3)(u1 v2 - u2 v1): per centre coordinate k, terms
        # (l_m(u) - l_m(v)) * a_m(u, v) with a linear form l_m and an alternating bilinear form a_m (Moufang checked)
        terms = []
        for _ in range(e):
            tk = []
            for _ in range(d):
                l = [rng.randrange(p) for _ in range(d)]
                a = [[0] * d for _ in range(d)]
                for i, j in itertools.combinations(range(d), 2):
                    c = rng.randrange(p); a[i][j] = c; a[j][i] = (-c) % p
                tk.append((l, a))
            terms.append(tk)
        return lambda u, v: [sum((sum(l[i] * (u[i] - v[i]) for i in range(d)))
                                 * sum(u[i] * a[i][j] * v[j] for i in range(d) for j in range(d)) for l, a in tk) % p
                             for tk in terms]
    if kind == 'rnd':
        tab = {}
        def f(u, v):
            if not any(u) or not any(v):
                return [0] * e
            key = (tuple(u), tuple(v))
            if key not in tab:
                tab[key] = [rng.randrange(p) for _ in range(e)]
            return tab[key]
        return f
    raise SystemExit(f"unknown kind {kind}")


def table(p, d, e, f):
    n = p ** (d + e); pw = [p ** i for i in range(d + e)]
    dig = [[(x // pw[i]) % p for i in range(d + e)] for x in range(n)]
    vs = sorted({tuple(dg[:d]) for dg in dig})
    F = {(a, b): f(list(a), list(b)) for a in vs for b in vs}
    L = []
    for a in range(n):
        va, wa = dig[a][:d], dig[a][d:]; row = [0] * n
        for b in range(n):
            vb, wb = dig[b][:d], dig[b][d:]; fv = F[tuple(va), tuple(vb)]
            row[b] = sum(((va[i] + vb[i]) % p) * pw[i] for i in range(d)) + \
                sum(((wa[k] + wb[k] + fv[k]) % p) * pw[d + k] for k in range(e))
        L.append(row)
    return L


def check(L, kind):
    n = len(L); rng = random.Random(1)
    assert L[0] == list(range(n)) and [r[0] for r in L] == list(range(n)), "0 is not the identity"
    assert all(len(set(r)) == n for r in L) and all(len({L[r][c] for r in range(n)}) == n for c in range(n)), "not Latin"
    S = 20000; nonassoc = 0; noncomm = 0; nonmouf = 0
    for _ in range(S):
        x, y, z = rng.randrange(n), rng.randrange(n), rng.randrange(n)
        nonassoc += L[L[x][y]][z] != L[x][L[y][z]]
        noncomm += L[x][y] != L[y][x]
        nonmouf += L[L[x][y]][L[z][x]] != L[L[x][L[y][z]]][x]          # Moufang: (xy)(zx) = (x(yz))x
    return nonassoc / S, noncomm / S, nonmouf / S


def main():
    args = sys.argv[1:]; net = '--net' in args; args = [a for a in args if a != '--net']
    out = args[0]; os.makedirs(out, exist_ok=True)
    for sp in args[1:]:
        kind, rest = sp.split(':'); p, d, e, seed = map(int, rest.split(','))
        name = f"{'lpnet' if net else 'lpstress'}-{kind}-p{p}-d{d}-e{e}-s{seed}"
        path = os.path.join(out, name)
        if os.path.exists(path):
            print(f"{name}: exists, skipped", flush=True); continue
        for attempt in range(20):   # a random cml form can be associative (alternating part 0): redraw
            L = table(p, d, e, make_f(kind, p, d, e, seed + 1000 * attempt))
            na, nc, nm = check(L, kind)
            if na or kind == 'grp':
                break
        print(f"{name}: order {len(L)}, non-assoc {na:.3f}, non-comm {nc:.3f}, non-Moufang {nm:.3f}", flush=True)
        if kind == 'grp' and na:
            raise SystemExit("grp is not associative")
        if kind in ('cub', 'cml', 'rnd') and not na:
            raise SystemExit(f"{name}: associative (no loop)")
        if kind == 'cml' and (nc or nm):
            raise SystemExit(f"{name}: not a commutative Moufang loop")
        N, m = (write_net_graph if net else write_latin_graph)(L, path)
        print(f"   wrote {name}: N = {N}, m = {m}", flush=True)


if __name__ == '__main__':
    main()
