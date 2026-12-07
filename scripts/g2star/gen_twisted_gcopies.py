#!/usr/bin/env python3
"""Twisted copies over a group Gamma (G2 attack, 2026-11-13): m copies of the group-CFI graph gcfi(Gamma, BASE), a of
them twisted (t_0 = the chosen element), linked twist-blind by one hub joined to the WHOLE end fibre {(v*, e*, g) : g}
of every copy (v* = last base vertex, e* = its first edge). Non-abelian analogue of gen_twisted_copies.py.

Usage: gen_twisted_gcopies.py OUTDIR SPEC ...   SPEC = GROUP:BASE:m:a:ELT  (ELT = index of the twist element in the
group's element list of gen_group_cfi.py; m=1 a=0/1 gives single copies for the twist-class check)
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'paper4'))
import gen_group_cfi as g


def copy(gname, bname, elt):
    els, mul, e = g.GROUPS[gname]()
    idx = {x: i for i, x in enumerate(els)}; G = len(els)
    inv = [idx[next(h for h in els if mul(x, h) == e)] for x in els]
    M = [[idx[mul(a, b)] for b in els] for a in els]
    E = g.BASES[bname] if bname in g.BASES else g.random_cubic(bname)
    nv = 1 + max(max(u, v) for u, v in E)
    inc = [[] for _ in range(nv)]
    for k, (u, v) in enumerate(E):
        inc[u].append(k); inc[v].append(k)
    t = [idx[e]] * nv; t[0] = elt
    end = {}; n = 0
    for v in range(nv):
        for k in inc[v]:
            for x in range(G):
                end[(v, k, x)] = n; n += 1
    edges = [(end[(v, k, x)], end[(u, k, inv[x])]) for k, (u, v) in enumerate(E) for x in range(G)]
    for v in range(nv):
        e1, e2, e3 = inc[v]
        for g1 in range(G):
            for g2 in range(G):
                g3 = M[inv[M[g1][g2]]][t[v]]; w = n; n += 1
                edges += [(w, end[(v, e1, g1)]), (w, end[(v, e2, g2)]), (w, end[(v, e3, g3)])]
    vs = nv - 1; fibre = [end[(vs, inc[vs][0], x)] for x in range(G)]
    return n, edges, fibre, idx[e]


def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for spec in sys.argv[2:]:
        gname, bname, m, a, elt = spec.split(':'); m, a, elt = int(m), int(a), int(elt)
        N = 0; edges = []; fibres = []
        for i in range(m):
            _, _, _, ide = copy(gname, bname, 0)
            n, ed, fib, ide = copy(gname, bname, elt if i < a else ide)
            edges += [(x + N, y + N) for x, y in ed]; fibres.append([x + N for x in fib]); N += n
        if m > 1:
            hub = N; N += 1
            edges += [(hub, x) for fib in fibres for x in fib]
        name = f"twg-{gname}-{bname}-m{m}-a{a}-e{elt}"
        with open(os.path.join(out, name), 'w') as f:
            f.write(f"p edge {N} {len(edges)}\n"); f.writelines(f"e {x + 1} {y + 1}\n" for x, y in edges)
        print(name, N, len(edges), flush=True)


if __name__ == '__main__':
    main()
