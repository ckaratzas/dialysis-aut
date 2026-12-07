#!/usr/bin/env python3
"""Twisted copies Tw(Y, m, a): G2 Phase B model case (notes/g2_proof/B0_loose_giant_model.md).

m copies of the classical (Z2) CFI graph over a base Y, a of them twisted. For every pair i<j of copies a link vertex
h_ij is joined to BOTH vertices of the designated outer pair (v*, e*, 0/1) of copy i and of copy j (twist-blind links).
Aut acts on the copies as Sym(m-a) x Sym(a); refinement blind to the twists sees Sym(m): a loose giant of degree m.
The copies are separable (removing the link edges disconnects them), so the recursion inside pieces should type them.

Gadget of v (degree d): inner (v, x), x in F2^d of even weight; outer (v, e, i). inner ~ outer iff x_e = i.
Wire e = uv: (u, e, i) ~ (v, e, j) iff i + j = f(e). Twist of a copy: f = 1 on one edge other than e*.
Output: DIMACS 'p edge n m' / 'e u v' (1-based), uncoloured.

Usage: gen_twisted_copies.py OUTDIR SPEC ...   SPEC = BASE:m:a[:hub] (hub = one hub vertex instead of pairwise links), BASE in K4, petersen, rcS-seed (random cubic, S vertices)
Prints one line per instance: name n tw_upper |copy|.
"""
import itertools, os, sys
import networkx as nx
from networkx.algorithms.approximation import treewidth_min_fill_in


def base(name):
    if name == "K4": return nx.complete_graph(4)
    if name == "petersen": return nx.petersen_graph()
    if name.startswith("rc"):
        s, seed = name[2:].split("-")
        g = nx.random_regular_graph(3, int(s), seed=int(seed))
        k = int(seed)
        while not nx.is_connected(g):
            k += 1000; g = nx.random_regular_graph(3, int(s), seed=k)
        return g
    raise SystemExit("unknown base " + name)


def cfi(Y, twist, vid, edges_out):
    """Adds one CFI copy; returns the ids of the designated outer pair (v*, e*, 0/1)."""
    E = [tuple(sorted(e)) for e in Y.edges()]
    estar = E[0]; vstar = estar[0]
    f = {e: 0 for e in E}
    if twist: f[E[-1]] = 1
    outer = {}
    for v in Y.nodes():
        inc = [tuple(sorted((v, u))) for u in sorted(Y.neighbors(v))]
        for e in inc:
            for i in (0, 1): outer[(v, e, i)] = vid(); 
        for x in itertools.product((0, 1), repeat=len(inc)):
            if sum(x) % 2: continue
            w = vid()
            for e, xi in zip(inc, x): edges_out.append((w, outer[(v, e, xi)]))
    for (u, v) in E:
        e = (u, v)
        for i in (0, 1):
            for j in (0, 1):
                if (i + j) % 2 == f[e]: edges_out.append((outer[(u, e, i)], outer[(v, e, j)]))
    return outer[(vstar, estar, 0)], outer[(vstar, estar, 1)]


def build(Y, m, a, hub=False):
    n = [0]
    def vid():
        n[0] += 1; return n[0]
    edges = []
    pairs = [cfi(Y, i < a, vid, edges) for i in range(m)]
    copy = n[0] // m
    if hub:   # one hub vertex joined to both vertices of every designated pair: n = m s + 1 (needed for m > m0 ~ 300)
        h = vid()
        for pr in pairs:
            for p in pr: edges.append((h, p))
    else:
        for i, j in itertools.combinations(range(m), 2):
            h = vid()
            for p in pairs[i] + pairs[j]: edges.append((h, p))
    return n[0], edges, copy


def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for spec in sys.argv[2:]:
        parts = spec.split(":"); b, m, a = parts[0], int(parts[1]), int(parts[2]); hub = "hub" in parts[3:]
        Y = base(b)
        n, edges, copy = build(Y, m, a, hub)
        name = f"tw-{b}-{'hub-' if hub else ''}m{m}-a{a}"
        with open(os.path.join(out, name), "w") as fh:
            fh.write(f"p edge {n} {len(edges)}\n")
            for u, v in edges: fh.write(f"e {u} {v}\n")
        print(name, n, treewidth_min_fill_in(Y)[0], copy)


if __name__ == "__main__":
    main()
