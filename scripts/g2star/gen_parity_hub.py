#!/usr/bin/env python3
"""Parity-coupled hub copies (G2* attack, 2026-11-22; notes/johnson_gadgets/G2STAR_ATTACK.md section 7).

Starts from Tw_hub(Y, m, a) (gen_twisted_copies.py: m CFI(Y) copies, a twisted, hub h joined to the designated outer
pair P_i = {p_i^0, p_i^1} of every copy). Adds a parity carrier: k pairs (a_j, b_j), a_j joined to every p_i^0 and b_j
to every p_i^1. Flipping P_i inside one copy then forces a_j <-> b_j for all j, hence a flip of every other copy:
the ambient kernel on the untouched pairs becomes one diagonal Z2 instead of the full product (split).

Options (colon-separated after BASE:m:a):
  k<K>     carrier pairs (default 1; k=0 = plain hub family)
  dc       decoy: per copy a vertex c_i joined to the inner vertices of one gadget off the port edge (flip-invariant,
           class of size m, so that the smallest-class rule has a harmless first target)
  pe<E>    index of the port edge in sorted(Y.edges()) (default 0; -1 = last); the port is at its larger endpoint if 'hi' is set
  hi       port at the larger endpoint of the port edge
  s<S>     couple only the last S copies (default: all m)
  first    couple the FIRST S copies instead of the last (order test)
  q        per copy a vertex q_i joined to both p_i^0, p_i^1 (makes the pairs visible in the star of the port class)
  alt      twisted copies = the odd-numbered ones (a ignored), so untouched copies mix twists (loose, not genuine)
  cc       two adjacent vertices c, c' both joined to the hub (a harmless size-2 class for the first root)
  nohub    no hub vertex (the carrier alone connects the copies)
Output: DIMACS (1-based), uncoloured. Prints: name n |copy| port carrier-ids(0-based).
"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from gen_twisted_copies import base as _base


def base(name):
    if name[0] == 'K' and name[1:].isdigit(): return nx.complete_graph(int(name[1:]))
    return _base(name)


def cfi(Y, twist, vid, edges_out, pe=0, hi=False):
    E = sorted(tuple(sorted(e)) for e in Y.edges())
    estar = E[pe]; vstar = estar[1] if hi else estar[0]
    f = {e: 0 for e in E}
    if twist: f[E[-1] if E[-1] != estar else E[0]] = 1
    outer, inner = {}, {v: [] for v in Y.nodes()}
    for v in sorted(Y.nodes()):
        inc = [tuple(sorted((v, u))) for u in sorted(Y.neighbors(v))]
        for e in inc:
            for i in (0, 1): outer[(v, e, i)] = vid()
        for x in itertools.product((0, 1), repeat=len(inc)):
            if sum(x) % 2: continue
            w = vid(); inner[v].append(w)
            for e, xi in zip(inc, x): edges_out.append((w, outer[(v, e, xi)]))
    for (u, v) in E:
        for i in (0, 1):
            for j in (0, 1):
                if (i + j) % 2 == f[(u, v)]: edges_out.append((outer[(u, (u, v), i)], outer[(v, (u, v), j)]))
    far = next(v for v in sorted(Y.nodes()) if v not in estar)
    return (outer[(vstar, estar, 0)], outer[(vstar, estar, 1)]), inner[far]


def build(Y, m, a, k=1, decoy=False, pe=0, hi=False, hub=True, s=None, cc=False, first=False, q=False, alt=False):
    n = [0]
    def vid():
        n[0] += 1; return n[0]
    edges, pairs, fars = [], [], []
    for i in range(m):
        p, far = cfi(Y, (i % 2 == 1) if alt else i < a, vid, edges, pe, hi); pairs.append(p); fars.append(far)
    copy = n[0] // m
    if hub:
        h = vid()
        for pr in pairs:
            for p in pr: edges.append((h, p))
    if q:
        for p0, p1 in pairs:
            qi = vid(); edges += [(qi, p0), (qi, p1)]
    if cc:
        c1, c2 = vid(), vid(); edges += [(c1, c2), (h, c1), (h, c2)]
    carrier = []
    for _ in range(k):
        aj, bj = vid(), vid(); carrier += [aj - 1, bj - 1]
        for p0, p1 in (pairs[:s or m] if first else pairs[m - (s or m):]): edges += [(aj, p0), (bj, p1)]
    if decoy:
        for far in fars:
            c = vid()
            for w in far: edges.append((c, w))
    return n[0], edges, copy, carrier


def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for spec in sys.argv[2:]:
        parts = spec.split(":"); b, m, a = parts[0], int(parts[1]), int(parts[2]); opts = parts[3:]
        k = next((int(o[1:]) for o in opts if o.startswith("k")), 1)
        pe = next((int(o[2:]) for o in opts if o.startswith("pe")), 0)
        dc, hi, hub, cc = "dc" in opts, "hi" in opts, "nohub" not in opts, "cc" in opts
        sc = next((int(o[1:]) for o in opts if o.startswith("s") and o[1:].isdigit()), None)
        fs, qq, alt = "first" in opts, "q" in opts, "alt" in opts
        n, edges, copy, carrier = build(base(b), m, a, k, dc, pe, hi, hub, sc, cc, fs, qq, alt)
        name = f"par-{b}-m{m}-a{a}-k{k}" + ("-dc" if dc else "") + (f"-pe{pe}" if pe else "") + ("-hi" if hi else "") \
            + ("" if hub else "-nohub") + (f"-s{sc}" if sc else "") + ("-cc" if cc else "") + ("-first" if fs else "") + ("-q" if qq else "") + ("-alt" if alt else "")
        with open(os.path.join(out, name), "w") as fh:
            fh.write(f"p edge {n} {len(edges)}\n")
            for u, v in edges: fh.write(f"e {u} {v}\n")
        print(name, n, copy, "carrier", ",".join(map(str, carrier)))


if __name__ == "__main__":
    main()
