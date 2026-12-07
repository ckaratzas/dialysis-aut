#!/usr/bin/env python3
"""t* for Johnson (Cameron) windows (2026-11-23; notes/johnson_gadgets/G2_REVISED.md section 6b, candidate G2‡).

Babai's local certificate, measured on the graph: for a test set T of k untouched Johnson points, G_T = the subgraph
induced by the points of T (z_i, or the copies), the connectors of the pairs inside T and their gadgets. T is FULL if
every 3-cycle sigma = (t0 t1 ti) on T extends to an automorphism of G_T that maps the label of every point / connector
accordingly (VF2 with node labels: G_T vs G_T relabelled by sigma). t* = smallest k with a sampled non-full T.
Control: T chosen so that the hidden data on T is symmetric (an independent set of X, or only untwisted copies) must
be full.
Usage: tstar_johnson.py FAMILY INSTANCE UNTOUCHED_LO UNTOUCHED_HI [kmax] [samples]
FAMILY: pcon (copies of 40, connectors after m*40), hj (hj-k4: connectors, then gadgets of 40),
        hj2 (connectors, points, gadgets), hj3 (connectors, points, d-connectors, gadgets).
"""
import itertools, random, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher


def load(path):
    G = nx.Graph()
    with open(path) as f:
        for line in f:
            if line.startswith('e'):
                _, a, b = line.split(); G.add_edge(int(a) - 1, int(b) - 1)
    return G


def main():
    fam, inst, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    kmax = int(sys.argv[5]) if len(sys.argv) > 5 else 8; samples = int(sys.argv[6]) if len(sys.argv) > 6 else 20
    if fam == 'pcon':
        m = 200 if 'm200' in inst else int(inst.split('-m')[1].split('-')[0])
        pairs = list(itertools.combinations(range(m), 2)); pid = {p: k for k, p in enumerate(pairs)}
        def members(T):   # (vertex, label)
            out = []
            for i in T: out += [(v, None) for v in range(40 * i, 40 * i + 40)]
            for p in itertools.combinations(sorted(T), 2): out.append((m * 40 + pid[p], ('pair', frozenset(p))))
            return out
        copy_label = lambda T: {}
        tw = lambda i: i % 2 == 1
        X = None
    else:
        u = int(inst.split('-u')[1].split('-')[0]); pairs = list(itertools.combinations(range(u), 2))
        P = len(pairs); pid = {p: k for k, p in enumerate(pairs)}
        Xe = set(tuple(map(int, l.split())) for l in open(inst + '.X'))
        X = lambda a, b: (min(a, b), max(a, b)) in Xe
        g0 = {'hj': P, 'hj2': P + u, 'hj3': P + u + P}[fam]
        def members(T):
            out = []
            for p in itertools.combinations(sorted(T), 2):
                k = pid[p]; out.append((k, ('pair', frozenset(p))))
                if fam == 'hj3': out.append((P + u + k, ('dpair', frozenset(p))))
                out += [(v, None) for v in range(g0 + 40 * k, g0 + 40 * k + 40)]
            if fam in ('hj2', 'hj3'):
                out += [(P + i, ('pt', i)) for i in T]
            return out
        copy_label = lambda T: {}
    rnd = random.Random(7)
    U = list(range(lo, hi + 1))
    # all test sets first, then one streaming pass that keeps only edges among their vertices (instances up to 16M edges)
    plan = [(k, rnd.sample(U, k)) for k in range(3, kmax + 1) for _ in range(samples)]
    if fam == 'pcon': Tc = [i for i in U if not (i % 2)][:6]
    else:
        Tc = []
        for i in U:
            if all(not X(i, j) for j in Tc): Tc.append(i)
            if len(Tc) == 6: break
    keep = set()
    for _, T in plan + [(0, Tc)]:
        keep.update(v for v, _ in members(T)); keep.update(copy_label(T).keys())
    G = nx.Graph(); G.add_nodes_from(keep)
    with open(inst) as f:
        for line in f:
            if line[0] == 'e':
                _, a, b = line.split(); a = int(a) - 1; b = int(b) - 1
                if a in keep and b in keep: G.add_edge(a, b)
    print(f"{inst}: kept {G.number_of_nodes()} vertices, {G.number_of_edges()} edges", flush=True)

    def full(T):
        # anchors = labelled vertices (connectors, points); components of G_T minus anchors = gadgets / copies, each hanging
        # off a set of anchors. sigma extends iff every component is isomorphic (anchor labels mapped by sigma) to the
        # component hanging off the sigma-image of its anchors: one small VF2 test per component.
        mem = members(T); lab = dict(mem)
        H = G.subgraph(lab.keys())
        anchors = {v for v in H if lab[v] is not None}
        R = H.subgraph([v for v in H if v not in anchors])
        comps = [set(c) for c in nx.connected_components(R)]
        def att(c): return frozenset(lab[a] for v in c for a in H[v] if a in anchors)
        byAtt = {}
        for c in comps: byAtt.setdefault(att(c), []).append(c)
        for i in range(2, len(T)):
            sig = {T[0]: T[1], T[1]: T[i], T[i]: T[0]}
            s_ = lambda x: sig.get(x, x)
            def mapl(l):
                if l is None: return None
                if l[0] in ('pair', 'dpair'): return (l[0], frozenset(s_(x) for x in l[1]))
                return (l[0], s_(l[1]))
            for A, cs in byAtt.items():
                B = frozenset(mapl(l) for l in A); ds = byAtt.get(B, [])
                if len(ds) != len(cs): return False
                for c in cs:   # c + its anchors vs some d + its anchors, labels mapped by sigma
                    ca = c | {a for v in c for a in H[v] if a in anchors}
                    H1 = nx.Graph(H.subgraph(ca)); nx.set_node_attributes(H1, {v: mapl(lab[v]) for v in H1}, 'l')
                    ok = False
                    for d in ds:
                        da = d | {a for v in d for a in H[v] if a in anchors}
                        H2 = nx.Graph(H.subgraph(da)); nx.set_node_attributes(H2, {v: lab[v] for v in H2}, 'l')
                        if GraphMatcher(H1, H2, node_match=lambda a, b: a['l'] == b['l']).is_isomorphic(): ok = True; break
                    if not ok: return False
        return True

    tstar = None
    for k in range(3, kmax + 1):
        sets = [T for kk, T in plan if kk == k]
        nonfull = sum(1 for T in sets if not full(T))
        print(f"k={k}: {nonfull}/{len(sets)} test sets non-full", flush=True)
        if nonfull and tstar is None: tstar = k
        if tstar is not None and k >= tstar + 1: break
    print(f"t* = {tstar}; control (symmetric data, k={len(Tc)}): full = {full(Tc)}")


if __name__ == '__main__':
    main()
