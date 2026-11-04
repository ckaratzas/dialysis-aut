#!/usr/bin/env python3
"""Hypercube graphs Q_d for the benchmark (graphs/hypercube/hypercube-d, DIMACS, 1-based).

Vertices are the bit strings of length d, adjacent iff they differ in one bit. Vertex ids are a seeded random
permutation of the binary order, so the numbering does not hand the structure to the solver (as for johnson).
|Aut(Q_d)| = 2^d * d! (the hyperoctahedral group); the chain checks it against this closed form.
usage: gen_hypercube.py [dmin] [dmax] [outdir]      (defaults 3 13 graphs/hypercube)
"""
import os, random, sys
dmin = int(sys.argv[1]) if len(sys.argv) > 1 else 3
dmax = int(sys.argv[2]) if len(sys.argv) > 2 else 13
out = sys.argv[3] if len(sys.argv) > 3 else 'graphs/hypercube'
os.makedirs(out, exist_ok=True)
for d in range(dmin, dmax + 1):
    n = 1 << d
    perm = list(range(n)); random.Random(1000 * d + 7).shuffle(perm)
    edges = [(perm[v] + 1, perm[v ^ (1 << b)] + 1) for v in range(n) for b in range(d) if v < v ^ (1 << b)]
    with open(os.path.join(out, f'hypercube-{d}'), 'w') as f:
        # no comment line: the series campaign reads the 'p edge' header from the FIRST line
        f.write(f'p edge {n} {len(edges)}\n')
        for u, w in edges: f.write(f'e {u} {w}\n')
    print(f'hypercube-{d} n={n} m={len(edges)}')
