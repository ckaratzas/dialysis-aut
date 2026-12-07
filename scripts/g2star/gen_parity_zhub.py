#!/usr/bin/env python3
"""Parity-coupled hub copies over Z4 (G2** attack, 2026-11-22; G2STAR_ATTACK.md section 7, A5 Z4 version).

m copies of gcfi(Z4, BASE) (gen_twisted_gcopies.copy; port = the end fibre F_i = {(v*, e*, x) : x in Z4}, a Z4-torsor),
twisted copies = the odd ones (twist element ELT). Added:
  hub h ~ every port vertex;
  carrier pairs (a_j, b_j), j < k:  a_j ~ (v*, e*, 0), (v*, e*, 2) and b_j ~ (v*, e*, 1), (v*, e*, 3) of every copy;
  pair witness q_i ~ the 4 port vertices of copy i (the fibre is visible as a block in the star of the port class);
  decoy c ~ c', both ~ h (harmless first root).
A rotation x -> x + 1 of F_i (an automorphism of the copy, along a cycle through e*) swaps {0,2} and {1,3}, hence
a_j <-> b_j, hence an odd rotation of every coupled copy. Even rotations are free per copy. Kernel on the untouched
ports (Aut level): {x in Z4^u : x mod 2 constant}; at star level the block group is D4 (the star sees only the
partition {0,2}|{1,3}), kernel {x in D4^u : phi(x_i) constant}, phi: D4 -> Z2 the swap of the two pairs.
Neither split, nor diagonal, nor near-split (N = 2^(u-1)).

Usage: gen_parity_zhub.py OUTDIR SPEC ...   SPEC = BASE:m:k:ELT   (BASE from gen_group_cfi.BASES, e.g. K4)
Prints: name n |copy| port-of-last-copy(0-based) carrier(0-based).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_twisted_gcopies import copy


def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for spec in sys.argv[2:]:
        bname, m, k, elt = spec.split(':'); m, k, elt = int(m), int(k), int(elt)
        N = 0; edges = []; fibres = []; size = None
        for i in range(m):
            _, _, _, ide = copy('Z4', bname, 0)
            n, ed, fib, _ = copy('Z4', bname, elt if i % 2 == 1 else ide)
            size = n; edges += [(x + N, y + N) for x, y in ed]; fibres.append([x + N for x in fib]); N += n
        def vid():
            nonlocal N
            N += 1; return N - 1
        h = vid(); edges += [(h, x) for f in fibres for x in f]
        for f in fibres:
            q = vid(); edges += [(q, x) for x in f]
        c1, c2 = vid(), vid(); edges += [(c1, c2), (h, c1), (h, c2)]
        carrier = []
        for _ in range(k):
            a, b = vid(), vid(); carrier += [a, b]
            for f in fibres: edges += [(a, f[0]), (a, f[2]), (b, f[1]), (b, f[3])]
        name = f"parz-Z4-{bname}-m{m}-k{k}-e{elt}"
        with open(os.path.join(out, name), 'w') as fh:
            fh.write(f"p edge {N} {len(edges)}\n"); fh.writelines(f"e {x + 1} {y + 1}\n" for x, y in edges)
        print(name, N, size, fibres[-1][0], ",".join(map(str, carrier)), flush=True)


if __name__ == '__main__':
    main()
