#!/usr/bin/env python3
"""Attack A4 on Question G2* (2026-11-22; G2STAR_ATTACK.md section 7): a loose Johnson (Cameron) window.

m copies of CFI(Y) (gen_parity_hub.cfi; port pair P_i = {p_i^0, p_i^1}), twisted copies = the odd ones. For every
unordered pair {i, j} a connector c_ij joined to the 4 port vertices of copies i and j (flip-invariant, so the twist
stays hidden). Optional hub h ~ all ports (hub), decoy pair cc ~ h.
Expected at A*'s node: the connectors among the u untouched copies form one class whose star is the subdivided K_u, so
its ambient group is Sym(u) on 2-sets (a Cameron group; (A) fails), while Aut realises only Sym(tw) x Sym(untw) on the
copies (loose, by the twist mix). Babai's Reduce-to-Johnson turns it into a giant of degree u, which (D_G) counts.
Usage: gen_pair_connectors.py OUTDIR BASE:m[:hub][:cc] ...   Prints: name n |copy| connector-of-last-pair(0-based).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_parity_hub import base, cfi


def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for spec in sys.argv[2:]:
        parts = spec.split(':'); b, m = parts[0], int(parts[1]); opts = parts[2:]
        n = [0]
        def vid():
            n[0] += 1; return n[0]
        edges, pairs = [], []
        for i in range(m):
            p, _ = cfi(base(b), i % 2 == 1, vid, edges); pairs.append(p)
        copy = n[0] // m
        if 'hub' in opts:
            h = vid(); edges += [(h, x) for pr in pairs for x in pr]
            if 'cc' in opts:
                c1, c2 = vid(), vid(); edges += [(c1, c2), (h, c1), (h, c2)]
        last = None
        for i in range(m):
            for j in range(i + 1, m):
                c = vid(); last = c - 1
                edges += [(c, x) for x in pairs[i] + pairs[j]]
        name = f"pcon-{b}-m{m}" + ("-hub" if 'hub' in opts else "") + ("-cc" if 'cc' in opts else "")
        with open(os.path.join(out, name), 'w') as fh:
            fh.write(f"p edge {n[0]} {len(edges)}\n"); fh.writelines(f"e {u} {v}\n" for u, v in edges)
        print(name, n[0], copy, last, flush=True)


if __name__ == '__main__':
    main()
