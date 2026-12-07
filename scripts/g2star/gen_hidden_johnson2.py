#!/usr/bin/env python3
"""Attack on Question G2† (2026-11-23; notes/johnson_gadgets/G2_REVISED.md section 7): hidden Johnson with gadgets that
no single invariant edge class separates, so piece typing (P) only sees gadget fragments.

Points z_i (i < u); connectors c_ij for pairs, joined as T(u) (c_ij ~ c_ik) AND to z_i, z_j (two link classes between the
per-pair units). Per pair a CFI(K4) gadget (gen_parity_hub.cfi), twisted iff {i,j} in X (random G(u,1/2), seed); c_ij is
joined to the gadget's port pair AND to the 4 inner vertices of a far base vertex (two attachment classes). Both
attachments are invariant under the gadget's flips, so the twist stays hidden from 1-WL.
Option 'two' (hj3, against vertex-class cuts (P')): two connectors per pair, c_ij (T(u), z_i, z_j, port pair) and d_ij
(z_i, z_j, far inner vertices); no single vertex class or edge class then separates a gadget. d_ij ids follow the points.
Usage: gen_hidden_johnson2.py OUTDIR u[:seed][:two] ...   Prints: name n connectors 0..P-1, points P..P+u-1.
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_parity_hub import base, cfi


def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for spec in sys.argv[2:]:
        parts = spec.split(':'); u = int(parts[0]); seed = int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else 1; two = 'two' in parts
        rnd = random.Random(seed)
        pairs = list(itertools.combinations(range(u), 2)); P = len(pairs); pid = {p: k for k, p in enumerate(pairs)}
        tw = {p: rnd.random() < 0.5 for p in pairs}
        name = f"hj{3 if two else 2}-u{u}-s{seed}"
        body = os.path.join(out, name + ".body"); cnt = [0]
        with open(body, 'w') as fb:
            def emit(a, b):
                cnt[0] += 1; fb.write(f"e {a + 1} {b + 1}\n")
            for i in range(u):
                inc = [pid[tuple(sorted((i, j)))] for j in range(u) if j != i]
                for a, b in itertools.combinations(inc, 2): emit(a, b)      # T(u)
                for c in inc: emit(P + i, c)                                  # z_i ~ c_ij
            D0 = P + u
            if two:
                for p in pairs:
                    for i in p: emit(P + i, D0 + pid[p])                      # z_i ~ d_ij
            nxt = [P + u + (P if two else 0)]
            def vid():
                nxt[0] += 1; return nxt[0] - 1
            Y = base('K4')
            for p in pairs:
                ed = []; port, far = cfi(Y, tw[p], vid, ed)
                for a, b in ed: emit(a, b)
                if two:
                    for x in port: emit(pid[p], x)
                    for x in far: emit(D0 + pid[p], x)
                else:
                    for x in list(port) + list(far): emit(pid[p], x)
        n = nxt[0]
        with open(os.path.join(out, name), 'w') as fh:
            fh.write(f"p edge {n} {cnt[0]}\n")
            with open(body) as fb:
                for line in fb: fh.write(line)
        os.remove(body)
        with open(os.path.join(out, name + ".X"), 'w') as fx:
            fx.writelines(f"{a} {b}\n" for (a, b), t in tw.items() if t)
        print(name, n, f"connectors 0..{P - 1} points {P}..{P + u - 1}", "X edges", sum(tw.values()), flush=True)


if __name__ == '__main__':
    main()
