#!/usr/bin/env python3
"""Attack A4' on Question G2* (2026-11-22; G2STAR_ATTACK.md section 7): a Cameron window with NO aligned class.

Connectors c_ij for the pairs {i, j} of [u], joined as the line graph T(u) (c_ij ~ c_ik): the points of Gamma = [u] are
only the maximal cliques of T(u), not vertices. Pair gadget = CFI over a 4-cycle: 8 vertices (p, x), p in Z4, x in Z2,
(p, x) ~ (p+1, x) for p < 3 and (3, x) ~ (0, x + t_ij): untwisted (t = 0) = two 4-cycles, twisted = one 8-cycle; port =
(0, 0), (0, 1), both joined to c_ij. Same 1-WL colours either way (both 2-regular apart from the ports). Twisted pairs =
the edges of a random graph X on [u] (G(u, 1/2), seed), so Aut(G) induces Aut(X) on Gamma (trivial for random X) while
the star of the connector class sees Sym(u) on 2-sets: a loose Johnson window whose string is X, hidden in parities.
Gadget 'k4' (option, recommended): CFI(K4) copy (gen_parity_hub.cfi, 40 vertices) instead of the 4-cycle CFI, port =
its outer pair; the 4-cycle gadget is seen by Pi (Pi classes 1740 vs ~4 for 1-WL on u = 30), CFI(K4) is not (A5: Pi = 1-WL).
Usage: gen_hidden_johnson.py OUTDIR u[:seed][:k4] ...   Prints: name n connectors-range(0-based) and X's edge count.
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for spec in sys.argv[2:]:
        parts = spec.split(':'); u = int(parts[0]); seed = int(parts[1]) if len(parts) > 1 else 1; k4 = 'k4' in parts
        rnd = random.Random(seed)
        pairs = list(itertools.combinations(range(u), 2)); P = len(pairs); pid = {p: k for k, p in enumerate(pairs)}
        tw = {p: rnd.random() < 0.5 for p in pairs}
        name = f"hj-u{u}-s{seed}" + ("-k4" if k4 else "")
        body = os.path.join(out, name + ".body"); cnt_e = 0
        with open(body, 'w') as fb:   # streamed: T(300) alone has 13M edges
            def emit(a, b):
                nonlocal cnt_e
                cnt_e += 1; fb.write(f"e {a + 1} {b + 1}\n")
            for i in range(u):   # T(u): pairs sharing a point
                inc = [pid[tuple(sorted((i, j)))] for j in range(u) if j != i]
                for a, b in itertools.combinations(inc, 2): emit(a, b)
            nxt = P
            for p in pairs:
                if k4:
                    from gen_parity_hub import base, cfi
                    cnt = [nxt]
                    def vid():
                        cnt[0] += 1; return cnt[0] - 1   # 0-based here
                    ed = []; port, _ = cfi(base('K4'), tw[p], vid, ed)
                    for a, b in ed + [(pid[p], port[0]), (pid[p], port[1])]: emit(a, b)
                    nxt = cnt[0]; continue
                g = {(q, x): nxt + 2 * q + x for q in range(4) for x in range(2)}; nxt += 8
                for x in range(2):
                    for q in range(3): emit(g[(q, x)], g[(q + 1, x)])
                    emit(g[(3, x)], g[(0, (x + tw[p]) % 2)])
                emit(pid[p], g[(0, 0)]); emit(pid[p], g[(0, 1)])
        with open(os.path.join(out, name), 'w') as fh:
            fh.write(f"p edge {nxt} {cnt_e}\n")
            with open(body) as fb:
                for line in fb: fh.write(line)
        os.remove(body)
        with open(os.path.join(out, name + ".X"), 'w') as fx:   # the hidden graph (twisted pairs), for the record
            fx.writelines(f"{a} {b}\n" for (a, b), t in tw.items() if t)
        print(name, nxt, f"connectors 0..{P - 1}", "X edges", sum(tw.values()), flush=True)


if __name__ == '__main__':
    main()
