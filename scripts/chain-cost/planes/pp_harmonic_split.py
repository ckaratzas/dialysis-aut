"""Harmonic ('spit') sets split by hole type (paper 5, App. planes, "Evidence for L1, and its limits").

For X, Y and D3 on XY (D3 != X, Y): every construction O (off XY), I (on OD3, I != O, D3) gives D1 = OX ^ YI, D2 = OY ^ XI,
E = D1D2 ^ XY (harmonic conjugate of D3 w.r.t. X, Y by this quadrangle), and the hole type of <O, X, Y, I>.
Per (X, Y, D3): which hole types occur, whether every construction is a hole construction ('covered'), and the E-sets per
type.  Test for (A) at this level: covered (X, Y, D3) that see two hole types (a Fano spit E = D3 and an odd spit E != D3).
(X, Y) = the first R pair-orbit representatives of tracesFrameOrbits (unweighted: existence, not frequencies).

Usage: python3 -I pp_harmonic_split.py <this folder> <frame_orbits file> <graph file> <R> [out.csv]"""
import sys, os, time, csv
import numpy as np
sys.path.insert(0, sys.argv[1]); from pp_currents_tables import plane_tables
from pp_triangle_mix import classify

def run(path, orbit_file, R):
    N, q, J, M, pid = plane_tables(path)
    reps = [tuple(map(int, l.split())) for l in open(orbit_file).read().split('\n')[1:] if l.strip()][:R]
    st = {'triples': 0, 'covered': 0, 'covered_mixed': 0, 'mixed': 0, 'unique_E': 0, 'fano_only_covered': 0, 'odd_only_covered': 0}
    Hsizes = {}; oddE_eq_D3 = 0
    for (x, _, y, _) in reps:
        X, Y = pid[x], pid[y]; l = J[X, Y]
        on = np.array([p for p in range(N) if p in (X, Y) or J[X, p] == l]); onset = set(on.tolist())
        off = np.array([p for p in range(N) if p not in onset])
        for D3 in on:
            if D3 in (X, Y): continue
            Os, Is = [], []
            for O in off:
                line = J[O, D3]
                I = np.nonzero(J[O] == line)[0]; I = I[(I != O) & (I != D3)]
                Os.append(np.full(len(I), O)); Is.append(I)
            Os = np.concatenate(Os); Is = np.concatenate(Is)
            cls = np.zeros(len(Is), dtype=np.int32)
            for O in np.unique(Os):                                         # classify per O (classify fixes O, X)
                s = Os == O; cls[s] = classify(J, M, int(O), X, np.full(int(s.sum()), Y), Is[s])
            D1 = M[J[Os, X], J[Y, Is]]; D2 = M[J[Os, Y], J[X, Is]]; E = M[J[D1, D2], l]
            types = set(np.unique(cls).tolist()); holes = types - {0}
            st['triples'] += 1
            if len(holes) > 1: st['mixed'] += 1
            if 0 not in types:
                st['covered'] += 1
                if len(holes) > 1: st['covered_mixed'] += 1
                elif holes == {2}: st['fano_only_covered'] += 1
                else: st['odd_only_covered'] += 1
            Es = set(E.tolist()); Hsizes[len(Es)] = Hsizes.get(len(Es), 0) + 1
            if len(Es) == 1: st['unique_E'] += 1
            if PER is not None: PER.write(f"{int(X)} {int(Y)} {int(D3)} {int((cls == 0).sum())} {int((cls == 2).sum())} {int((cls == 3).sum())} {int((cls == 5).sum())} {len(Es)}\n")
            oddE_eq_D3 += int(((cls > 2) & (E == D3)).sum())
    return N, q, st, Hsizes, oddE_eq_D3

PER = open(os.environ['PER_TRIPLE'], 'a') if os.environ.get('PER_TRIPLE') else None   # optional: one line per triple (X Y D3 gen fano pg3 pg5 |H|)

if __name__ == '__main__':
    t0 = time.time()
    N, q, st, H, bad = run(sys.argv[3], sys.argv[2], int(sys.argv[4]))
    name = os.path.basename(sys.argv[3])
    row = [name, q] + [st[k] for k in ('triples', 'mixed', 'covered', 'covered_mixed', 'fano_only_covered', 'odd_only_covered', 'unique_E')] + \
          [' '.join(f'{k}:{v}' for k, v in sorted(H.items())), bad, f'{time.time() - t0:.1f}']
    if len(sys.argv) > 5:
        new = not os.path.exists(sys.argv[5])
        with open(sys.argv[5], 'a', newline='') as f:
            w = csv.writer(f)
            if new: w.writerow(['plane', 'q', 'triples', 'mixed', 'covered', 'covered_mixed', 'fano_only_covered',
                                'odd_only_covered', 'unique_E', 'H_sizes', 'odd_with_E_eq_D3', 'seconds'])
            w.writerow(row)
    print(*row, flush=True)
