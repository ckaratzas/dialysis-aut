"""Hole orders per triangle (notes/frame_wl/currents.md, 'Attack routes', test for (A) characteristic constancy).

For every ordered triangle (O, X, Y) (O, X up to Aut via tracesFrameOrbits weights, Y all) the (q-1)^2 points I off its sides
are classified as in pp_exact_holes.py: <O,X,Y,I> = Fano, PG(2,3), PG(2,5) or the whole plane.  A hole of order m through
the triangle contains exactly (m-1)^2 such I, all generating it, so the counts per triangle are divisible by 1, 4, 16
(checked).  Reported: weighted numbers of triangles by the set of hole orders they carry ('mixed' = two different orders).

Usage: python3 -I pp_triangle_mix.py <this folder> <frame_orbits file> <graph file> [out.csv]"""
import sys, os, time, csv
import numpy as np
sys.path.insert(0, sys.argv[1]); from pp_currents_tables import plane_tables

def classify(J, M, O, X, Y, I):
    """Hole order of <O,X,Y,I> per frame (0 = generates the plane); Y, I arrays of quadrangle completions."""
    K = len(Y); Ov = np.full(K, O, dtype=np.int32); Xv = np.full(K, X, dtype=np.int32)
    d = J[Ov, I]; linf = J[Xv, Y]
    def T(xp, mp, bp, Y, I, Ov, Xv, d, linf):
        out = bp.copy(); g = (xp != Ov) & (mp != Ov)
        if g.any():
            s = lambda a: a[g]
            one_m = M[J[s(I), s(Y)], J[s(mp), s(Xv)]]
            slope = M[J[s(Ov), one_m], s(linf)]
            zb = M[J[s(Ov), s(Y)], J[s(bp), s(Xv)]]
            P = M[J[zb, slope], J[s(xp), s(Y)]]
            out[g] = M[J[P, s(Xv)], s(d)]
        return out
    ctx = (Y, I, Ov, Xv, d, linf)
    zero = Ov.copy(); one = I.copy(); a = [zero, one]; cur = one; plen = np.zeros(K, dtype=np.int32)
    for k in range(2, 7):
        cur = T(cur, one, one, *ctx); a.append(cur)
        hit = (cur == zero) & (plen == 0); plen[hit] = k
    cls = np.zeros(K, dtype=np.int32); cls[plen == 2] = 2
    for p in (3, 5):
        idx = np.nonzero(plen == p)[0]
        if len(idx) == 0: continue
        sub = tuple(c[idx] for c in ctx); el = [e[idx] for e in a[:p]]; S = np.stack(el); ok = np.ones(len(idx), dtype=bool)
        for xi in range(1, p):
            for mi in range(1, p):
                for bi in range(p):
                    ok &= (S == T(el[xi], el[mi], el[bi], *sub)[None, :]).any(axis=0)
        cls[idx[ok]] = p
    return cls

def run(path, orbit_file):
    N, q, J, M, pid = plane_tables(path)
    lines = open(orbit_file).read().split('\n'); reps = [tuple(map(int, l.split())) for l in lines[1:] if l.strip()]
    kinds = {}; bad = 0; maxholes = {2: 0, 3: 0, 5: 0}
    Yall, Iall = np.meshgrid(np.arange(N), np.arange(N), indexing='ij'); Yall = Yall.ravel(); Iall = Iall.ravel()
    for (o, w0, x, wx) in reps:
        O = pid[o]; X = pid[x]; lOX = J[O, X]; w = w0 * wx
        keep = (Yall != O) & (Yall != X) & (J[O, Yall] != lOX); Y = Yall[keep]; I = Iall[keep]
        keep = (I != O) & (I != X) & (I != Y); Y, I = Y[keep], I[keep]
        keep = (J[O, I] != lOX) & (J[O, I] != J[O, Y]) & (J[X, I] != J[X, Y]); Y, I = Y[keep], I[keep]
        cls = classify(J, M, O, X, Y, I)
        cnt = {m: np.bincount(Y[cls == m], minlength=N) for m in (0, 2, 3, 5)}
        ys = np.unique(Y)
        assert (cnt[0][ys] + cnt[2][ys] + cnt[3][ys] + cnt[5][ys] == (q - 1) ** 2).all()
        bad += int(((cnt[3][ys] % 4) != 0).sum() + ((cnt[5][ys] % 16) != 0).sum())
        for m, sq in ((2, 1), (3, 4), (5, 16)):
            if m < q: maxholes[m] = max(maxholes[m], int(cnt[m][ys].max()) // sq)
        for yv in ys:
            key = '+'.join(str(m) for m in (2, 3, 5) if m < q and cnt[m][yv] > 0) or 'none'
            if cnt[0][yv] == 0: key += '|nogen'
            kinds[key] = kinds.get(key, 0) + w
    return N, q, kinds, bad, maxholes

if __name__ == '__main__':
    t0 = time.time()
    N, q, kinds, bad, maxholes = run(sys.argv[3], sys.argv[2])
    tot = sum(kinds.values()); mixed = sum(v for k, v in kinds.items() if '+' in k)
    name = os.path.basename(sys.argv[3])
    row = [name, q, tot, mixed, f'{mixed / tot:.6f}', ' '.join(f'{k}:{v}' for k, v in sorted(kinds.items())), bad,
           maxholes[2], maxholes[3], maxholes[5], f'{time.time() - t0:.1f}']
    if len(sys.argv) > 4:
        new = not os.path.exists(sys.argv[4])
        with open(sys.argv[4], 'a', newline='') as f:
            wr = csv.writer(f)
            if new: wr.writerow(['plane', 'q', 'triangles', 'mixed', 'mixed_frac', 'kinds', 'divisibility_failures',
                                 'max_fano_per_tri', 'max_pg3_per_tri', 'max_pg5_per_tri', 'seconds'])
            wr.writerow(row)
    print(*row, flush=True)
