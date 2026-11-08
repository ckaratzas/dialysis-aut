"""Group 3-WL as the node test of the class-2 tuple search, p odd (paper 5, Section sec:class2gpi, 2026-11-08).

Search, marks and group 2-WL as in group_wl2_test.py (its code up to the test loop is executed here, same arguments and
environment: NONCENTRAL, BASIS, ROOTS). Then classical 3-WL on triples (x,y,z) of elements: a round maps (x,y,z) to
(col(x,y,z), multiset over g of (col(g,y,z), col(x,g,z), col(x,y,g))), hashed by sum_g r1[col(g,y,z)] r2[col(x,g,z)]
r3[col(x,y,g)] (three independent hashes, r < P3 = 2039, so the float64 einsum is exact: sums < 243 * 2039^3 < 2^53).
Hash collisions can only merge colours, so a reported split is real.
Initial colour (Brachter-Schweitzer Version II): marks of x, y, z and the marked isomorphism type of <x,y,z>. For p odd,
class 2, exponent p, use the Baer Lie ring L = V + W, log(v,w) = (v, w - beta(v,v)/2), [l,l'] = (0, beta(v,v') - beta(v',v)).
<x,y,z> corresponds to the Lie subring spanned by l_x, l_y, l_z and their 3 brackets, a quotient of the free 6-dimensional
class-2 algebra on 3 generators; the marked type is the kernel of the 5 x 6 matrix [l_x l_y l_z [l_x,l_y] [l_x,l_z]
[l_y,l_z]] over F_p, i.e. its row space, stored as the reduced row echelon form.
Tested: the level-L dead tops (L = env LEVEL, default 2): up to NSURV that group 2-WL does not split, NSPLIT that it splits,
and NALIVE alive nodes of level L (soundness).
Usage: python3 -I group_wl3_test.py <dir of gen_class2_stress.py> p d e seed [seq_seed]
"""
import os, sys
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "group_wl2_test.py")).read()
exec(compile(src[:src.index("rs = np.random.default_rng(5)\ndead")], "group_wl2_test.py", "exec"))
assert p % 2 == 1 and int(order.max()) == p, "Baer colour needs p odd and exponent p"
LEVEL = int(os.environ.get("LEVEL", 2)); NSURV, NSPLIT, NALIVE = (int(os.environ.get(v, dv)) for v, dv in
                                                                  (("NSURV", 12), ("NSPLIT", 4), ("NALIVE", 6)))
P3 = 2039
half = (p + 1) // 2
dig = np.array([[(x // p ** i) % p for i in range(d + e)] for x in range(n)], dtype=np.int64)
Bt = np.array(beta, dtype=np.int64)                                      # beta[k][i][j]
V = dig[:, :d]
bet = lambda a, b: np.einsum("ni,kij,nj->nk", a, Bt, b) % p              # beta(v_a, v_b) rowwise
Lie = np.concatenate([V, (dig[:, d:] - half * bet(V, V)) % p], axis=1)   # (n, d+e)
BR = (np.einsum("ai,kij,bj->abk", V, Bt, V) - np.einsum("bi,kij,aj->abk", V, Bt, V)) % p   # [x,y] W-part, (n, n, e)
# sanity: the Lie law reproduces the group law, log(xy) = l_x + l_y + [l_x,l_y]/2
X2, Y2 = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
lhs = Lie[T[X2, Y2]]; rhs = Lie[X2] + Lie[Y2]; rhs[..., d:] += half * BR
assert np.array_equal(lhs % p, rhs % p), "Baer correspondence check failed"

def rref_codes(M):
    """Batched RREF over F_p of M (N, r, c); returns one int64 code per matrix (base-p digits of the RREF)."""
    N, r, c = M.shape; M = M.astype(np.int16); rank = np.zeros(N, dtype=np.int64); rows = np.arange(r)
    invmod = np.array([0] + [pow(a, p - 2, p) for a in range(1, p)], dtype=np.int16)
    for j in range(c):
        cand = (M[:, :, j] != 0) & (rows[None, :] >= rank[:, None])
        idx = np.nonzero(cand.any(1))[0]
        if not len(idx): continue
        piv = cand[idx].argmax(1); rr = rank[idx]
        a = M[idx, rr].copy(); M[idx, rr] = M[idx, piv]; M[idx, piv] = a
        M[idx, rr] = (M[idx, rr] * invmod[M[idx, rr, j]][:, None]) % p
        prow = M[idx, rr]; f = M[idx, :, j].copy(); f[np.arange(len(idx)), rr] = 0
        M[idx] = (M[idx] - f[:, :, None] * prow[:, None, :]) % p
        rank[idx] += 1
    w = p ** np.arange(r * c, dtype=np.int64)
    return (M.reshape(N, -1).astype(np.int64) * w).sum(1)

t0 = time.time()
code = np.empty((n, n, n), dtype=np.int64)
zero = np.zeros((n, n, d), dtype=np.int64)
for x in range(n):                                                       # one x-slice (n*n triples) at a time
    Y3, Z3 = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
    cols = [np.broadcast_to(Lie[x], (n, n, d + e)), Lie[Y3], Lie[Z3],
            np.concatenate([zero, np.broadcast_to(BR[x][:, None, :], (n, n, e))], -1),
            np.concatenate([zero, np.broadcast_to(BR[x][None, :, :], (n, n, e))], -1),
            np.concatenate([zero, BR], -1)]
    code[x] = rref_codes(np.stack(cols, axis=-1).reshape(n * n, d + e, 6)).reshape(n, n)
_, base3 = np.unique(code, return_inverse=True); base3 = base3.reshape(n, n, n); del code
print(f"marked triple types: {base3.max() + 1} ({time.time() - t0:.0f}s)", flush=True)

def wl3_split(m1, m2, rs):
    c = [base3 * 125 + (m[:, None, None] * 25 + m[None, :, None] * 5 + m[None, None, :]) for m in (m1, m2)]
    allv, invv = np.unique(np.concatenate([c[0].ravel(), c[1].ravel()]), return_inverse=True)
    c = [invv[:n ** 3].reshape(n, n, n), invv[n ** 3:].reshape(n, n, n)]; nc = len(allv)
    if not np.array_equal(np.bincount(c[0].ravel(), minlength=nc), np.bincount(c[1].ravel(), minlength=nc)): return True, 0
    rounds = 0
    while True:
        rounds += 1
        r = [rs.integers(1, P3, size=nc).astype(np.float64) for _ in range(9)]
        keys = []
        for x in c:
            kk = x.astype(np.int64)
            for h in range(3):
                S = np.einsum("gyz,xgz,xyg->xyz", r[3 * h][x], r[3 * h + 1][x], r[3 * h + 2][x])
                kk = kk * P3 + np.mod(S.astype(np.int64), P3)
            keys.append(kk.ravel())
        allv, invv = np.unique(np.concatenate(keys), return_inverse=True); del keys
        new = [invv[:n ** 3].reshape(n, n, n), invv[n ** 3:].reshape(n, n, n)]
        if not np.array_equal(np.bincount(new[0].ravel(), minlength=len(allv)), np.bincount(new[1].ravel(), minlength=len(allv))):
            return True, rounds
        if len(allv) == nc: return False, rounds
        c, nc = new, len(allv)

rs = np.random.default_rng(5); pick = random.Random(11)
dead = [x for x in nodes if not x[2]]; alive = [x for x in nodes if x[2] and x[0] == LEVEL]
tops = [x for x in dead if x[4] and x[0] == LEVEL]; pick.shuffle(tops)
surv, split = [], []
for x in tops:
    if len(surv) >= NSURV and len(split) >= NSPLIT: break
    s2, _ = wl2_split(marks(gseq[:LEVEL]), marks(list(x[1])), rs)
    (split if s2 else surv).append(x)
tests = [("dead, 2-WL same", x) for x in surv[:NSURV]] + [("dead, 2-WL split", x) for x in split[:NSPLIT]] + \
        [("alive", x) for x in pick.sample(alive, min(len(alive), NALIVE))]
res = collections.Counter(); rmax = 0
for label, (lev, hs, a, h, _) in tests:
    t1 = time.time(); s3, rr = wl3_split(marks(gseq[:lev]), marks(list(hs)), rs); rmax = max(rmax, rr)
    res[(label, "group-wl3 " + ("split" if s3 else "same"))] += 1
    print(f"   {label:18s} images {hs} -> 3-WL {'split' if s3 else 'same'} after {rr} rounds, {time.time() - t1:.0f}s", flush=True)
print(f"class2 p={p} d={d} e={e} seed={seed} n={n} roots={gseq} level={LEVEL} levelTops={len(tops)} maxRounds={rmax} "
      f"{time.time() - t0:.0f}s", flush=True)
for key in sorted(res): print("   ", key, res[key], flush=True)
