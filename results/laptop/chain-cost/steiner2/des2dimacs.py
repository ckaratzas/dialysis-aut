"""GAP DESIGN-package .des(.gz) file (Krcadinac's Steiner 2-design catalogue; untrusted data, parsed only) -> DIMACS
incidence graphs (points 1..v, blocks v+1..v+b). usage: des2dimacs.py FILE OUTDIR PREFIX MAXCOUNT"""
import sys, gzip, re, os
path, out, pre, mx = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
txt = (gzip.open(path, 'rt') if path.endswith('.gz') else open(path)).read()
recs = txt.split('rec(')[1:]
step = max(1, len(recs) // mx) if mx > 0 else 1
picked = list(range(0, len(recs), step))[:mx] if mx > 0 else range(len(recs))
for i in picked:
    r = recs[i]
    v = int(re.search(r'\bv := (\d+)', r).group(1))
    j = r.index('blocks := [') + len('blocks := ')
    depth = 0; k = j
    while True:
        c = r[k]
        if c == '[': depth += 1
        elif c == ']':
            depth -= 1
            if depth == 0: break
        k += 1
    blocks = [list(map(int, b.split(','))) for b in re.findall(r'\[([\d,\s]+)\]', r[j + 1:k])]
    assert all(1 <= x <= v for b in blocks for x in b)
    E = [(x, v + bi + 1) for bi, b in enumerate(blocks) for x in b]
    name = f"{pre}-{i + 1:06d}"
    with open(os.path.join(out, name), 'w') as f:
        f.write(f"p edge {v + len(blocks)} {len(E)}\n"); f.writelines(f"e {a} {b}\n" for a, b in E)
print(f"{path}: {len(recs)} designs, wrote {len(list(picked))}")
