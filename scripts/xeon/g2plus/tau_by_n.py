#!/usr/bin/env python3
"""tau per family as a function of n, from the families stage of run_g2plus.sh (paper 5, Table tab:taun).

usage: tau_by_n.py <g2plus_results dir>   -> writes <dir>/tau_by_n.csv, prints the LaTeX rows and a fit per family.

Reads families_summary.txt (BITS fields: n, k = exact depth k*, tuple = log2 tau, deadMax) and keeps instances with
agree=true (or agree=paper4chain). One row per (family, n): instances, k* range, max and median tau, max log_n tau, max dead height. Planes run with
SC_PRUNE=1 (pp-27-6..9, see README) are counted in a separate column. Fit: least squares of log2 tau_max(n) on log2 n
over the rows with tau_max > 1 (the local exponent of tau in n), and the slope between the two largest n.
"""
import collections, csv, math, re, statistics, sys

PRUNED = {"pp-27-6", "pp-27-7", "pp-27-8", "pp-27-9"}
d = sys.argv[1]
rows = collections.defaultdict(list)
for line in open(f"{d}/families_summary.txt"):
    # agree=paper4chain: no Traces answer, |Aut| equal to paper 4's chain (CHH_cc(7-7)_1078-2, rerun with SC_NO_TRACES=1)
    if line.startswith("#") or not ("agree=true" in line or "agree=paper4chain" in line):
        continue
    name = line.split()[0]
    fam = "chh" if name.startswith("CHH") else re.sub(r"-\d+(-\d+)?$", "", name)
    fam = {"pg2": "pg"}.get(fam, fam)
    f = dict(re.findall(r"(\w+)=(\S+)", line))
    rows[(fam, int(f["n"]))].append((name, int(f["k"]), float(f["tuple"]), int(f["deadMax"])))

out = []
for (fam, n), v in sorted(rows.items()):
    t = max(x[2] for x in v)
    out.append(dict(family=fam, n=n, instances=len(v), pruned=sum(x[0] in PRUNED for x in v),
                    kmin=min(x[1] for x in v), kmax=max(x[1] for x in v), tau_max=round(2 ** t), tau_median=statistics.median(round(2 ** x[2]) for x in v),
                    log2_tau_max=round(t, 2), logn_tau_max=round(t / math.log2(n), 3),
                    dead_max=max(x[3] for x in v), argmax=max(v, key=lambda x: x[2])[0]))
with open(f"{d}/tau_by_n.csv", "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(out[0]))
    w.writeheader(); w.writerows(out)

for r in out:
    k = f"{r['kmin']}" if r["kmin"] == r["kmax"] else f"{r['kmin']}--{r['kmax']}"
    p = f" ({r['pruned']})" if r["pruned"] else ""
    print(f"{r['family']} & {r['n']:,} & {r['instances']}{p} & {k} & {r['tau_max']} & {r['logn_tau_max']:.2f} & {r['dead_max']} \\\\")
for fam in sorted({r["family"] for r in out}):
    pts = [(math.log2(r["n"]), r["log2_tau_max"]) for r in out if r["family"] == fam and r["tau_max"] > 1]
    if len(pts) < 2:
        print(f"# {fam}: tau_max = 1 on all but {len(pts)} n; no fit"); continue
    mx = sum(x for x, _ in pts) / len(pts); my = sum(y for _, y in pts) / len(pts)
    sxx = sum((x - mx) ** 2 for x, _ in pts)
    b = sum((x - mx) * (y - my) for x, y in pts) / sxx if sxx else float("nan")
    (x1, y1), (x2, y2) = sorted(pts)[-2:]
    last = (y2 - y1) / (x2 - x1) if x2 != x1 else float("nan")
    print(f"# {fam}: fit log2 tau = {b:.2f} log2 n + {my - b * mx:.2f} over {len(pts)} n; last slope {last:.2f}")
