#!/usr/bin/env python3
"""Class-2 stage of run_g2plus.sh: tau, k*, dead heights and the |Aut| checks per instance (paper 5, Table tab:class2tau).

usage: class2_tau.py <g2plus_results/class2>   -> writes <dir>/class2_tau.csv, prints one line per instance and the
local slopes of log2 tau_max against log2 N over the random p = 2 orders (worst seed per order).
Net instances (c2net-..., gen_class2_stress.py --net, 2026-11-07): N stays |P|^2 (the Latin square graph) so the slopes
compare with the paper's table; n_run is the vertex count of the graph the chain ran on (N + 3|P|).

Reads chain_<inst>.look.txt (BITS: n = N, k = k*, deadMax; maxCandNodes = nodes of the largest tuple search per level,
tau = their max), traces.csv (Traces as the oracle, outcome OK) and aut_gap.txt (from scripts/xeon/stress/aut_group_gap.py:
|P| and |Aut P|; closed form |Aut| = |P|^2 * 6 * |Aut P|, paper 4 sec:class2).
"""
import csv, glob, math, os, re, sys

d = sys.argv[1]
traces = {r["instance"]: float(r["traces_order"]) for r in csv.DictReader(open(f"{d}/traces.csv")) if r["outcome"] == "OK"}
gap = {}
for line in open(f"{d}/aut_gap.txt"):
    f = line.split()
    if len(f) == 3 and f[0].startswith("c2stress"):
        gap[f[0]] = (int(f[1]), int(f[2]))
rows = []
for path in sorted(glob.glob(f"{d}/chain_*.look.txt")):
    inst = os.path.basename(path)[len("chain_"):-len(".look.txt")]
    t = open(path).read()
    bits = dict(re.findall(r"(\w+)=(\S+)", re.search(r"BITS.*", t).group(0)))
    cand = [int(x) for x in re.search(r"maxCandNodes=\[([^\]]*)\]", t).group(1).split(",")]
    ours = float(re.search(r"\|Aut\| = (\S+)", t).group(1))
    g, a = gap[inst.replace("c2net-", "c2stress-", 1)]; closed = g * g * 6 * a
    N, tau = g * g, max(cand)
    rows.append(dict(instance=inst, order=g, N=N, n_run=int(bits["n"]), k=int(bits["k"]), tau=tau, logN_tau=round(math.log2(tau) / math.log2(N), 3),
                     tau_level=cand.index(tau), dead_max=int(bits["deadMax"]), aut_ours=ours, aut_closed=closed,
                     ours_eq_closed=abs(ours / closed - 1) < 1e-5,
                     traces=traces.get(inst, ""), traces_eq_closed=(abs(traces[inst] / closed - 1) < 1e-9) if inst in traces else ""))
with open(f"{d}/class2_tau.csv", "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
for r in rows:
    print(r["instance"], r["order"], r["N"], "k*", r["k"], "tau", r["tau"], "logN", r["logN_tau"], "dead", r["dead_max"],
          "ours=closed", r["ours_eq_closed"], "traces=closed", r["traces_eq_closed"] if r["traces"] != "" else "not answered")
worst = {}
for r in rows:
    if "-rnd-p2-" in r["instance"]:
        worst[r["N"]] = max(worst.get(r["N"], 0), r["tau"])
ns = sorted(worst)
for a, b in zip(ns, ns[1:]):
    print(f"# p=2 worst seed: N {a} -> {b}: local slope {math.log2(worst[b] / worst[a]) / math.log2(b / a):.2f}")
