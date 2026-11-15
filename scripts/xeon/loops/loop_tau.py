#!/usr/bin/env python3
"""Loop family summary (run_loops.sh stage 4): tau, k*, dead heights, first-root orbit, |Aut| vs Traces, local slopes.

usage: loop_tau.py <loop_results>   -> writes <dir>/loop_tau.csv, prints one line per instance, then per (kind, p) the
worst seed per order and the local slopes of log2 tau_max against log2 N, N = |Q|^2 (cells), as in the third paper's class-2
table (class2_tau.py), so the group rows compare with tab:class2tau and the class2net run.
tau = max over levels of maxCandNodes (BITS line); tau_level = the level where it sits (0 = first root).
"""
import csv, glob, math, os, re, sys
from collections import defaultdict

d = sys.argv[1]
traces, tr_status = {}, {}
if os.path.exists(f"{d}/traces.csv"):
    for r in csv.DictReader(open(f"{d}/traces.csv")):
        tr_status[r["instance"]] = r["outcome"]
        if r["outcome"] == "OK":
            traces[r["instance"]] = float(r["traces_order"])
rows = []
for path in sorted(glob.glob(f"{d}/chain_lpnet-*.look.txt")):
    inst = os.path.basename(path)[len("chain_"):-len(".look.txt")]
    kind, p, dd, e, s = re.match(r"lpnet-(\w+)-p(\d+)-d(\d+)-e(\d+)-s(\d+)", inst).groups()
    p, dd, e = int(p), int(dd), int(e); order = p ** (dd + e); N = order * order
    t = open(path).read(); b = re.search(r"BITS.*", t)
    row = dict(instance=inst, kind=kind, p=p, order=order, N=N, seed=int(s))
    if not b or "|Aut| =" not in t:
        row.update(status="TIMEOUT" if "TIMEOUT" in t else "INCOMPLETE"); rows.append(row); continue
    bits = dict(re.findall(r"(\w+)=(\S+)", b.group(0)))
    cand = [int(x) for x in re.search(r"maxCandNodes=\[([^\]]*)\]", t).group(1).split(",")]
    orbits = [int(x) for x in re.search(r"orbits=\[([^\]]*)\]", t).group(1).split(",")]
    classes = [int(x) for x in re.search(r"classes=\[([^\]]*)\]", t).group(1).split(",")]
    ours = float(re.search(r"\|Aut\| = (\S+)", t).group(1)); secs = float(re.search(r"ours ([0-9.]+)s", t).group(1))
    tau = max(cand)
    row.update(status="OK", k=int(bits["k"]), tau=tau, tau_level=cand.index(tau), logN_tau=round(math.log2(max(tau, 2)) / math.log2(N), 3),
               dead_max=int(bits["deadMax"]), dead_nodes=int(bits["deadNodes"]), r0_class=classes[0], r0_orbit=orbits[0],
               aut_ours=ours, seconds=secs, traces=traces.get(inst, tr_status.get(inst, "")),
               agree=(abs(ours / traces[inst] - 1) < 1e-6) if inst in traces else "")
    rows.append(row)
if not rows:
    sys.exit("no chain results")
fields = ["instance", "kind", "p", "order", "N", "seed", "status", "k", "tau", "tau_level", "logN_tau", "dead_max",
          "dead_nodes", "r0_class", "r0_orbit", "aut_ours", "seconds", "traces", "agree"]
with open(f"{d}/loop_tau.csv", "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=fields, restval=""); w.writeheader(); w.writerows(rows)
for r in rows:
    if r["status"] != "OK":
        print(r["instance"], r["status"]); continue
    print(f'{r["instance"]} order {r["order"]} k* {r["k"]} tau {r["tau"]} (level {r["tau_level"]}) logN {r["logN_tau"]} '
          f'dead {r["dead_max"]} r0 orbit {r["r0_orbit"]}/{r["r0_class"]} {r["seconds"]:.0f}s |Aut| {r["aut_ours"]:.6g} '
          f'Traces {r["traces"] if r["traces"] != "" else "-"} agree {r["agree"]}')
if any(r["status"] == "OK" and r["agree"] is False for r in rows):
    print("!!! |Aut| DISAGREES WITH TRACES on:", [r["instance"] for r in rows if r["status"] == "OK" and r["agree"] is False])
worst = defaultdict(dict)
for r in rows:
    key = (r["kind"], r["p"]); cur = worst[key].get(r["N"])
    val = r["tau"] if r["status"] == "OK" else None          # a timeout is a lower bound: shown, not used in slopes
    if r["status"] != "OK":
        worst[key].setdefault(r["N"], "timeout")
    elif cur in (None, "timeout") or val > cur:
        worst[key][r["N"]] = val
for (kind, p), m in sorted(worst.items()):
    ns = sorted(m)
    print(f"# {kind} p={p} worst seed per order: " + ", ".join(f"N={n}: {m[n]}" for n in ns))
    for a, b in zip(ns, ns[1:]):
        if isinstance(m[a], int) and isinstance(m[b], int):
            print(f"#   N {a} -> {b}: local slope {math.log2(m[b] / m[a]) / math.log2(b / a):.2f}")
