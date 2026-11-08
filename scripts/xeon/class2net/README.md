# Class-2 stress rerun with the net reduction (Xeon, 2026-11-07)

Question: does the clique-geometry (net) reduction of 2026-11-07 (`SC_NET=1`, `cliqueGeometry` in ChainSupport.kt)
lower the growth of tau on random class-2 group tables, measured in paper 5 (tab:class2tau) as tau <= N^0.69 on orders
32..256, and how does tau grow at orders 512, 729 and 1024?

Instances: `gen_class2_stress.py --net` writes the incidence graph of the net of the Cayley table (N = |P|^2 points of
degree 3, 3|P| lines of degree |P|, 3N edges), with the lines numbered in the order `cliqueGeometry` finds them. On the
laptop the chain on these files gives the same counters as `SC_NET=1` on the Latin square graph (tau per level, k*, dead
heights, dead nodes, queries) on orders 32, 64, 128. The dense graph of order 512 would have 200M edges; the incidence
graph has 786k. The line numbering matters: with rows, columns, symbols numbered in that order, the level-0 search of
order 128 had 711 nodes instead of 31 (same |Aut|, all other levels identical).

Laptop comparison, look mode (Latin square graph -> net):

| order | N | tau | k* | dead height |
|---|---|---|---|---|
| 32 | 1,024 | 8 -> 2 | 2 -> 2 | 0 -> 0 |
| 64 | 4,096 | 154 -> 22 | 7 -> 3 | 4 -> 1 |
| 128 | 16,384 | 474 -> 262 | 7 -> 6 | 4 -> 3 |

Run (tmux, from the unpacked folder): `./run_class2net.sh`. It runs the paper's 17 instances and 18 new ones
(order 512: p=2 d,e = 6,3 and 5,4; order 729: p=3 4,2 and 3,3; order 1024: p=2 7,3 and 6,4; 3 seeds each), in
increasing size, look mode, then Traces as the oracle on the same files, then GAP for |Aut P|, then
`class2_tau.py` (N = |P|^2 as in the paper, so the slopes compare). Resumable. Defaults: JOBS=2, HEAP=24g,
TIMEOUT_S=28800 per chain run. Generation of an order-1024 instance takes an estimated 10 minutes (pure Python; order 512 took 2.4 min on the laptop).

Memory: each chain JVM reached 3.7-5.2 GB resident at order 512. On the 7 GB server the first attempt (JOBS=2) was
killed by the kernel OOM killer (rc=137); the large orders were rerun with `SPECS="2,6,3,1 2,5,4,1 3,4,2,1" JOBS=1
HEAP=5g XMS=1g`. GAP was not installed on the server; |Aut P| was computed on the laptop from the same `aut_gap.g`.

Results of the 2026-11-07/08 run: `results/xeon-2026-11-class2net/` (README there). Orders 1024 and order 729 with
d,e = 3,3 were not run.

Report: `class2net_results/class2_tau.txt` and `class2_tau.csv` (tau, k*, dead heights, ours = closed form,
Traces = closed form), and the timeouts in `chain_campaign.log`.
