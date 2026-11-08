# Class-2 stress stage on the net incidence graphs (Xeon, 2026-11-07/08)

Paper 5 v2, Table tab:class2tau (column "net"). Runner: `scripts/xeon/class2net/run_class2net.sh` (README there);
chain in look mode on the incidence graph of the net of each Cayley table (`gen_class2_stress.py --net`, the same graph
the chain builds with `SC_NET=1` from the Latin square graph). The Latin square graph columns of the table are in
`results/xeon-2026-11-chain-cost/class2/`.

Files
- `chain_c2net-*.look.txt` / `.log`: chain output (BITS line: k, deadMax, maxCandNodes = tau per level) and the log.
  Order 512 seeds 2 and 3 have only a `.log`: the first attempt was killed by the kernel OOM killer (rc=137, two 24g JVMs
  on a 7 GB machine) and they were not rerun.
- `chain_campaign.log`, `summary.txt`: the run as it happened (the OOM kills, then the rerun of `2,6,3,1 2,5,4,1
  3,4,2,1` with JOBS=1 HEAP=5g).
- `class2_tau.txt` / `.csv`: tau, k*, dead heights, ours = closed form, written by `scripts/xeon/g2plus/class2_tau.py .`
  on the laptop (2026-11-08), because the server had no GAP.
- `aut_gap.txt`: |Aut P|. The three large groups (`aut_gap_large.txt`) were computed on the laptop by GAP from the
  server's `aut_gap.g`; the 17 paper-set values are copied from `results/xeon-2026-11-chain-cost/class2/aut_gap.txt`
  (same groups: the generator is deterministic in p, d, e, seed).
- `traces.csv`: Traces as the oracle on the three large instances (729: agrees; 512: killed, rc=137). The rerun
  overwrote the earlier file and dropped its header; `traces_raw.csv` is the file as written, `traces.csv` the same
  rows with the header added. Traces on the 17 paper-set net graphs is not in this run.

Every finished run is exact and matches |P|^2 * 6 * |Aut P|. Wall times are not comparable with the Latin square graph
run (different jar builds); tau, k* and the dead heights are counts. Reproduced on the laptop with the dialysis-aut jar
(2026-11-08): c2net-rnd-p2-d4-e2-s1 and c2net-rnd-p2-d4-e3-s1 give the same maxCandNodes per level, k* and deadMax.
