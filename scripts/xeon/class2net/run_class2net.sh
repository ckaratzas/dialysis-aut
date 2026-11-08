#!/bin/bash
# Class-2 stress stage rerun with the net reduction (2026-11-07) and larger orders. Paper 5's class-2 table
# (tab:class2tau: tau <= N^0.69 on orders 32..256, look mode) was measured on the Latin square graph; SC_NET=1 runs the
# same chain on the net's incidence graph (points + rows/columns/symbols), which lowered tau on the laptop
# (order 64: 154 -> 22, order 128: 474 -> 262). The instances here ARE those incidence graphs (gen_class2_stress.py
# --net, same line numbering as SC_NET), so orders 512..1024 fit (3N edges instead of 3N(n-1)/2).
#
#   1. chain, look mode, every instance (run_stress.sh NET=1)  -> $OUT/chain_c2net-*.look.{txt,log}, traces.csv
#   2. |Aut P| by GAP (closed form |Aut| = |P|^2 * 6 * |Aut P|)  -> $OUT/aut_gap.txt
#   3. tau table + local slopes (N = |P|^2 as in the paper)     -> $OUT/class2_tau.csv, $OUT/class2_tau.txt
#
# Usage (inside tmux, from this folder):  ./run_class2net.sh
# Settings: SPECS [paper set + orders 512, 729, 1024, 3 seeds each], OUT [./class2net_results], JOBS [2], HEAP [24g],
#   TIMEOUT_S [28800 per chain run], TRACES_TIMEOUT [3600; 0 = skip Traces], QUERY_MS [28800000], GAP [gap], GAP_MEM [8g]
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
PAPER="2,3,2,1 2,3,2,2 2,3,2,3 2,4,2,1 2,4,2,2 2,4,2,3 2,4,3,1 2,4,3,2 2,4,3,3 3,3,2,1 3,3,2,2 3,3,2,3 2,5,3,1 2,5,3,2 2,5,3,3 ctl:3,4,1,0 ctl:2,6,2,0"
NEW=$(for de in 6,3 5,4 4,2:p3 3,3:p3 7,3 6,4; do for s in 1 2 3; do
        case $de in *:p3) echo "3,${de%:p3},$s" ;; *) echo "2,$de,$s" ;; esac; done; done | tr '\n' ' ')
SPECS=${SPECS:-$PAPER $NEW}; OUT=${OUT:-$HERE/class2net_results}; GAP=${GAP:-gap}; GAP_MEM=${GAP_MEM:-8g}
mkdir -p "$OUT"
echo "$(date +%T) specs: $SPECS"
NET=1 SPECS="$SPECS" MODES=look OUT="$OUT" INST="$HERE/net_instances" JOBS=${JOBS:-2} HEAP=${HEAP:-24g} \
  TIMEOUT_S=${TIMEOUT_S:-28800} TRACES_TIMEOUT=${TRACES_TIMEOUT:-3600} TRACES_HEAP=${TRACES_HEAP:-8g} \
  QUERY_MS=${QUERY_MS:-28800000} JAR="$HERE/dialysis-paper3.jar" "$HERE/run_stress.sh"
echo "$(date +%T) GAP |Aut P|"
python3 "$HERE/aut_group_gap.py" "$OUT/aut_gap.g" $(for sp in $SPECS; do case $sp in ctl:*) echo "ctl,${sp#ctl:}" ;; *) echo "rnd,$sp" ;; esac; done)
"$GAP" -q -o "$GAP_MEM" "$OUT/aut_gap.g" > "$OUT/aut_gap.txt" 2> "$OUT/aut_gap.err"
python3 "$HERE/class2_tau.py" "$OUT" | tee "$OUT/class2_tau.txt"
echo "$(date +%T) done -> $OUT/class2_tau.txt"
