#!/bin/bash
# Paper 5, Remark "a generating root rule" (laptop, 2026-10-31): the chain with SC_GENFRAME=1.
#   planes-9-16/  the 24 non-Desarguesian planes of orders 9 and 16 (pp-9-2..4, pp-16-2..22)
#   lookahead/    pp-16-6 with both rules (SC_TRACE=1), and the lookahead on 12 planes incl. pp-25-3, -4, -5
# The greedy-rule comparison times (e.g. pp-25-4: 726 s) are from ../bits5. Run from the repository root after
# scripts/run_gradle.sh paperJar. The original runs used the chain built from the code before the November restructuring.
cd "$(dirname "$0")/../../../.." || exit 1
OUTD=${OUTD:-results-run/chain-cost-genframe}; mkdir -p "$OUTD/planes-9-16" "$OUTD/lookahead"
JAR=build/libs/dialysis-paper3.jar
run() { d=$1; name=$2; shift 2; t0=$(date +%s)
  n0=${name%-greedy}; n0=${n0%-gen}
  env "$@" SC_FILES=graphs/pp/$n0 SC_MAXDEPTH=32 OUT="$OUTD/$d/chain.txt" systemd-run --scope --user -q -p MemoryMax=1900M -p MemorySwapMax=0 \
    timeout 1200 java -Xmx1300m -jar "$JAR" chain > "$OUTD/$d/$name.log" 2>&1
  echo "$name rc=$? $(($(date +%s)-t0))s $(grep -o 'agree=[a-z]*' "$OUTD/$d/$name.log" | tail -1) $(grep -h BITS "$OUTD/$d/$name.log" | tail -1)" | tee -a "$OUTD/$d/campaign.log"; }
for n in pp-16-6 pp-9-2 pp-9-3 pp-9-4 $(for i in $(seq 2 22); do [ $i = 6 ] || echo pp-16-$i; done); do run planes-9-16 $n SC_GENFRAME=1; done
run lookahead pp-16-6-greedy SC_TRACE=1 SC_GENFRAME=0
run lookahead pp-16-6-gen SC_TRACE=1 SC_GENFRAME=1
for n in pp-9-2 pp-9-3 pp-9-4 pp-16-2 pp-16-3 pp-16-7 pp-16-10 pp-16-12 pp-16-16 pp-25-3 pp-25-4 pp-25-5; do run lookahead $n SC_GENFRAME=1; done
