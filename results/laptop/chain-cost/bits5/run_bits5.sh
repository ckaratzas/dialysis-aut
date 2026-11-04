#!/bin/bash
# Paper 3, laptop family run (Table "Laptop family run"): the chain on chh (-1 instances), pg, pp up to pp-25-5, sts and
# latin-sw-*-1, with the default settings, 1.3 GB heap and 20 min per instance; one line per instance in campaign.log
# (agree = the inline Traces oracle, INVOCATIONS, BITS). Run from the repository root after scripts/run_gradle.sh paperJar.
# The original run (2026-10-31) used the same chain, built from the code before the November restructuring.
cd "$(dirname "$0")/../../../.." || exit 1
OUTD=${OUTD:-results-run/chain-cost-bits5}; mkdir -p "$OUTD"
JAR=build/libs/dialysis-paper3.jar
run_fam() {
  fails=0
  for inst in "$@"; do
    name=$(basename "$inst"); t0=$(date +%s)
    SC_FILES=graphs/$inst SC_MAXDEPTH=32 OUT="$OUTD/chain.txt" systemd-run --scope --user -q -p MemoryMax=1900M -p MemorySwapMax=0 \
      timeout 1200 java -Xmx1300m -jar "$JAR" chain > "$OUTD/$name.log" 2>&1
    rc=$?; b=$(grep -h 'BITS' "$OUTD/$name.log" | tail -1); a=$(grep -h 'Aut| =' "$OUTD/$name.log" | tail -1 | grep -o 'agree=[a-z]*' | tail -1)
    inv=$(grep -h 'INVOCATIONS' "$OUTD/$name.log" | tail -1)
    echo "$name rc=$rc $(($(date +%s)-t0))s $a $inv $b" | tee -a "$OUTD/campaign.log"
    if [ -z "$b" ]; then fails=$((fails+1)); else fails=0; fi
    [ $fails -ge 2 ] && { echo "STOP family after 2 failures" | tee -a "$OUTD/campaign.log"; break; }
  done
}
run_fam $(ls graphs/chh | grep -- '-1$' | sort -t_ -k3n | sed 's|^|chh/|')
run_fam $(for q in 2 3 4 5 7 8 9 11 13 16 17 19 23 25; do echo pg/pg2-$q; done)
run_fam $(ls graphs/pp | sort -t- -k2n -k3n | awk -F- '$2<25 || ($2==25 && $3<=5)' | sed 's|^|pp/|')
run_fam $(ls graphs/sts | sort -t- -k2n | sed 's|^|sts/|')
run_fam $(for q in $(seq 10 30); do echo latin-sw/latin-sw-$q-1; done)
echo ALLDONE | tee -a "$OUTD/campaign.log"
