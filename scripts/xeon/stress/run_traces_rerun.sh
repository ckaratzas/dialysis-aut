#!/bin/bash
# 2026-10-31: re-run the Traces oracle on the instances whose Traces run FAILED in stress_look_bits
# (java.lang.OutOfMemoryError in the Java graph loader at TRACES_HEAP=1g: 243 s3, ctl 256, rnd 256 x3).
# Copy into the stress-xeon folder next to run_look_bits.sh and run there. The chain runs are already done and skipped;
# only the FAIL_/TIMEOUT rows of traces.csv are removed (backup kept) so that Traces runs again.
# Memory: TRACES_HEAP is the Java heap only; Traces itself is native. 3g heap + native stays under a 6 GB limit.
cd "$(dirname "$0")"
OUT=${OUT:-./stress_look_bits}
[ -f "$OUT/traces.csv" ] || { echo "no $OUT/traces.csv"; exit 2; }
cp "$OUT/traces.csv" "$OUT/traces.csv.bak.$(date +%Y%m%d%H%M%S)"
grep -vE ',(FAIL_[0-9]+|TIMEOUT)$' "$OUT/traces.csv" > "$OUT/traces.csv.tmp" && mv "$OUT/traces.csv.tmp" "$OUT/traces.csv"
echo "removed failed Traces rows; re-running Traces with TRACES_HEAP=${TRACES_HEAP:-3g}"
OUT="$OUT" TRACES_HEAP=${TRACES_HEAP:-3g} XMS=${XMS:-1g} TRACES_TIMEOUT=${TRACES_TIMEOUT:-14400} exec ./run_look_bits.sh
