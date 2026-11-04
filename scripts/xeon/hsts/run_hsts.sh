#!/bin/bash
# Paper 5, hidden-STS voltage covers on the Xeon: the budgeted chain (ChainCampaign.stabiliserChain, default settings,
# PI starting colouring, generator pruning) on covers of J(m,2) over S3 with voltages from a hidden Steiner triple
# system (paper 4 diagnostic family, scripts/paper4/gen_voltage_cover.py), m = 13 .. 43. The laptop cannot hold the
# PI colouring from m = 19 on (OOM at 1.3 GB heap); with 1-WL instead every vertex is one class and level 0 alone needs ~n
# queries. One instance at a time, smallest first, resumable. Then, separately, uncoloured Traces on every instance as
# the oracle (-> $OUT/traces.csv), as in run_stress.sh: run inline, a slow Traces run would also lose the chain's
# output (chh CHH_cc(7-7)_1078-2: chain 211 s in paper 4, but with Traces inline the run hit the 4 h limit with no output).
#
# Usage (inside tmux, in this folder):  ./run_hsts.sh   (the jar in this folder: PI_HASH_KEYS needs the 2026-11-03 build)
# Settings: JAR [./dialysis-paper3.jar, the jar of the g2plus run], HEAP [4500m], XMS [1g], TIMEOUT_S [14400],
#           SC_THREADS [12], SC_PRUNE [1], PI_HASH_KEYS [1], PI_NO_STORE [1], PI_PHASE2_GUARD [1e12], PI_THREADS [12: PI's pool, same result],
#           JAVA [java], OUT [./hsts_results],
#           NAMES [the six instances, smallest first], TRACES_TIMEOUT [14400 per instance, 0 = skip Traces], TRACES_HEAP [3g; Traces itself is native, unbounded by it]
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
JAR=${JAR:-$HERE/dialysis-paper3.jar}; HEAP=${HEAP:-4500m}; XMS=${XMS:-1g}; TIMEOUT_S=${TIMEOUT_S:-14400}
JAVA=${JAVA:-java}; OUT=${OUT:-$HERE/hsts_results}; export SC_THREADS=${SC_THREADS:-12}
export SC_PRUNE=${SC_PRUNE:-1} SC_NO_TRACES=1 PI_HASH_KEYS=${PI_HASH_KEYS:-1} PI_NO_STORE=${PI_NO_STORE:-1} PI_PHASE2_GUARD=${PI_PHASE2_GUARD:-1000000000000}; PI_THREADS=${PI_THREADS:-12}; TRACES_TIMEOUT=${TRACES_TIMEOUT:-14400}; TRACES_HEAP=${TRACES_HEAP:-3g}
[ -f "$JAR" ] || { echo "jar not found: $JAR"; exit 2; }
mkdir -p "$OUT"; TMPBASE=${TMP_DIR:-${TMPDIR:-/tmp}}; RUNTMP=$(mktemp -d "$TMPBASE/hsts.XXXXXX") || exit 2
trap 'rm -rf "${RUNTMP:?}"' EXIT; trap 'exit 130' INT TERM
JAVA_HOME_GUESS=$(dirname "$(dirname "$(readlink -f "$(command -v "$JAVA")")")"); JSIG=$JAVA_HOME_GUESS/lib/server/libjsig.so; [ -f "$JSIG" ] || JSIG=""
NAMES=${NAMES:-"vc-S3-m13-sts13 vc-S3-m19-stsrand-1 vc-S3-m25-stsrand-1 vc-S3-m31-stsrand-1 vc-S3-m37-stsrand-1 vc-S3-m43-stsrand-1"}
for name in $NAMES; do
  log="$OUT/$name.log"
  if [ -s "$log" ] && grep -q 'BITS n=\|TIMEOUT' "$log"; then echo "$(date +%T) skip $name"; continue; fi
  jt=$(mktemp -d "$RUNTMP/jvm.XXXXXX"); t0=$(date +%s)
  env LD_PRELOAD=$JSIG SC_PROGRESS=1 SC_FILES="$HERE/inst/$name" SC_MAXDEPTH=32 OUT="$OUT/$name.txt" \
    timeout "$TIMEOUT_S" "$JAVA" -Xms$XMS -Xmx$HEAP -XX:+UseG1GC -Ddialysis.parallelism=$PI_THREADS -Ddialysis.tmpDir=$jt -jar "$JAR" chain > "$log" 2>&1
  rc=$?; rm -rf "${jt:?}"; [ $rc -eq 124 ] && echo "TIMEOUT after ${TIMEOUT_S}s" >> "$log"
  echo "$(date +%T) $name rc=$rc $(( $(date +%s) - t0 ))s $(grep -ho 'agree=[a-z]*' "$log" | tail -1) $(grep -h 'BITS' "$log" | tail -1 | cut -c1-200)" | tee -a "$OUT/campaign.log"
done
if [ "$TRACES_TIMEOUT" != 0 ]; then
  for name in $NAMES; do
    grep -q ",$name," "$OUT/traces.csv" 2>/dev/null && continue
    jt=$(mktemp -d "$RUNTMP/jvm.XXXXXX"); echo "$(date +%T) Traces $name"
    env LD_PRELOAD=$JSIG TR_FILE="$HERE/inst/$name" TR_COLOUR=none OUT="$OUT/traces.csv" \
      timeout "$TRACES_TIMEOUT" "$JAVA" -Xms$XMS -Xmx$TRACES_HEAP -Ddialysis.tmpDir=$jt -jar "$JAR" oracle >> "$OUT/traces.log" 2>&1
    rc=$?; rm -rf "${jt:?}"
    [ $rc -ne 0 ] && echo "hsts,$name,,,none,,,,,$((TRACES_TIMEOUT * 1000)),$([ $rc -eq 124 ] && echo TIMEOUT || echo FAIL_$rc)" >> "$OUT/traces.csv"
    echo "$(date +%T) Traces $name rc=$rc $(grep ",$name," "$OUT/traces.csv" | tail -1)" | tee -a "$OUT/campaign.log"
  done
fi
