#!/bin/bash
# Loop family (2026-11-09): nets of centrally nilpotent class-2 LOOPS vs class-2 groups of the same order. Question: does
# tau (largest tuple search) grow on loops as on class-2 groups, or faster? Diagnostic family, not a benchmark.
#
#   1. generate the net incidence graphs (gen_loop_stress.py --net; self-checks)      -> $INST, $OUT/generate.log
#   2. the chain, look mode (as the third paper's class-2 stage), one JVM per instance       -> $OUT/chain_<name>.look.{txt,log}
#   3. uncoloured Traces on every instance (oracle only)                              -> $OUT/traces.csv
#   4. tau table, |Aut| checks, local slopes                                          -> $OUT/loop_tau.{csv,txt}
#
# Usage (inside tmux, from this folder):  ./run_loops.sh
# Resumable: an instance with a finished .txt (|Aut| line or TIMEOUT) is skipped; delete the .txt to redo.
# Settings (environment, defaults in brackets):
#   SPECS     KIND:p,d,e,seed list, run in increasing size                         [see DEFAULT_SPECS below]
#   INST [./loop_instances]  OUT [./loop_results]  JOBS [2]  HEAP [24g]  XMS [2g]
#   TIMEOUT_S [43200 per chain run]  TRACES_TIMEOUT [3600; 0 = skip]  TRACES_HEAP [8g]
#   QUERY_MS [28800000, as class2net]  JAVA [java]  TMP_DIR [system temp]
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
seeds() { for s in 1 2 3; do echo "$1,$s"; done; }
# p = 2: orders 64, 128, 256, 512 (d,e = 4,2 / 4,3 / 5,3 / 6,3), group control + cubic + random cocycle, 3 seeds each.
# p = 3: order 81 (commutative Moufang, the only non-associative CML order 81) and 243 (group, cubic, two CML shapes).
DEFAULT_SPECS=$(for de in 4,2 4,3 5,3; do for k in grp cub rnd; do seeds "$k:2,$de"; done; done
                seeds cml:3,3,1; for k in grp:3,3,2 cub:3,3,2 cml:3,4,1 cml:3,3,2; do seeds "$k"; done
                for k in grp cub rnd; do seeds "$k:2,6,3"; done)
SPECS=${SPECS:-$DEFAULT_SPECS}
INST=${INST:-$HERE/loop_instances}; OUT=${OUT:-$HERE/loop_results}; JOBS=${JOBS:-2}; HEAP=${HEAP:-24g}; XMS=${XMS:-2g}
TIMEOUT_S=${TIMEOUT_S:-43200}; TRACES_TIMEOUT=${TRACES_TIMEOUT:-3600}; TRACES_HEAP=${TRACES_HEAP:-8g}
QUERY_MS=${QUERY_MS:-28800000}; JAVA=${JAVA:-java}; JAR=$HERE/dialysis-paper3.jar
[ -f "$JAR" ] || { echo "jar not found: $JAR"; exit 2; }
mkdir -p "$INST" "$OUT"
TMPBASE=${TMP_DIR:-${TMPDIR:-/tmp}}; mkdir -p "$TMPBASE" && TMPBASE=$(cd "$TMPBASE" && pwd) || exit 2
RUNTMP=$(mktemp -d "$TMPBASE/loops.XXXXXX") || exit 2
trap 'rm -rf "$RUNTMP"' EXIT; trap 'exit 130' INT TERM
JSIG=$(dirname "$(dirname "$(readlink -f "$(command -v "$JAVA")")")")/lib/server/libjsig.so; [ -f "$JSIG" ] || JSIG=""

echo "$(date +%T) generating -> $INST"
python3 -I "$HERE/gen_loop_stress.py" --net "$INST" $SPECS 2>&1 | tee -a "$OUT/generate.log"
[ "${PIPESTATUS[0]}" = 0 ] || { echo "generation failed (see generate.log)"; exit 1; }
NAMES=$(for sp in $SPECS; do k=${sp%%:*}; IFS=, read p d e s <<< "${sp#*:}"; echo "lpnet-$k-p$p-d$d-e$e-s$s"; done)
LIST=$(for f in $NAMES; do [ -f "$INST/$f" ] || { echo "missing instance $f" >&2; continue; }
         echo "$(head -1 "$INST/$f" | awk '{print $3}') $f"; done | sort -n -s | awk '{print $2}')
echo "$(date +%T) instances: $(echo $LIST | wc -w)"

run_one() {
  local name=$1 txt="$OUT/chain_$1.look.txt"
  if [ -s "$txt" ] && grep -q '|Aut| =\|TIMEOUT\|no exact depth' "$txt"; then echo "$(date +%T) skip $name (done)"; return; fi
  rm -f "$txt"; local jt; jt=$(mktemp -d "$RUNTMP/jvm.XXXXXX"); local t0=$(date +%s)
  echo "$(date +%T) START $name"
  # look mode exactly as the third paper's class-2 stage (scripts/xeon/stress/run_stress.sh MODES=look)
  env LD_PRELOAD=$JSIG SC_COLOUR=wl1 SC_MAXDEPTH=30 SC_NODE_INV=1 SC_FP_AFTER=8 SC_PRUNE=1 SC_TRACE=1 SC_PROGRESS=1 \
      SC_NO_TRACES=1 SC_FASTNODE=1 SC_QUERY_MS=$QUERY_MS SC_STABPRUNE=1 SC_LOOKAHEAD=1 SC_LOOK_FRAC=0.1 \
      SC_FILES="$INST/$name" OUT="$txt" \
    timeout "$TIMEOUT_S" "$JAVA" -Xms$XMS -Xmx$HEAP -XX:+UseG1GC -Ddialysis.tmpDir=$jt -jar "$JAR" chain > "$OUT/chain_$name.look.log" 2>&1
  local rc=$?; rm -rf "$jt"
  [ $rc -eq 124 ] && echo "   TIMEOUT after ${TIMEOUT_S}s" >> "$txt"
  echo "$(date +%T) END $name rc=$rc $(( $(date +%s) - t0 ))s $(grep -h '|Aut| =' "$txt" 2>/dev/null | tail -1)"
}
export -f run_one; export OUT INST RUNTMP JSIG JAVA HEAP XMS TIMEOUT_S JAR QUERY_MS
for name in $LIST; do echo "$name"; done | xargs -P "$JOBS" -L 1 bash -c 'run_one "$0"' | tee -a "$OUT/chain_campaign.log"

if [ "$TRACES_TIMEOUT" != 0 ]; then
  for name in $LIST; do
    grep -q ",$name," "$OUT/traces.csv" 2>/dev/null && continue
    jt=$(mktemp -d "$RUNTMP/jvm.XXXXXX"); echo "$(date +%T) Traces $name"
    env LD_PRELOAD=$JSIG TR_FILE="$INST/$name" TR_COLOUR=none OUT="$OUT/traces.csv" \
      timeout "$TRACES_TIMEOUT" "$JAVA" -Xms$XMS -Xmx$TRACES_HEAP -Ddialysis.tmpDir=$jt -jar "$JAR" oracle >> "$OUT/traces.log" 2>&1
    rc=$?; rm -rf "$jt"
    [ $rc -ne 0 ] && echo "loops,$name,,,none,,,,,$((TRACES_TIMEOUT * 1000)),$([ $rc -eq 124 ] && echo TIMEOUT || echo FAIL_$rc)" >> "$OUT/traces.csv"
  done
fi
python3 -I "$HERE/loop_tau.py" "$OUT" | tee "$OUT/loop_tau.txt"
echo "$(date +%T) done -> $OUT/loop_tau.txt"
