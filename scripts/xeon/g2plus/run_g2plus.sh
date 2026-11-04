#!/bin/bash
# Paper 5, Section 6 (G2+ evidence), Xeon side. Two stages, resumable, smallest instances first.
#
#   families : the chain ("chain" = ChainCampaign.stabiliserChain, the same call as the laptop run bits4) on every
#              instance of graphs/{chh,pg,pp,sts,latin-sw}, SC_MAXDEPTH=32, Traces inline as the oracle (agree=).
#              One log per instance: $OUT/families/<name>.log (BITS, INVOCATIONS, refuted-candidate cut depths).
#   class2   : random class-2 group tables, orders 32..256, 3 seeds each, + 2 symmetric controls, look mode as in
#              paper 4 (run_stress.sh), then Traces. Results in $OUT/class2/.
#
# Usage (inside tmux):  TMP_DIR=./tmp ./run_g2plus.sh            # both stages
#                       STAGES=families ./run_g2plus.sh           # one stage
# Settings: STAGES ["families class2"], JOBS [1] and HEAP [4500m] (families stage), C2_HEAP [4500m] (class2: always 1 job), XMS [1g], TIMEOUT_S [14400 per instance],
#           FAMILIES ["chh pg pp sts latin-sw"], JAVA [java], OUT [./g2plus_results]
# Memory: the Xeon limit is 6 GB per process; HEAP=4500m leaves room for native memory (Traces runs inside the JVM).
# Chain settings (families stage), as in paper 4's pp campaign (dialysis-aut/scripts/xeon/README.md, row 34):
#   SC_PRUNE [0]    automorphism pruning in the tuple search (one image per orbit of the known generators fixing the image
#                   prefix; sound, deterministic). Off by default: paper 5 defines G2+ for the chain without pruning.
#   PRUNE_ONLY ["pp-27-6 pp-27-7 pp-27-8 pp-27-9"]  instances that get SC_PRUNE=1 anyway: the four planes that ran with
#                   pruning in the paper's run (without it pp-27-6 does not finish in 2 h; 982 s with it). The paper's
#                   other instances ran without pruning. PRUNE_ONLY="" with SC_PRUNE=1 prunes everything.
#   SC_THREADS [12] threads for the relative plane invariants (planes only; same k*, tau and dead heights in an exact run;
#                   the first batch of order-25 planes in the paper's run was single-threaded, see paper 5, Remark on the
#                   implementation).
set -u
SC_PRUNE=${SC_PRUNE:-0}; SC_THREADS=${SC_THREADS:-12}; PRUNE_ONLY=${PRUNE_ONLY-"pp-27-6 pp-27-7 pp-27-8 pp-27-9"}
HERE=$(cd "$(dirname "$0")" && pwd)
STAGES=${STAGES:-families class2}; JOBS=${JOBS:-1}; HEAP=${HEAP:-4500m}; XMS=${XMS:-1g}; TIMEOUT_S=${TIMEOUT_S:-14400}
FAMILIES=${FAMILIES:-chh pg pp sts latin-sw}; JAVA=${JAVA:-java}; OUT=${OUT:-$HERE/g2plus_results}; JAR=$HERE/dialysis-paper3.jar
[ -f "$JAR" ] || { echo "jar not found: $JAR"; exit 2; }
( cd "$HERE" && sha256sum -c jar.sha256 ) || { echo "jar checksum mismatch"; exit 2; }
mkdir -p "$OUT/families"
TMPBASE=${TMP_DIR:-${TMPDIR:-/tmp}}; mkdir -p "$TMPBASE" && TMPBASE=$(cd "$TMPBASE" && pwd) || exit 2
RUNTMP=$(mktemp -d "$TMPBASE/g2plus.XXXXXX") || exit 2
trap 'rm -rf "$RUNTMP"' EXIT; trap 'exit 130' INT TERM
JAVA_HOME_GUESS=$(dirname "$(dirname "$(readlink -f "$(command -v "$JAVA")")")")
JSIG=$JAVA_HOME_GUESS/lib/server/libjsig.so; [ -f "$JSIG" ] || JSIG=""

fam_one() {   # $1 = family/instance (relative to $HERE/graphs)
  local inst=$1 name; name=$(basename "$1"); local log="$OUT/families/$name.log"
  if [ -s "$log" ] && grep -q 'BITS n=\|no exact depth\|TIMEOUT' "$log"; then echo "$(date +%T) skip $name"; return; fi
  local jt; jt=$(mktemp -d "$RUNTMP/jvm.XXXXXX"); local t0; t0=$(date +%s)
  local prune=$SC_PRUNE; case " $PRUNE_ONLY " in *" $name "*) prune=1 ;; esac
  env LD_PRELOAD=$JSIG SC_PRUNE=$prune SC_THREADS=$SC_THREADS SC_FILES="$HERE/graphs/$inst" SC_MAXDEPTH=32 OUT="$OUT/families/$name.txt" \
    timeout "$TIMEOUT_S" "$JAVA" -Xms$XMS -Xmx$HEAP -XX:+UseG1GC -Ddialysis.tmpDir=$jt -jar "$JAR" chain > "$log" 2>&1
  local rc=$?; rm -rf "$jt"
  [ $rc -eq 124 ] && echo "TIMEOUT after ${TIMEOUT_S}s" >> "$log"
  echo "$(date +%T) $name rc=$rc $(( $(date +%s) - t0 ))s $(grep -ho 'agree=[a-z]*' "$log" | tail -1) $(grep -h 'BITS' "$log" | tail -1 | cut -c1-160)"
}
export -f fam_one; export OUT HERE RUNTMP JSIG JAVA HEAP XMS TIMEOUT_S JAR SC_PRUNE SC_THREADS PRUNE_ONLY

for st in $STAGES; do case $st in
families)
  echo "$(date +%T) stage families: $FAMILIES"
  # smallest first: sort by vertex count from the DIMACS header ('p edge n m')
  for fam in $FAMILIES; do for f in "$HERE/graphs/$fam"/*; do
      echo "$(head -1 "$f" | awk '{print $3}') $fam/$(basename "$f")"; done; done | sort -n | awk '{print $2}' |
    xargs -P "$JOBS" -I{} bash -c 'fam_one "$1"' _ {} | tee -a "$OUT/families_campaign.log" ;;
class2)
  echo "$(date +%T) stage class2"
  SPECS="2,3,2,1 2,3,2,2 2,3,2,3 2,4,2,1 2,4,2,2 2,4,2,3 2,4,3,1 2,4,3,2 2,4,3,3 3,3,2,1 3,3,2,2 3,3,2,3 2,5,3,1 2,5,3,2 2,5,3,3 ctl:3,4,1,0 ctl:2,6,2,0" \
  MODES=look QUERY_MS=${QUERY_MS:-28800000} OUT="$OUT/class2" INST="$HERE/stress_instances" JOBS=1 HEAP=${C2_HEAP:-4500m} XMS=$XMS \
  TRACES_HEAP=${TRACES_HEAP:-3g} JAR="$JAR" "$HERE/run_stress.sh" ;;
*) echo "unknown stage $st" ;;
esac; done

{ echo "# families: one line per instance (agree = Traces oracle; BITS = paper 5 fields)"
  for f in "$OUT"/families/*.log; do n=$(basename "$f" .log)
    echo "$n $(grep -ho 'agree=[a-z]*' "$f" | tail -1) $(grep -h 'INVOCATIONS' "$f" | tail -1) $(grep -h 'BITS' "$f" | tail -1) $(grep -ho 'cut depth {[^}]*}' "$f" | tr '\n' ' ') $(grep -h TIMEOUT "$f" | tail -1)"; done
} > "$OUT/families_summary.txt"
echo "$(date +%T) done -> $OUT/families_summary.txt, $OUT/class2/summary.txt"
