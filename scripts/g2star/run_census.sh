#!/bin/bash
# Per-giant census of the practical solver on the attack instances (G2* technical note, table "Giants on the solved
# attack instances"): the star route at A*'s node with the November-2026 steps (DIALYSIS_PROFILE=playbook: block-system
# rule, full-wreath and abelian kernels, GF(2) / function / component batches, symbolic giants, column split) and one
# GIANTLOG line per giant quotient met, with the step that handled it. No Traces in the run (STAR_AMBIENT=ours).
#
# Usage: scripts/g2star/run_census.sh <instance file> [timeout_s]
#   smoke test: pcon-K4-m40 (python3 scripts/g2star/gen_pair_connectors.py <dir> K4:40) must give
#   |Aut| = 154742504910672534362390528 (= 2^87).
# Env: JAR, XM / MM (default 6g / 8G), OUT (default ./census-out).
set -u
inst=$1; to=${2:-7200}
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
JAR=${JAR:-$ROOT/build/libs/dialysis-paper3.jar}; XM=${XM:-6g}; MM=${MM:-8G}; OUT=${OUT:-$PWD/census-out}
mkdir -p "$OUT/jt"; name=$(basename "$inst"); echo "$(readlink -f "$inst")" > "$OUT/$name.list"
WRAP=(); systemd-run --user --scope -q true 2>/dev/null && WRAP=(systemd-run --user --scope -q -p MemoryMax=$MM -p MemorySwapMax=0)
env DIALYSIS_PROFILE=playbook LUKS_GIANT_LOG=1 INSTANCES_FILE="$OUT/$name.list" LUKS_PIECE_S=$to \
    SERIES_AUTPRUNE=0 SERIES_TCGROUP=0 SERIES_GENAUT=0 LUKS_GIANT_CLASS=0 \
    LUKS_BLOCK_RULE=nongiant STAR_BALL=1 LUKS_RECURSE=1 STAR_GENUINE=skip \
    STAR_AMBIENT=ours STAR_TRACES=0 STAR_IGNORE_MAJORITY=1 STAR_COLOUR=uniform STAR_ASTAR_ROOTS=1 STAR_ASTAR_RULE=paper3 \
    "${WRAP[@]}" timeout -k 60 "$to" java -Xmx$XM -Ddialysis.tmpDir="$OUT/jt" -jar "$JAR" run \
    dialysis.campaign.SeriesCampaign luksStarAut > "$OUT/$name.log" 2>&1 < /dev/null
echo "rc=$?"
grep -h "^STARAUT $name GIANTS\|^STARAUT $name |Aut| = \|^STARAUT $name FAILED" "$OUT/$name.log" | sed 's/[0-9]\{40,\}/<big>/g' | cut -c1-200
grep -h "^GIANTLOG" "$OUT/$name.log" | awk '{print $2}' | sort | uniq -c
