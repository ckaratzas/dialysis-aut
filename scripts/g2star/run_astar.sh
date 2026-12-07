#!/bin/bash
# One instance at the hand-over node of A* (G2* technical note, section "The record"): A*'s chain phase computed in the
# JVM from the Pi colouring with the root rule of the third paper (m1 roots), A*'s ambient rule (ball S_r(C) for the
# largest r <= 4 with (R), else the star S(C)), every giant met by a Luks step classified (genuine / split / loose)
# and, for loose non-split giants of degree >= 8, the local-certificate size t* (smallest sampled test-set size k >= 5
# with a non-full set; LUKS_GIANT_TSTAR_K caps k).
#
# Usage: scripts/g2star/run_astar.sh <instance file> <m1> [timeout_s]
#   m1 = floor((log2 n)^1.5), e.g. 41 for par-K4-m96 (n = 3943), 60 for parz-Z4-K4-m400 (n = 45207).
# Env: JAR (default build/libs/dialysis-paper3.jar), XM / MM (heap / scope cap, default 6g / 8G), OUT (default
#      ./g2star-out), DIALYSIS_PROFILE (unset = the released solver; "playbook" = the November-2026 steps, see README).
# Writes OUT/<name>.log; the lines that matter: ASTAR (the node), GIANTCLASS (one per giant), TSTAR (t*),
# GIANTCLASS SUMMARY, STARAUT ... |Aut| = (the order, every generator checked in the JVM).
set -u
inst=$1; m1=$2; to=${3:-14400}
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
JAR=${JAR:-$ROOT/build/libs/dialysis-paper3.jar}; XM=${XM:-6g}; MM=${MM:-8G}; OUT=${OUT:-$PWD/g2star-out}
mkdir -p "$OUT/jt"; name=$(basename "$inst"); echo "$(readlink -f "$inst")" > "$OUT/$name.list"
WRAP=(); systemd-run --user --scope -q true 2>/dev/null && WRAP=(systemd-run --user --scope -q -p MemoryMax=$MM -p MemorySwapMax=0)
env INSTANCES_FILE="$OUT/$name.list" LUKS_PIECE_S=$to SERIES_AUTPRUNE=1 SERIES_TCGROUP=1 SERIES_GENAUT=1 \
    LUKS_GIANT_CLASS=1 LUKS_GIANT_TSTAR=1 LUKS_GIANT_TSTAR_CTRL=1 LUKS_GIANT_TSTAR_MAX=${LUKS_GIANT_TSTAR_MAX:-400} LUKS_GIANT_M1=$m1 \
    STAR_BALL=1 STAR_AMBIENT=${STAR_AMBIENT:-ours} STAR_TRACES=0 STAR_IGNORE_MAJORITY=1 \
    STAR_COLOUR=pi STAR_ASTAR_ROOTS=1 STAR_ASTAR_RULE=paper3 \
    "${WRAP[@]}" timeout -k 60 "$to" java -Xmx$XM -Ddialysis.tmpDir="$OUT/jt" -jar "$JAR" run \
    dialysis.campaign.SeriesCampaign luksStarAut > "$OUT/$name.log" 2>&1 < /dev/null
echo "rc=$? $(grep -h -m1 'GIANTCLASS SUMMARY' "$OUT/$name.log" | cut -c1-200)"
grep -h "^STARAUT $name |Aut| = \|^STARAUT $name FAILED\|^STARAUT $name clause 1" "$OUT/$name.log" | sed 's/[0-9]\{40,\}/<big>/g' | cut -c1-200
