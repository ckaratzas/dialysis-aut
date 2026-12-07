#!/bin/bash
# Regression part 2 (2026-12-07): chain forced on every instance; (D) and star routes on 10 instances; positive checks
# of the new steps (branch, DIALYSIS_PROFILE=playbook, census flags) on pcon-K4-m40 (|Aut| = 2^87) and par-K4-m96.
cd ~/claude/daut/reg; mkdir -p c2 r2
one_chain() { v=$1; f=$2; J=~/claude/daut/$v/build/libs/dialysis-paper3.jar; n=$(basename $f)
  env SC_NO_TRACES=1 SC_COMPLEMENT=0 SC_AFFINE=1 SC_PRUNE=0 SC_THREADS=1 SC_MAXDEPTH=32 SC_FILES=$f OUT=c2/${v}_$n.txt \
    systemd-run --user --scope -q -p MemoryMax=5G timeout 1800 java -Xmx3g -jar $J run dialysis.campaign.ChainCampaign stabiliserChain > c2/${v}_$n.log 2>&1; }
export -f one_chain
for v in main branch; do for f in $(find $PWD/graphs -type f); do echo "$v $f"; done; done | xargs -P 8 -L 1 bash -c 'one_chain "$0" "$1"'
ls $PWD/aut-work/gcfi-* $PWD/graphs/chh/* $PWD/graphs/cfi-rigid-r2/* $PWD/graphs/grid/* > list_r2.txt
for v in main branch; do J=~/claude/daut/$v/build/libs/dialysis-paper3.jar
  for m in luksFullAut luksStarAut; do
    INSTANCES_FILE=$PWD/list_r2.txt SERIES_AUTPRUNE=1 SERIES_TCGROUP=1 SERIES_GENAUT=1 LUKS_PIECE_S=600 \
      systemd-run --user --scope -q -p MemoryMax=6G timeout 3600 java -Xmx4g -jar $J run dialysis.campaign.SeriesCampaign $m > r2/${v}_$m.txt 2>&1 &
  done; done; wait
# positive checks: the new steps, as in the census (scripts/xeon/playbook/run.sh flags)
cd pos; cp ~/claude/daut/branch/build/libs/dialysis-paper3.jar .
for i in pcon-K4-m40 par-K4-m96-a48-k2-cc-q-alt; do
  env DIALYSIS_PROFILE=playbook LUKS_GIANT_LOG=1 STAR_MERGE=1 STAR_MERGE_ORDER=size LGC=0 SAP=0 STC=0 SGA=0 LUKS_BLOCK_RULE=nongiant STAR_BALL=1 LUKS_RECURSE=1 \
    STAR_GENUINE=skip STAR_AMBIENT=ours STAR_COLOUR=uniform STAR_ASTAR_ROOTS=1 STAR_ASTAR_RULE=paper3 TSTAR=0 XM=6g MM=8G ./run_job.sh pb $i 7200 41 - &
done; wait
cd ..; touch done2
