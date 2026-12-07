#!/bin/bash
# Regression main vs branch (2026-12-07): the paper pipeline (run_family.sh, stages 1+2) on 2 small instances per family,
# plus the extension's (D) route and star route; identical settings, no DIALYSIS_PROFILE.
cd ~/claude/daut/reg
FAMS=$(ls graphs)
for v in main branch; do
  J=~/claude/daut/$v/build/libs/dialysis-paper3.jar
  for f in $FAMS; do
    env JAR=$J GRAPHS=$PWD/graphs OUT=$PWD/out_$v TMP_DIR=$PWD/tmp_$v SERIES_HEAP=4g SERIES_DEADLINE=120 CHAIN_JOBS=4 CHAIN_TIMEOUT=900 \
      ./run_family.sh $f > log_${v}_$f.txt 2>&1
  done
  ls $PWD/aut-work/gcfi-* > list_d.txt
  INSTANCES_FILE=$PWD/list_d.txt SERIES_AUTPRUNE=1 SERIES_TCGROUP=1 SERIES_GENAUT=1 LUKS_PIECE_S=600 \
    systemd-run --user --scope -q -p MemoryMax=6G timeout 1800 java -Xmx4g -jar $J run dialysis.campaign.SeriesCampaign luksFullAut > d_$v.txt 2>&1
  ls $PWD/aut-work/gcfi-* $PWD/graphs/chh/* $PWD/graphs/cfi-rigid-r2/* > list_s.txt
  INSTANCES_FILE=$PWD/list_s.txt LUKS_PIECE_S=600 SERIES_AUTPRUNE=1 SERIES_TCGROUP=1 SERIES_GENAUT=1 \
    systemd-run --user --scope -q -p MemoryMax=6G timeout 1800 java -Xmx4g -jar $J run dialysis.campaign.SeriesCampaign luksStarAut > s_$v.txt 2>&1
done
touch done
