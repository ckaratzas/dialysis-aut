#!/bin/bash
# usage: run.sh instance tag [extra env assignments...]
cd $REPO
i=$1; tag=$2; shift 2
CP=build/classes/kotlin/main:build/classes/java/main:build/classes/kotlin/test:build/resources/main:build/libs/graph-dialysis-1.0-all.jar
env "$@" SC_COLOUR=wl1 SC_MAXDEPTH=30 SC_NODE_INV=1 SC_FP_AFTER=8 SC_PRUNE=1 SC_TRACE=1 SC_PROGRESS=1 SC_NO_TRACES=1 SC_FASTNODE=1 SC_QUERY_MS=28800000 SC_STABPRUNE=1 SC_LOOKAHEAD=1 SC_LOOK_FRAC=0.1   SC_FILES=$WORK/cmlinst/$i OUT=$WORK/split/$i.$tag.txt   systemd-run --user --scope -q -p MemoryMax=3800M timeout ${TO:-14400} java -Xms1g -Xmx3g -XX:+UseG1GC -Ddialysis.tmpDir=$WORK/jvmtmp -cp $CP Paper3Main chain > $WORK/split/$i.$tag.log 2>&1
echo "DONE $i $tag rc=$?"
