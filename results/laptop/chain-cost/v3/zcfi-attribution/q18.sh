#!/bin/bash
# q18: (D) route (paper-4 luksFullAut, v2 flags) on the Z4 twisted unions b=20,40,80,160 with TODAY's build, so chain vs (D) is same-build.
# v2 values (older build): 7 / 73 / 1315 s. One JVM at a time, capped 3800M, no swap, -Xmx3g.
R=$WORK/attr
Z=$WORK/zcfi/inst
until grep -q Q17DONE $R/q17.log 2>/dev/null; do sleep 60; done
cd $REPO
CP=build/classes/kotlin/main:build/classes/java/main:build/classes/kotlin/test:build/resources/main:build/libs/graph-dialysis-1.0-all.jar
mkdir -p $R/jt
for b in 20 40 80 160; do
  i=gcfi-Z4-rc$b-1-U-tw; f=$Z/$i; [ $b = 160 ] && f=$R/inst160/$i; echo $f > $R/list.d$b
  to=$([ $b = 160 ] && echo 28800 || echo 7200); s=$(date +%s)
  env LD_PRELOAD=/usr/lib/jvm/java-17-openjdk-amd64/lib/libjsig.so INSTANCES_FILE=$R/list.d$b LUKS_PIECE_S=$to SERIES_AUTPRUNE=1 SERIES_TCGROUP=1 SERIES_GENAUT=1 \
    systemd-run --user --scope -q -p MemoryMax=3800M -p MemorySwapMax=0 timeout $to java -Xmx3g -Ddialysis.tmpDir=$R/jt -cp $CP Paper3Main run dialysis.campaign.SeriesCampaign luksFullAut > $R/$i.D.log 2>&1
  echo "D $i rc=$? $(( $(date +%s)-s ))s | $(grep -h 'LUKSAUT.*Aut(G)| = ' $R/$i.D.log | tail -1 | grep -oE '\|Aut\(G\)\| = [0-9]+|[0-9.]+s$' | tr '\n' ' ')"
done
echo Q18DONE
