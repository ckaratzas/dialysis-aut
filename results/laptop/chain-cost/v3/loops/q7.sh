#!/bin/bash
SP=$WORK/split
D=$WORK/cmlinst
R=$SP/run.sh; export TO=7200
until grep -q Q6DONE $SP/q6.log; do sleep 30; done
F="SC_TRACEREF=1 SC_RELREC=0 SC_RELCAND=0 SC_SAT_DESCENT=1"
ALL="grp-p2-d4-e2-s1 grp-p2-d4-e3-s1 grp-p2-d4-e3-s2 grp-p2-d4-e3-s3 cub-p2-d4-e2-s1 cub-p2-d4-e2-s2 cub-p2-d4-e3-s1 cub-p2-d4-e3-s2 cub-p2-d4-e3-s3 rnd-p2-d4-e2-s1 rnd-p2-d4-e3-s1 rnd-p2-d4-e3-s2 rnd-p2-d4-e3-s3 cml-p3-d4-e1-s1 cml-p3-d4-e1-s2 cml-p3-d4-e1-s3 cml-p3-d3-e2-s1 cml-p3-d3-e2-s2 cml-p3-d3-e2-s3 cub-p2-d5-e3-s1 rnd-p2-d5-e3-s1"
# both recipes on every instance (skip ones already done)
for i in $ALL; do
  [ -s $SP/lpnet-$i.g2ds.txt ] || $R lpnet-$i g2ds $F SC_ROOT=gen2
  [ -s $SP/lpnet-$i.ds.txt ] || $R lpnet-$i ds $F
done
# single-core check of the gen2 recipe
for i in cml-p3-d4-e1-s1 cub-p2-d4-e3-s1 rnd-p2-d4-e3-s1 grp-p2-d4-e3-s1; do $R lpnet-$i g2ds1c $F SC_ROOT=gen2 JAVA_TOOL_OPTIONS=-XX:ActiveProcessorCount=1; $R lpnet-$i ds1c $F JAVA_TOOL_OPTIONS=-XX:ActiveProcessorCount=1; done
# Traces on the laptop, same instances
for i in $ALL; do
  [ -f $D/lpnet-$i.dre ] || continue
  s=$(date +%s.%N); out=$(timeout 7200 dreadnaut < $D/lpnet-$i.dre 2>&1 | grep -E "grpsize|cpu time" | tr '\n' ' '); e=$(echo "$(date +%s.%N) - $s" | bc)
  echo "TRACES lpnet-$i wall=$e $out" >> $SP/traces_laptop.txt
done
echo Q7DONE
