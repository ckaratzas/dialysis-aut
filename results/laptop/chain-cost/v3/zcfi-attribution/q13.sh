#!/bin/bash
# q13: attribution for the third paper, Version 3 -- why does the chain now finish the Z4/Z8 twisted unions that v2 reported unfinished?
# Inputs: v2's exact files ($WORK/zcfi/inst, union seed 7). One JVM at a time, every JVM memory-capped.
SP=$WORK/split
A=$WORK/attr
Z=$WORK/zcfi/inst
W=$WORK/v2code
until grep -q Q12DONE $SP/q12.log 2>/dev/null; do sleep 30; done
cd $REPO
JAVA=java
CUR=build/classes/kotlin/main:build/classes/java/main:build/classes/kotlin/test:build/resources/main:build/libs/graph-dialysis-1.0-all.jar
OLD=$W/build/classes/kotlin/test:$W/build/classes/kotlin/main:build/resources/main:build/libs/graph-dialysis-1.0-all.jar
TODAY="SC_COLOUR=wl1 SC_MAXDEPTH=30 SC_NODE_INV=1 SC_FP_AFTER=8 SC_PRUNE=1 SC_FASTNODE=1 SC_STABPRUNE=1 SC_LOOKAHEAD=1 SC_LOOK_FRAC=0.1 SC_QUERY_MS=28800000 SC_TRACEREF=1 SC_RELREC=0 SC_RELCAND=0"
V2="SC_ENFORCE_B2=1 SC_THREADS=4 SC_MAXDEPTH=32"
res() { f=$1; a=$(grep -o '|Aut| = [^ ]*' $f.txt 2>/dev/null | tail -1); t=$(grep -o 'ours [0-9.]*s' $f.txt 2>/dev/null | tail -1)
  tau=$(grep -o 'maxCandNodes=\[[^]]*' $f.txt 2>/dev/null | tail -1 | sed 's/maxCandNodes=\[//' | tr ',' '\n' | sort -n | tail -1 | tr -d ' ')
  echo "${a:-no result} ${t} tau=${tau:--}"; }
# run <tag> <instance> <old|cur> <timeout> <memmax> <xmx> <env...>
run() { tag=$1; i=$2; code=$3; to=$4; mm=$5; xm=$6; shift 6; o=$A/$i.$tag; s=$(date +%s)
  if [ $code = old ]; then cp=$OLD; main="run dialysis.experimental.PieceProfileTest stabiliserChain"; else cp=$CUR; main=chain; fi
  env SC_TRACE=1 SC_PROGRESS=1 SC_NO_TRACES=1 "$@" SC_FILES=$Z/$i OUT=$o.txt systemd-run --user --scope -q -p MemoryMax=$mm -p MemorySwapMax=0 \
    timeout $to $JAVA -Xmx$xm -Ddialysis.tmpDir=$A/jt -cp $cp Paper3Main $main > $o.log 2>&1
  echo "$tag $i rc=$? $(( $(date +%s)-s ))s | $(res $o)"; }
for i in gcfi-Z4-rc20-1-U-tw gcfi-Z8-rc10-1-U-tw; do
  run v2old $i old 1800 1900M 1300m $V2
  run v2cur $i cur 1800 1900M 1300m $V2
  run today $i cur 1800 3800M 3g $TODAY
done
# one flag off at a time, from today's recipe (Z4 only)
off() { echo "$TODAY" | tr ' ' '\n' | grep -v -E "^($1)=" | tr '\n' ' '; }
i=gcfi-Z4-rc20-1-U-tw
for f in SC_TRACEREF "SC_RELREC|SC_RELCAND" SC_FASTNODE SC_STABPRUNE "SC_LOOKAHEAD|SC_LOOK_FRAC" SC_NODE_INV SC_PRUNE SC_FP_AFTER SC_COLOUR; do
  run "no_$(echo $f | cut -d'|' -f1)" $i cur 1800 3800M 3g $(off "$f")
done
echo ATTRDONE
# growth (E2): today's recipe on the larger twisted unions, 1 h each
for i in gcfi-Z4-rc40-1-U-tw gcfi-Z8-rc20-1-U-tw gcfi-Z4-rc80-1-U-tw gcfi-Z8-rc40-1-U-tw; do run today $i cur 3600 3800M 3g $TODAY; done
echo Q13DONE
