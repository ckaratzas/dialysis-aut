#!/bin/bash
# q17: growth point Z4 b=160 (twisted union, union.py seed 7, gen_group_cfi seed 1 -- recipe reproduces rc80 byte-identically). Today's recipe, depth cap 160, 6 h.
source $WORK/attr/common.sh
Z=$WORK/attr/inst160
until grep -q Q16DONE $WORK/rank/q16.log 2>/dev/null; do sleep 60; done
cd $REPO
run today_d160 gcfi-Z4-rc160-1-U-tw cur 21600 3800M 3g $TODAY SC_MAXDEPTH=160
echo Q17DONE
