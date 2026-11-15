#!/bin/bash
# q15: (a) is SC_PRUNE sufficient? v2 config + SC_PRUNE=1 on Z4 (cur and old code); (b) Z4 rc80 with depth cap 80
source $WORK/attr/common.sh
cd $REPO
i=gcfi-Z4-rc20-1-U-tw
run v2cur_prune $i cur 1800 1900M 1300m $V2 SC_PRUNE=1
run v2old_prune $i old 1800 1900M 1300m $V2 SC_PRUNE=1
run v2cur_prune_bigmem $i cur 1800 3800M 3g $V2 SC_PRUNE=1
run today_d80 gcfi-Z4-rc80-1-U-tw cur 3600 3800M 3g $TODAY SC_MAXDEPTH=80
echo Q15DONE
