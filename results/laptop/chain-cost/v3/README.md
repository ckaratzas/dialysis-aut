# Third paper, Version 3: laptop runs

Run records behind the tables that are new in Version 3 of the third paper (*Counting the work of a stabiliser chain
...*, doi:10.5281/zenodo.23942798). All runs: one laptop, one JVM at a time, every JVM in a memory-capped systemd scope.
The run scripts are kept as they were run, with the working folder replaced by `$WORK` and the development checkout by
`$REPO`; they call the development build by class path. The public jar gives the same counters (see "Reproducing").

| folder | paper | content |
|---|---|---|
| `zcfi-attribution/` | Section "With generator pruning" and its table (CFI over Z4, Z8, twisted unions); the rescue table's "chain, pruning" column | `q13.sh`: Version 2 code vs current code with Version 2's settings, the current recipe, then one switch off at a time (Z4, b = 20); `q15.sh`: Version 2's settings plus `SC_PRUNE=1` only; `q17.sh`: Z4, b = 160; `q18.sh`: the (D) route on the same unions, same build. `*.txt` = chain output (`BITS` line, `\|Aut\|`), `*.log.tail` = end of the JVM log, `q*.log` = one line per run |
| `loops/` | Section "Beyond groups: class-2 loops", Table tab:loops (columns "default" and "two-step") | `*.ds.txt` default root rule, `*.g2ds.txt` two-step rule (`SC_ROOT=gen2`); `run.sh` (one run), `q7.sh` (the queue) |
| `moorhouse/` | Appendix, check (4): the quadrangle census against Moorhouse's tables of the planes of orders 16 and 25 | `planes25_subplanes_raw.txt` (the order-25 table as read on 2026-11-15), `compare.py` |

The Xeon column of Table tab:loops (the default rule without the two changes, cml at order 243) is in
`results/loop_results/`; the runner is `scripts/xeon/loops/run_loops.sh`.

## Inputs

- CFI unions: `scripts/paper4/gen_group_cfi.py OUT Z4:rcB-1 Z4:rcB-1:tw` (also `Z8`), then
  `scripts/chain-cost/zcfi/union.py OUT/gcfi-Z4-rcB-1 OUT/gcfi-Z4-rcB-1-tw OUT/gcfi-Z4-rcB-1-U-tw 7` (the second graph
  randomly relabelled, seed 7; `-U-iso`: the graph with itself). Checked: this regenerates the run inputs byte for byte
  (Z4 b = 20, Z8 b = 10).
- Loops: `scripts/xeon/stress/gen_loop_stress.py --net OUT KIND:p,d,e,seed` (e.g. `cub:2,4,2,1`; file
  `lpnet-cub-p2-d4-e2-s1`).

## Reproducing with the public jar

```
JAR=build/libs/dialysis-paper3.jar
# CFI unions, the recipe of the pruning table (add SC_MAXDEPTH=80 / 160 for b = 80 / 160):
TODAY="SC_COLOUR=wl1 SC_MAXDEPTH=30 SC_NODE_INV=1 SC_FP_AFTER=8 SC_PRUNE=1 SC_FASTNODE=1 SC_STABPRUNE=1 SC_LOOKAHEAD=1
       SC_LOOK_FRAC=0.1 SC_QUERY_MS=28800000 SC_TRACEREF=1 SC_RELREC=0 SC_RELCAND=0"
# loops, Table tab:loops: TODAY plus SC_SAT_DESCENT=1 (no level solve before the discrete depth; no SAT solver is
# involved, the name is historical), and SC_ROOT=gen2 for the two-step column
env $TODAY SC_SAT_DESCENT=1 SC_ROOT=gen2 SC_FILES=lpnet-cub-p2-d4-e2-s1 OUT=out.txt \
  systemd-run --user --scope -q -p MemoryMax=3800M -p MemorySwapMax=0 java -Xmx3g -jar $JAR chain
```

Checked on 2026-11-16 with the public jar: Z4 b = 20 (twisted union) and three loop runs (grp and cub of order 64, two-step
rule; cub of order 64, default rule) give the same `BITS` counters as the records here (k*, dead heights, maxCandNodes,
so tau = 70, 805, 418, 2,956) and the same |Aut|.

Switches added to the public code for these runs (all default off; with none set the chain is unchanged):
`SC_TRACEREF=1` (with `SC_FASTNODE=1`: node test by ordered-partition refinement with a trace, `chain/OrdRefiner.kt`),
`SC_SAT_DESCENT=1` (above), `SC_ROOT=gen2` (two-step root rule, `genRoot` in `chain/ChainSupport.kt`).

## Moorhouse check

```
python3 -I results/laptop/chain-cost/v3/moorhouse/compare.py     # from the repository root
order 16: 22 planes, equal: True
order 25: 193 planes, equal: True
```
