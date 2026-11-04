# Paper 5: G2+ evidence run (Xeon)

Goal: the per-family table of Section 6 of paper 5 (σ over all series solves, log₂τ, β/L, invocations, refutation
levels, refutation depth, undecided queries, χ-check failures), on complete families and on the larger instances the
laptop cannot hold. Xeon numbers are reported separately from laptop numbers (same-machine comparisons only).

The jar is built from the code of 2026-10-31: explicit χ check on every accepted map, "unknown" plane invariant never
prunes, BITS line with `seriesAll`, `invocations`, `unresolved`, `chiFail`, `refLevels`, `refClassBits`, and (second build, 2026-10-31) `deadMax`, `deadNodes` (Condition R_t: height of every dead search node, also inside positive searches), `groupWorkK`, `maxQueryWork` (Condition B: work units of the level solve and of the largest two-sided query); `DEAD heights` line per level.

Planes, root rule (2026-10-31): the default stays the greedy rule of the first run. `SC_GENFRAME=1` enables the
generating-frame rule (paper 5, rem:genframe; lookahead cap `SC_GENFRAME_CAP`, default 1e3 closures per root); it is
slower on planes and is not part of the Xeon run. BITS adds `genFrameSwaps`, `genFrameCapHits`, `genFrameMaxUsed`
(0 under the default).

Chain settings. In the paper's run (2026-11-01/02) the families stage passed `SC_THREADS=12` from its second batch on and
`SC_PRUNE=1` only in its last batch (the logs record neither; from the run notes and the batch order): four planes of order 27 (`pp-27-6` to `pp-27-9`) ran with pruning, every other instance without (without
pruning pp-27-6 ran > 2 h on the Xeon; paper 4: 982 s with it), and the first batch of order-25 planes ran single-threaded
(pp-25-104, -106, -110 were rerun with 12 threads; pp-25-108 was not, see paper 5). The script's defaults now reproduce
that configuration: `SC_PRUNE=0`, `PRUNE_ONLY="pp-27-6 pp-27-7 pp-27-8 pp-27-9"`, `SC_THREADS=12`. Pruning lowers tau
(never raises it) and leaves the dead heights unchanged.
