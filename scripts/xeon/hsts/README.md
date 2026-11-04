# Paper 5: hidden-STS covers (Xeon)

Covers of the Johnson graph J(m,2) over S3 whose voltages come from a hidden Steiner triple system (paper 4 diagnostic
family; generator `scripts/paper4/gen_voltage_cover.py OUT m S3 sts13|stsrand SEED`). Refinement sees one class,
so the ambient group has a non-genuine giant Sym(m) at the start: the only family we have that tests G2 (paper 4) and
condition (iii) of paper 5's sec:rescue. Question: do the roots / tuple searches needed by the chain stay bounded as m
grows (m = 13, 19, 25, 31, 37, 43; n = 468 .. 5418)?

Laptop (2026-11-01): m = 13 agree, k* = 1, no tuple search (32 s). m = 19: PI colouring OOM at 1.3 GB heap; with
SC_COLOUR=wl1 level 0 is one class of n vertices (orbit 6), refuted one query each (~4 s) -> too slow. Hence the Xeon,
with PI and HEAP=4500m.

Run (after or alongside nothing else heavy; one JVM, <= 6 GB): copy this folder, then
    JAR=/path/to/g2plus/dialysis-paper3.jar ./run_hsts.sh
Uses the jar of the g2plus run (chain defaults unchanged since; the 2026-11-01 options are opt-in and not needed).
Output: hsts_results/<name>.log (BITS line, PROGRESS lines) and hsts_results/campaign.log.

2026-11-03: the chain runs with SC_NO_TRACES=1 and SC_PRUNE=1 (as the families stage); uncoloured Traces then runs
separately on every instance (jar `oracle`, TRACES_TIMEOUT [14400] per instance, TRACES_HEAP [3g]) -> hsts_results/traces.csv,
traces.log. TRACES_TIMEOUT=0 skips it.

2026-11-03 (2): m = 19 died on the Xeon with OutOfMemoryError at HEAP=4500m in PI Phase 2 on sd(G) (18,468 vertices;
one cell of 17,442 edge vertices, each holding a serialized key of ~0.4 MB in precomputedKeys, ~7 GB). New opt-in
PI_HASH_KEYS=1 (InitialPhase.kt): Phase 2 keeps the SHA-256 of each key (sound: the colouring stays Aut-invariant;
but not always the default colouring, since the order of the keys names the new colours: mz-18 gives 74 classes instead
of 90; on hidden-STS m = 13 the run is the same, and from m = 19 on the classes are the orbits). Default on in run_hsts.sh; needs the jar in this folder (2026-11-03 build, src/main
otherwise unchanged since the g2plus jar). Laptop check: m = 13 identical with and without (2 classes, k* = 1,
|Aut| = 2,847,312); m = 19 at -Xmx1300m: 171 classes, k* = 1, |Aut| = 48, 105 s.

2026-11-03 (3): m = 31, 37, 43 died with "No space left on device": PI's DecompositionStore writes ~12 n bytes per vertex
of sd(G) (~22 GB at m = 25, ~84 GB at m = 31, ~600 GB at m = 43). New opt-in PI_NO_STORE=1 (InitialPhase.kt):
no store, dialysis(g, v) recomputed when needed (no disk; laptop ~20% slower). Same colouring: classes equal with and
without on hidden-STS m = 13 / 19, sts-45, latin-sw-12-1; the whole m = 19 chain identical (roots, orbits, |Aut| = 48).
Default on in run_hsts.sh, with -Ddialysis.parallelism=PI_THREADS [12] for PI's pool (same result for any value).
(Tried and dropped: keys only for G's own vertices in sd(G) -- PI then sees one class on hidden-STS, sts and latin-sw.)
1-WL start (the stress setting, paper 4's "one class"): SC_COLOUR=wl1 plus look mode, OUT=./hsts_results_wl1.

2026-11-03 (4): PI's Phase 2 cost guard (1e9, cell size x remainder size) trips at m = 25 before the edge-vertex cell of
sd(G) (estimate 1.79e9), and PI then sees 1 class. New opt-in PI_PHASE2_GUARD (InitialPhase.kt; the guard only bounds
time, any value is sound). Laptop, m = 25, guard 1e12, PI_NO_STORE=1: 300 classes = the C(25,2) fibres, as m = 19 gives
171 under the default guard. run_hsts.sh default PI_PHASE2_GUARD=1e12. The stale-cell guard (200 cells without a new
class among G's vertices) stays as it is.

2026-11-03 (5): faster PI, same colouring (InitialPhase.kt, Dialysis.kt). A JFR profile of m = 19 showed Phase 2 spent
most of its time serialising Content keys (one 22-character string per vertex, sorted as strings), not in 1-WL, and
Phase 1 in boxed sorts inside dialysis(). Now: Phase 2 builds the same key string from int arrays (chi2 ranked once per
cell), the component CSR is built directly, Phase 2 without a store computes only the remainder components, and Phase 1
computes its decompositions in parallel batches (AHU still sequential, same order). Checked: SHA-256 of the colouring
equal to the old jar's for PI on G and for the dispatch colouring on sts-45, latin-sw-12-1, CHH_cc(6-5)_660-2,
pp-25-104, cfi-rigid-z3-0180-01-2, hidden-STS m = 13 and m = 19 (with and without the store). Laptop, 4 threads:
m = 19 123 s -> 55 s, m = 25 759 s -> 346 s (300 classes).
