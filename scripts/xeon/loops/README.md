# Loop family: does tau grow on class-2 loops as on class-2 groups? (Xeon, 2026-11-09)

Question. On Latin square graphs of class-2 groups the chain's tuple search is generator enumeration (the third paper,
sec:class2gpi), and tau grows (tab:class2tau). Is the obstruction "groups", or more general? The test replaces the group
by a centrally nilpotent class-2 LOOP of the same order and compares tau. Diagnostic family, not a benchmark.

## Instances (`gen_loop_stress.py --net`, pure Python, self-checked)
Q = F_p^d x F_p^e, (v, w)(v', w') = (v + v', w + w' + f(v, v')), f(0, .) = f(., 0) = 0. Every such f gives a loop
(identity (0,0), rows and columns are permutations); Z = {(0, w)} is central and nuclear and Q/Z = F_p^d, so Q is
centrally nilpotent of class <= 2. A non-associative loop is not isotopic to a group (Albert: a loop isotopic to a group
is a group), so its Latin square is not a group table. Kinds:

| kind | f | checked |
|---|---|---|
| grp | beta, random bilinear (`gen_class2_stress.random_beta`) | associative. Same file as `c2net-rnd-p-d-e-s` of the class2net run (byte-identical, checked at orders 64 and 128) |
| cub | beta + sum_k C_k(u,u,v) e_k, C_k random trilinear | non-associative (sampled rate printed) |
| rnd | random value on every pair u, v != 0 | non-associative |
| cml | p = 3, f = sum_k t_k(u, v, u - v) e_k, t_k random alternating trilinear forms (Bruck) | commutative, Moufang (sampled), non-associative; redrawn if associative |

Graphs: incidence graph of the net (N = |Q|^2 points of degree 3, 3|Q| lines), as in the class2net run.

Default set (51 instances, 3 seeds each, run in increasing size):
p = 2, orders 64 / 128 / 256 / 512 (d,e = 4,2 / 4,3 / 5,3 / 6,3): grp, cub, rnd;
p = 3, order 81: cml; order 243: grp, cub, cml (d,e = 4,1 and 3,2).
Generation on the laptop: orders <= 256 within a few minutes in total, about 2-3 min per order-512 instance.

## Run (tmux)
Copy `run_loops.sh`, `loop_tau.py`, `../stress/gen_loop_stress.py`, `../stress/gen_class2_stress.py` and
`build/libs/dialysis-paper3.jar` into one folder, then

    ./run_loops.sh
Chain: look mode exactly as the third paper's class-2 stage (`SC_COLOUR=wl1 SC_NODE_INV=1 SC_FP_AFTER=8 SC_PRUNE=1
SC_FASTNODE=1 SC_STABPRUNE=1 SC_LOOKAHEAD=1 SC_LOOK_FRAC=0.1`, SC_QUERY_MS 28800000), then uncoloured Traces as the
oracle, then `loop_tau.py`. Defaults: JOBS=2, HEAP=24g, TIMEOUT_S=43200 per chain run, TRACES_TIMEOUT=3600. Resumable.
Subsets: `SPECS="cub:2,5,3,1 grp:2,5,3,1" ./run_loops.sh`.

Report: `loop_results/loop_tau.txt` and `loop_tau.csv`: per instance k*, tau, the level where tau sits, dead height,
first-root orbit / class size, |Aut| vs Traces; per (kind, p) the worst seed per order and local slopes of log2 tau
against log2 N (N = |Q|^2, same convention as class2_tau.py, so grp compares with tab:class2tau). A timeout is reported
as such, never as a value. Any |Aut| disagreement with Traces is printed with "!!!".

## Laptop reference (2026-11-08/09, same flags)
The jar in this package reproduces the laptop counters exactly on cub-p2-d4-e2-s2 and rnd-p2-d4-e2-s1. Group rows equal
the class2net Xeon table (tau 22 at order 64, 262 at 128). |Aut| = Traces (dreadnaut) on every finished laptop run.

| instance | order | k* | tau (level) | first-root orbit / class | time |
|---|---|---|---|---|---|
| grp s1 | 64 | 3 | 22 (1) | 192 / 192 | 75 s |
| cub s1 | 64 | 2 | 25 (0) | 4 / 192 | 128 s |
| cub s2 | 64 | 3 | 6,436 (0) | 4 / 192 | 158 s |
| rnd s1 | 64 | 2 | 388 (0) | 4 / 192 | 132 s |
| cml s1 | 81 | 4 | 17 (0) | 243 / 243 | 125 s |
| grp s1 | 128 | 6 | 262 (1) | 384 / 384 | 81 s |
| cub s1 | 128 | 6 | 13,876 (0) | 8 / 384 | 1,579 s |
| cub s2 | 128 | 4 | 12,900 (0) | 8 / 384 | 5,599 s (laptop suspended during the run) |
| rnd s1 | 128 | - | timeout 3,600 s (Traces > 900 s too) | | |

Mechanism seen so far: on cub / rnd the cost sits at the FIRST root. The lines are one refinement class but split into
few small orbits, so most lines need a refutation search; dead branches stay short (<= 3). cml (large Aut, one orbit)
is easy. Worst-seed local slope 64 -> 128: grp 1.79, cub 0.55 (cub starts much higher). Two sizes do not decide a
growth rate; this run adds 256 and 512.

## Results
The Xeon run is in `results/loop_results/` (cited by the third paper, Version 3, for the cml rows of Table tab:loops and
their Traces agreement). The laptop runs of Table tab:loops (default and two-step root rule) are in
`results/laptop/chain-cost/v3/loops/` with their own README.
