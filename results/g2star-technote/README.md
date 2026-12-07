# Results for the technical note on Question G2*

Logs behind the technical note *Question G2\* is false: constructions, what they show, and a question that survives
them*. The commands are in the main README, section "Technical note on Question G2\*". Paths in the logs are shortened:
`<repo>` stands for the working copy, `<vm>` for the remote machine.

## record/ (Table "The record")

One folder per construction (`out_par`, `out_parz`, `out_pcon`, `out_hj`, `out_hj2`, `out_hj3`). The lines that matter:

- `ASTAR`: A*'s hand-over node. It gives the colouring, the number of roots `d = m1`, the roots, and the number of cells.
- `STARAUT ... CLASSONLY class ... deg=...`: the giant of the ambient group at kernel depth 0. It gives the degree, the
  block size, |K|, split, Cameron (Johnson window), and `VIOL(D_G*)`.

| row | log | giant |
|---|---|---|
| 2 | `out_par/par-K4-m96-a48-k2-cc-q-alt.CO.log` (Pi; `-rl1..3` = random relabellings) | deg=57, blocksize 2, K = Z2 diagonal |
| 3 | `out_parz/parz-Z4-K4-m400-k2-e1.WLu.log` (1-WL) | deg=342, blocksize 4, log2 K = 685 |
| 4 | `out_pcon/pcon-K4-m200.C.log` (1-WL) | Cameron window, deg=92 |
| 5 | `out_hj/hj-u300-s1-k4.C.log` (1-WL) | Cameron window, deg=112 |
| 6 | `out_hj2/hj2-u300-s1.PC.log` (1-WL) | Cameron window, deg=113 |
| 7 | `out_hj3/hj3-u200-s1.PC.log` (1-WL) | Cameron window, deg=113 |

**Pi and 1-WL.** Rows 3 to 7 start from 1-WL, because Pi is too expensive at these sizes.

- Pi = 1-WL was checked at smaller sizes of the same family. The same `ASTAR` node (roots and cells) appears in
  `*.pi.log` and in the 1-WL log for parz at m = 110, hj (k4 variant) and hj2 at u = 12, and hj3 at u = 12 and 30.
- `hj-u12-s1` without k4 is the variant where Pi differs from 1-WL (373 against 360 cells). It was discarded and is
  not in the table.
- Row 4 was also checked at full size. `out_pcon/pcon-K4-m200.pi-node.log` is A*'s node under Pi: the same 56 roots and
  2176 cells as `pcon-K4-m200.C.log`.
- That pi-node run stops later, because it computes the ambient groups with our own solver, not Traces. Only its
  `ASTAR` line is used.

## tstar/ (Section "What the constructions show")

- `*.tstar.txt`: local tests on the Johnson windows of rows 4 to 7, from `scripts/g2star/tstar_johnson.py` with the
  untouched ranges 108..199 (pcon), 188..299 (hj), 187..299 (hj2) and 87..199 (hj3).
  - At k = 3: 16, 16, 15 and 14 non-full sets out of 20.
  - At k = 4: 17, 18, 19 and 20 non-full sets out of 20.
  - The symmetric controls are full.
- `block_giants_TSTAR_lines.txt`: the `TSTAR` lines of the twisted-copy and hub runs.
  - 314 loose non-split giants, all `t*=5` (5 is the smallest size the test samples).
  - 138 genuine controls, all `t*=>8`: full on every sampled set of size 5 to min(8, degree - 1).

## census/ (Table "Giants on the solved attack instances")

- The per-giant census runs: `GIANTLOG` lines, one per giant quotient, giving the step that handled it.
- `census/solved/` holds the logs of the runs that solved:
  - par-K4-m96 (`full27`);
  - parz-Z4-K4-m40 (`z2`);
  - parg-Z3-K4-m96 (`a21`, 1536 s).
- These runs used the November-2026 steps, now switched on by `DIALYSIS_PROFILE=playbook`.

## regression/ (the merge of the November-2026 solver steps)

Main (the release) against the merged branch, both built from source on the same machine. The instances are two of
each of 21 families from `graphs/`, and no profile is set.

| check | result |
|---|---|
| paper pipeline, `run_family.sh` stages 1 and 2 (`out_main` / `out_branch`, `series.csv`) | identical except times |
| chain on every instance (`c2/main_*`, `c3/branch_*`) | identical, every BITS field |
| (D) route and star route on 10 instances (`r2/`) | same orders and verdicts; internal Luks call counters differ (PermGroup data structures) |
| branch with `DIALYSIS_PROFILE=playbook` against the graph-dialysis jar of 2026-11-26 (`pos/`) | identical logs apart from times; pcon-K4-m40 gives 2^87 |

`r2/branch2_luksFullAut.txt` was run after the deterministic group order of the generator shortcut became the
default; its orders equal main's. `reg.sh` and `reg2.sh` are the driver scripts.
