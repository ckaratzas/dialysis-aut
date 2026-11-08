# Class 2: the node test on group tables (paper 5 v2, Section sec:class2gpi)

Pure Python (numpy), laptop. Every script takes the folder of `gen_class2_stress.py` as its first argument
(`scripts/xeon/stress`), builds the random class-2 group with the same `random_beta(p, d, e, seed)` as the stress
instances, and prints one summary per run. Run from the repository root, inside a memory cap. The outputs of the runs
cited in the paper are in `results/laptop/chain-cost/class2/`.

| paper | script | run | output |
|---|---|---|---|
| Lemma lem:pk (P_K equitable, Z one class) | `pk_check.py` | `python3 -I scripts/chain-cost/class2/pk_check.py scripts/xeon/stress` | `pk_check.txt` |
| Lemma lem:survival, converse on 240 random pairs (distinct cells, none = (e,e)) | `survival_check.py` | `... survival_check.py scripts/xeon/stress 80` (80 pairs x 3 groups) | `survival_check.txt` |
| Lemma lem:survival, converse exhaustive on 2-root tuples of D4, C2xC4, D5 | `converse_small_groups.py` | `python3 -I scripts/chain-cost/class2/converse_small_groups.py D4 C2xC4 D5` | `converse_small_groups.txt` |
| extension depth (max dead height k-2) | `extension_depth.py` | one line per job of `jobs_extension_depth.txt` (p d e seed seq_seed), node cap 20000000, 30 min each | `extension_depth.txt` |
| graph 2-WL on the Latin square graph (orders 27, 32) | `wl2_node_test.py` | `... wl2_node_test.py scripts/xeon/stress p d e seed [seq_seed]` | `graph_wl2_lsg.txt` |
| group 2-WL, unrestricted roots | `group_wl2_test.py` | jobs `jobs_group_wl2.txt`, max_tests 5000 | `group_wl2_any_roots.txt` |
| group 2-WL, non-central roots | `group_wl2_test.py` | `NONCENTRAL=1`, jobs `jobs_group_wl2_roots.txt`, max_tests 5000 | `group_wl2_noncentral_roots.txt` |
| group 2-WL, basis roots (all 24,118 tested dead tops split; at most 5,000 tested per run, deepest first) | `group_wl2_test.py` | `NONCENTRAL=1 BASIS=1`, jobs `jobs_group_wl2_roots.txt`, max_tests 5000 | `group_wl2_basis_roots.txt` |
| group 3-WL at order 243 (12 of 12) | `group_wl3_test.py` | `ROOTS=229,227,16 LEVEL=2 NSURV=12 NSPLIT=4 NALIVE=6 ... group_wl3_test.py scripts/xeon/stress 3 3 2 3 2` | `group_wl3_243.txt` |

A job line `p d e seed seq_seed` is run as, for example,

    xargs -P 3 -L 1 sh -c 'systemd-run --scope --user --quiet -p MemoryMax=3G -- timeout 3600 \
      python3 -I scripts/chain-cost/class2/group_wl2_test.py scripts/xeon/stress $0 $1 $2 $3 $4 5000' \
      < scripts/chain-cost/class2/jobs_group_wl2.txt

Notes
- Group WL is Version II of Brachter and Schweitzer: initial colour = marks + the marked isomorphism type of the
  generated subgroup. For pairs (class 2) it is fixed by the orders and the relations x^a y^b [x,y]^k = 1. For triples
  (`group_wl3_test.py`, p odd and exponent p only) it is the row space of the Lie-ring matrix of the Baer
  correspondence, checked against the group law at start-up.
- Refinement multisets are hashed by random polynomials over a prime. A collision can only merge colours, so a
  reported split is real; a reported "same" can in principle be a collision.
- `group_wl3_test.py` holds all n^3 triples: about 2 GB at order 243, about 30 s per round.
- The groups are random (average-case easy, Li-Qiao); these runs measure the method, not hard instances.
