#!/usr/bin/env python3
"""|Aut P| of the gen_class2_stress groups by GAP (AutomorphismGroup on the right regular permutation representation).
Usage: aut_group_gap.py out.g [kind,p,d,e,seed ...]   (default: the class2 stage of run_g2plus.sh, 15 random + 2 controls)
then:  gap -q -o 4g out.g   prints "<instance> |P| |Aut P|" per group. |Aut| of the Latin square graph = |P|^2*6*|Aut P|
(paper 4, sec:class2). Faster than aut_group_check.py (pure Python backtracking), which agrees on 2,4,3,3 and 2,5,3,1."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_class2_stress import random_beta, extraspecial_beta, table

DEFAULT = [f"rnd,{p},{d},{e},{s}" for p, d, e in [(2, 3, 2), (2, 4, 2), (2, 4, 3), (3, 3, 2), (2, 5, 3)] for s in (1, 2, 3)] \
    + ["ctl,3,4,1,0", "ctl,2,6,2,0"]
out = []
for spec in sys.argv[2:] or DEFAULT:
    kind, *v = spec.split(","); p, d, e, s = map(int, v)
    L = table(p, d, e, extraspecial_beta(p, d, e) if kind == "ctl" else random_beta(p, d, e, s)); n = len(L)
    # the d basis elements p^i (i < d) generate P (they span P/Phi(P) = F_p^d); all n - 1 elements for small n as before
    gens = range(1, n) if n <= 256 else [p ** i for i in range(d)]
    perms = ",".join("PermList([" + ",".join(str(L[x][g] + 1) for x in range(n)) + "])" for g in gens)
    name = f"c2stress-{kind}-p{p}-d{d}-e{e}-s{s}"
    out.append(f'G:=Group([{perms}]);; Print("{name} ", Size(G), " ", Size(AutomorphismGroup(G)), "\\n");')
open(sys.argv[1], "w").write("\n".join(out) + "\nQUIT;\n")
