"""Paper 5, App. planes, "Evidence for L1, and its limits": coverage of collinear triples from the per-triple output of
pp_harmonic_split.py (PER_TRIPLE=<file>; one line per triple: X Y D3 gen fano pg3 pg5 |H|, counts of constructions
(O,I) on the triple that generate the plane / a Fano / PG(2,3) / PG(2,5) subplane).
Prints per file: covered triples (coverage 1), the largest coverage below 1, the largest coverage of a triple that sees
two hole orders, and the triples that see both odd orders 3 and 5 (covered / uncovered).
Usage: python3 -I pp_harmonic_coverage.py harmonic/per_triple/*.txt"""
import sys
for f in sys.argv[1:]:
    rows = [list(map(int, l.split())) for l in open(f) if l.strip()]
    cov1 = below = mixmax = 0.0; ncov = both_cov = both_unc = 0
    for X, Y, D, g, f2, f3, f5, h in rows:
        tot = g + f2 + f3 + f5; c = (tot - g) / tot
        types = sum(v > 0 for v in (f2, f3, f5))
        if g == 0: ncov += 1
        else: below = max(below, c)
        if types > 1: mixmax = max(mixmax, c)
        if f3 > 0 and f5 > 0:
            if g == 0: both_cov += 1
            else: both_unc += 1
    print(f"{f.split('/')[-1]}: triples={len(rows)} covered={ncov} maxCoverageBelow1={below:.3f} "
          f"maxCoverageMixed={mixmax:.3f} bothOdd(covered/uncovered)={both_cov}/{both_unc}")
