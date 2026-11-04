"""LaTeX table of the exact quadrangle census (pp_exact_holes.csv) per order, for the appendix of the chain-cost paper.
Plane pp-q-1 is the Desarguesian plane. Hole types: Fano, PG(2,3), PG(2,5) (the only hole orders that occur for q <= 27).

Usage: python3 -I pp_census_table.py <pp_exact_holes.csv> <graphs/pp dir> > tab_census.tex"""
import sys, csv, os
from collections import defaultdict
rows = list(csv.DictReader(open(sys.argv[1])))
total = defaultdict(int)
for f in os.listdir(sys.argv[2]):
    if f.startswith('pp-'): total[int(f.split('-')[1])] += 1
by = defaultdict(list)
for r in rows: by[int(r['q'])].append(r)
print(r'\begin{tabular}{rrrrrrl}')
print(r'\toprule')
print(r'$q$ & planes & non-Des. & Fano only & odd only & mixed & $\gamma$ (non-Des.) \\')
print(r'\midrule')
for q in sorted(total):
    rs = by.get(q, []); nd = [r for r in rs if not r['plane'].endswith('-1')]
    fano = lambda r: int(r['fano_quads']) > 0
    odd = lambda r: int(r['pg3_quads']) + int(r['pg5_quads']) > 0
    fo = sum(fano(r) and not odd(r) for r in nd); oo = sum(odd(r) and not fano(r) for r in nd)
    mx = sum(fano(r) and odd(r) for r in nd)
    g = [float(r['gamma']) for r in nd]
    gs = '--' if not g else (f'{min(g):.3f}' if min(g) == max(g) else f'{min(g):.3f}--{max(g):.3f}')
    done = f'{len(rs)}' if len(rs) == total[q] else f'{len(rs)} of {total[q]}'
    print(f'{q} & {done} & {len(nd)} & {fo} & {oo} & {mx} & {gs} \\\\')
print(r'\bottomrule')
print(r'\end{tabular}')
