#!/usr/bin/env python3
"""Compare the exact quadrangle census (scripts/chain-cost/planes/pp_exact_holes.csv: F2, F3, F5 = numbers of subplanes of order
2, 3, 5) with Moorhouse's tables (https://ericmoorhouse.org/pub/planes16/ and /planes25/, read 2026-11-15). Raw cells:
order digit followed by the count; '*' = self-dual (one plane), 'p' = dual pair (two planes). Run from the repo root."""
import csv, collections
M16 = {'desarg': (25459200, 1), 'semi2': (2701824, 1), 'semi4': (5110272, 1), 'hall': (5644800, 2), 'jowk': (5727744, 2),
       'demp': (3010560, 2), 'lmrh': (3211776, 2), 'dsfp': (3363840, 2), 'math': (3442176, 2), 'bbh1': (3091968, 1),
       'john': (2976768, 2), 'bbs4': (2868480, 2), 'bbh2': (2866560, 2)}
rows = list(csv.DictReader(open('scripts/chain-cost/planes/pp_exact_holes.csv')))
exp16 = collections.Counter()
for v, k in M16.values(): exp16[v] += k
our16 = collections.Counter(int(float(r['F2'])) for r in rows if r['q'] == '16')
M = collections.Counter()
for line in open('results/laptop/chain-cost/v3/moorhouse/planes25_subplanes_raw.txt'):
    no, sd, cell = [x.strip() for x in line.split('|')]
    d = {'2': 0, '3': 0, '5': 0}
    for tok in cell.split(): d[tok[0]] = int(tok[1:])
    M[(d['2'], d['3'], d['5'])] += 1 if sd == '*' else 2
O = collections.Counter((int(float(r['F2'])), int(float(r['F3'])), int(float(r['F5']))) for r in rows if r['q'] == '25')
print('order 16:', sum(our16.values()), 'planes, equal:', our16 == exp16)
print('order 25:', sum(O.values()), 'planes, equal:', O == M)
