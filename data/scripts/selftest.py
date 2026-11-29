"""Tests of the tools against an exhaustive computation and against closed forms.

    python scripts/selftest.py

1. Squares: the two-step finder (float filter, then exact) and the exhaustive exact finder (all
   n^4 tuples in rational arithmetic) give the same squares on small polygons.
2. nu: closed forms. The rectangle 10 x 1 has nu = 1. The regular 64-gon with circumradius 1 has
   nu = diam/4 = 0.5 (each neck pair is at the distance r = diam/4).
3. Sliding families: the rectangle 10 x 1 has a sliding family of squares of side 1.
"""
import math
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from tools import neck, polygon, shapes, squares  # noqa: E402

SMALL = ['pochuev_10gon.txt', 'chain_1.txt', 'chain_2.txt', 'census_PE.txt', 'census_BE_1.txt',
         'census_CH.txt', 'census_thin_BE.txt', 'census_G6_star_2.txt', 'adversary_family_zigzag.txt',
         'rectangle_10x1.txt']


def key(res):
    return sorted(frozenset(q[0]) for q in res['squares'])


def main():
    t0 = time.time()
    ok = True
    print('1. Two-step finder against the exhaustive exact finder')
    for fn in SMALL:
        P = polygon.read_polygon(os.path.join(ROOT, 'polygons', fn))
        a = squares.all_squares(P)
        b = squares.all_squares(P, exhaustive=True)
        same = (a['largest_side2'] == b['largest_side2'] and key(a) == key(b)
                and sorted(a['sliding']) == sorted(b['sliding']))
        ok &= same
        print(f'   {fn}: n = {len(P)}, {len(a["squares"])} squares from {a["tuples_solved"]} candidate tuples, '
              f'{len(b["squares"])} from all {b["tuples_solved"]} tuples; same: {same}')
    P = shapes.P_of(30)
    a, b = squares.all_squares(P), squares.all_squares(P, exhaustive=True)
    same = key(a) == key(b)
    ok &= same
    print(f'   P(30): n = 13, same: {same}')
    print('2. nu against closed forms')
    lo, hi, D, x, y = neck.nu_of([(0, 0), (10, 0), (10, 1), (0, 1)], rel_tol=1e-9)
    good = lo <= 1 <= hi and hi - lo < 1e-8
    ok &= good
    print(f'   rectangle 10 x 1: nu in [{lo:.10f}, {hi:.10f}], closed form 1: {good}')
    reg = [(math.cos(2 * math.pi * k / 64), math.sin(2 * math.pi * k / 64)) for k in range(64)]
    lo, hi, D, x, y = neck.nu_of(reg, rel_tol=1e-6)
    good = lo <= D / 4 * (1 + 1e-9) and hi >= D / 4 * (1 - 1e-6)
    ok &= good
    print(f'   regular 64-gon: nu in [{lo:.7f}, {hi:.7f}], diam/4 = {D / 4:.7f}; consistent: {good}')
    print('3. The sliding family of the rectangle')
    res = squares.all_squares([(0, 0), (10, 0), (10, 1), (0, 1)])
    good = res['largest_side2'] == 1 and len(res['sliding']) > 0
    ok &= good
    print(f'   largest side^2 = {res["largest_side2"]}, sliding tuples {len(res["sliding"])}: {good}')
    print(f'All tests pass: {ok}. Time {time.time() - t0:.0f} s.')


if __name__ == '__main__':
    main()
