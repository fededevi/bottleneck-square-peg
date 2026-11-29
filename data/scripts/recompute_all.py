"""Recompute s, nu and s / nu for each polygon of polygons/manifest.tsv.

    python scripts/recompute_all.py [--tol 1e-6]

For each polygon: exact simplicity, all inscribed squares in exact arithmetic (with sliding
families), and nu_1/4 with a lower and an upper bound. The last line says if a polygon has
s < nu (a counterexample to the sharp form) or an undecided ratio.
"""
import argparse
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from tools import check, polygon  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tol', type=float, default=1e-6)
    a = ap.parse_args()
    poly_dir = os.path.join(ROOT, 'polygons')
    rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(poly_dir, 'manifest.tsv'))][1:]
    t0 = time.time()
    worst, bad, undecided = None, [], []
    for fn, group, desc in rows:
        P = polygon.read_polygon(os.path.join(poly_dir, fn))
        r = check.analyse(P, a.tol)
        print(check.line(fn, r), flush=True)
        if not r['simple']:
            bad.append(fn + ' (not simple)')
        if r['s'] < r['nu_lo']:
            bad.append(fn + ' (s < nu)')
        elif r['s'] < r['nu_hi']:
            undecided.append(fn)
        q = r['s'] / r['nu_lo']
        if worst is None or q < worst[0]:
            worst = (q, fn)
    print(f'{len(rows)} polygons, {time.time() - t0:.0f} s. Smallest upper bound of s/nu: '
          f'{worst[0]:.7f} ({worst[1]}). Not simple or s < nu: {bad or "none"}. Undecided: {undecided or "none"}.')


if __name__ == '__main__':
    main()
