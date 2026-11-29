"""Print s, nu and s / nu for polygon files.

    python -m tools.check FILE [FILE ...] [--tol 1e-6] [--exhaustive] [--squares]

s   : the side of the largest inscribed square, exact (tools.squares)
nu  : the bottleneck width nu_1/4, as an interval [lower, upper] (tools.neck)
The ratio s / nu is then in [s / upper, s / lower]. s >= nu is certified when s >= upper.
"""
import argparse
import math
import os
import time

from . import neck, polygon, squares


def analyse(P, tol=1e-6, exhaustive=False):
    t0 = time.time()
    simple, why = polygon.is_simple(P)
    res = squares.all_squares(P, exhaustive=exhaustive)
    lo, hi, D, x, y = neck.nu_of(P, rel_tol=tol)
    s = math.sqrt(res['largest_side2'])
    # refine nu if the interval of s / nu is close to 1
    if lo > 0 and s / lo - 1 < 1e-4 and tol > 1e-9:
        lo, hi, D, x, y = neck.nu_of(P, rel_tol=1e-9)
        tol = 1e-9
    return dict(n=len(P), simple=simple, why=why, squares=res['squares'], sliding=res['sliding'],
                s2=res['largest_side2'], s=s, nu_lo=lo, nu_hi=hi, D=D, pair=(x, y), tol=tol,
                time=time.time() - t0)


def line(name, r):
    s, lo, hi, D = r['s'], r['nu_lo'], r['nu_hi'], r['D']
    nsq = sum(1 for q in r['squares'] if not q[3])
    cert = 'yes' if s >= hi else ('NO: s < nu' if s < lo else 'undecided')
    close = f' (s/nu - 1 >= {s / hi - 1:.2e})' if 0 <= s / hi - 1 < 1e-3 else ''
    sl = f', sliding families {len(r["sliding"])}' if r['sliding'] else ''
    return (f'{name}: n = {r["n"]}, simple = {r["simple"]}, squares = {nsq}{sl}, '
            f's/diam = {s / D:.6f}, nu/diam in [{lo / D:.6f}, {hi / D:.6f}], '
            f's/nu in [{s / hi:.6f}, {s / lo:.6f}]{close}, s >= nu: {cert}  ({r["time"]:.1f} s)')


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs='+')
    ap.add_argument('--tol', type=float, default=1e-6, help='relative tolerance of nu')
    ap.add_argument('--exhaustive', action='store_true', help='solve all n^4 tuples exactly')
    ap.add_argument('--squares', action='store_true', help='print each square')
    a = ap.parse_args(argv)
    for fn in a.files:
        P = polygon.read_polygon(fn)
        r = analyse(P, a.tol, a.exhaustive)
        print(line(os.path.basename(fn), r))
        if a.squares:
            for V, s2, tup, sl in sorted(r['squares'], key=lambda q: -q[1]):
                kind = 'end of a sliding family' if sl else 'square'
                print(f'    {kind}: side {math.sqrt(s2):.9f}, edges {tup}, vertices '
                      + ', '.join(f'({float(p[0]):.6f}, {float(p[1]):.6f})' for p in V))


if __name__ == '__main__':
    main()
