"""The score s / nu of a polygon, as the search uses it.

prepare(P): move the centroid of the vertices to 0, scale to diameter 1, round each coordinate to
the grid 1e-9, and remove repeated vertices and vertices on a straight line. The result is an
exact rational polygon (each coordinate is k / 10^9).

score(P): the exact simplicity test, the exact largest inscribed square (tools.squares) and nu with
the float branch and bound of tools.neck. The search uses s / nu_lower as its score: an upper bound
of s / nu up to float rounding. This is a heuristic for the search only. Each reported polygon is
certified afterwards with tools.certify and scripts/check_certificate.py.
"""
import math
import os
import sys
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools import neck, polygon, squares  # noqa: E402

GRID = 10 ** 9


def prepare(P):
    """The snapped exact polygon: a list of (Fraction, Fraction)."""
    P = np.asarray(P, float)
    P = (P - P.mean(0)) / neck.diam(P)
    K = [(int(round(x * GRID)), int(round(y * GRID))) for x, y in P]
    out = []
    for p in K:
        if not out or p != out[-1]:
            out.append(p)
    if len(out) > 1 and out[0] == out[-1]:
        out.pop()
    changed = True
    while changed and len(out) > 3:
        changed = False
        for i in range(len(out)):
            a, b, c = out[i - 1], out[i], out[(i + 1) % len(out)]
            if (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]) == 0:
                out.pop(i)
                changed = True
                break
    return [(F(x, GRID), F(y, GRID)) for x, y in out]


def to_float(Q):
    return np.array([(float(x), float(y)) for x, y in Q])


def score(P, nu_tol=1e-3, snapped=False, max_n=None):
    """A dict with the snapped polygon Q, s, nu bounds and the ratio, or None if Q is not simple,
    has fewer than 3 vertices or no square, or has more than max_n vertices."""
    Q = list(P) if snapped else prepare(P)
    if len(Q) < 3 or (max_n and len(Q) > max_n):
        return None
    if not polygon.is_simple(Q)[0]:
        return None
    res = squares.all_squares(Q)
    if not res['squares']:
        return None
    s = math.sqrt(res['largest_side2'])
    lo, hi, D, x, y = neck.nu_bounds(to_float(Q), rel_tol=nu_tol)
    if not lo > 0:
        return None
    return dict(Q=Q, s=s, nu_lo=lo, nu_hi=hi, D=D, ratio=s / lo, nsq=len(res['squares']),
                sliding=len(res['sliding']), squares=res['squares'], pair=(x, y))
