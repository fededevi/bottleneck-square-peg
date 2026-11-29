"""All inscribed squares of a polygon, in exact rational arithmetic.

A square is inscribed if its four vertices lie on the polygon. We label the vertices a1, a2, a3, a4
in clockwise order, with a1 on edge i, a2 on edge j, a3 = a2 + R(a2 - a1) on edge k and
a4 = a1 + R(a2 - a1) on edge l, where R(x, y) = (y, -x) is the clockwise quarter turn. Write
a1 = P_i + t1 d_i and a2 = P_j + t2 d_j. The conditions "a3 on the line of edge k" and "a4 on the
line of edge l" are two linear equations in (t1, t2). Each square of the polygon appears for some
tuple (i, j, k, l).

all_squares(P) works in two steps.
  1. Floats (numpy): for each of the n^4 tuples, solve the 2 x 2 system and keep the tuple if all
     four edge parameters are in [-tol, 1 + tol], with the loose tolerance tol = 1e-3. A tuple with a
     nearly singular system is always kept.
  2. Exact (fractions.Fraction): solve each kept tuple again. A tuple with an exactly singular
     system has a set of solutions that is a segment or a polygon in the (t1, t2) plane: a sliding
     family of squares. The side squared is a convex function of (t1, t2), so its maximum over the
     family is at an end point (a vertex of that set). The tool computes these end points exactly.
So a sliding family is never hidden, and its largest square is exact. A square is lost only if the
float error of step 1 is larger than the loose tolerance. all_squares(P, exhaustive=True) skips
step 1 and solves all n^4 tuples exactly; the self test compares the two on small polygons.
"""
import math
from fractions import Fraction as F

import numpy as np

_R = np.array([[0.0, 1.0], [-1.0, 0.0]])
_I2 = np.eye(2)


def _crossf(a, b):
    return a[..., 0] * b[..., 1] - a[..., 1] * b[..., 0]


def _normalized_floats(P):
    Pf = np.array([(float(x), float(y)) for x, y in P])
    c = Pf.mean(0)
    d = np.sqrt(((Pf[:, None] - Pf[None]) ** 2).sum(-1)).max()
    return (Pf - c) / d


def candidate_tuples(P, tol=1e-3):
    """Step 1, floats. Returns the set of tuples (i, j, k, l) to solve exactly."""
    P = _normalized_floats(P)
    n = len(P)
    d = np.roll(P, -1, 0) - P
    IR, IR_ = _I2 + _R, _I2 - _R
    cand = set()
    J0, K0, L0 = np.meshgrid(np.arange(n), np.arange(n), np.arange(n), indexing='ij')
    J0, K0, L0 = J0.ravel(), K0.ravel(), L0.ravel()
    for i in range(n):
        Pi, di = P[i], d[i]
        c3 = P @ IR.T - (_R @ Pi)[None, :]
        u3 = -(_R @ di)
        v3 = d @ IR.T
        c4 = (IR_ @ Pi)[None, :] + P @ _R.T
        u4 = IR_ @ di
        v4 = d @ _R.T
        J, K, L = J0, K0, L0
        dk, dl = d[K], d[L]
        ak = _crossf(dk, np.broadcast_to(u3, dk.shape))
        bk = _crossf(dk, v3[J])
        gk = _crossf(dk, P[K] - c3[J])
        al = _crossf(dl, np.broadcast_to(u4, dl.shape))
        bl = _crossf(dl, v4[J])
        gl = _crossf(dl, P[L] - c4[J])
        det = ak * bl - bk * al
        nrm = (np.abs(ak) + np.abs(bk)) * (np.abs(al) + np.abs(bl)) + 1e-300
        s = np.abs(det) <= 1e-9 * nrm
        for jj, kk, ll in zip(J[s], K[s], L[s]):
            cand.add((i, int(jj), int(kk), int(ll)))
        ok = ~s
        J, K, L = J[ok], K[ok], L[ok]
        det, ak, bk, gk, al, bl, gl = det[ok], ak[ok], bk[ok], gk[ok], al[ok], bl[ok], gl[ok]
        t1 = (gk * bl - bk * gl) / det
        t2 = (ak * gl - gk * al) / det
        m = (t1 > -tol) & (t1 < 1 + tol) & (t2 > -tol) & (t2 < 1 + tol)
        J, K, L, t1, t2 = J[m], K[m], L[m], t1[m], t2[m]
        a1 = Pi[None, :] + t1[:, None] * di[None, :]
        a2 = P[J] + t2[:, None] * d[J]
        a3 = a2 + (a2 - a1) @ _R.T
        a4 = a1 + (a2 - a1) @ _R.T
        t3 = ((a3 - P[K]) * d[K]).sum(1) / (d[K] ** 2).sum(1)
        t4 = ((a4 - P[L]) * d[L]).sum(1) / (d[L] ** 2).sum(1)
        m = (t3 > -tol) & (t3 < 1 + tol) & (t4 > -tol) & (t4 < 1 + tol)
        for jj, kk, ll in zip(J[m], K[m], L[m]):
            cand.add((i, int(jj), int(kk), int(ll)))
    return cand


# ---------------------------------------------------------------- exact step
def _cr(a, b):
    return a[0] * b[1] - a[1] * b[0]


def _rot(v):
    return (v[1], -v[0])


class _Tuple:
    """The exact data of one tuple (i, j, k, l): all quantities are affine in (t1, t2)."""

    def __init__(self, P, tup):
        n = len(P)
        self.P, self.tup = P, tup

        def edge(e):
            a, b = P[e], P[(e + 1) % n]
            return a, (b[0] - a[0], b[1] - a[1])
        self.E = [edge(e) for e in tup]

    def corners(self, t1, t2):
        (Pi, di), (Pj, dj) = self.E[0], self.E[1]
        a1 = (Pi[0] + t1 * di[0], Pi[1] + t1 * di[1])
        a2 = (Pj[0] + t2 * dj[0], Pj[1] + t2 * dj[1])
        r = _rot((a2[0] - a1[0], a2[1] - a1[1]))
        return a1, a2, (a2[0] + r[0], a2[1] + r[1]), (a1[0] + r[0], a1[1] + r[1])

    def affine(self, fn):
        """fn maps (t1, t2) to a number that is affine in (t1, t2): return (c1, c2, c0)."""
        f00, f10, f01 = fn(F(0), F(0)), fn(F(1), F(0)), fn(F(0), F(1))
        return f10 - f00, f01 - f00, f00

    def line_eq(self, idx):
        """a_idx on the line of its edge: c1 t1 + c2 t2 + c0 = 0."""
        Q, dq = self.E[idx]
        return self.affine(lambda t1, t2: _cr(dq, _sub(self.corners(t1, t2)[idx], Q)))

    def param(self, idx):
        """The edge parameter of corner idx (2 or 3), affine in (t1, t2)."""
        Q, dq = self.E[idx]
        L = dq[0] ** 2 + dq[1] ** 2
        return self.affine(lambda t1, t2: _dot(_sub(self.corners(t1, t2)[idx], Q), dq) / L)


def _sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def solve_tuple(P, tup):
    """Exact solution of one tuple. Returns a list of (vertices, side^2, tuple, sliding) with the
    square (or, for a sliding family, the end points of the family)."""
    T = _Tuple(P, tup)
    eqs = [T.line_eq(2), T.line_eq(3)]
    # the inequalities 0 <= t1, t2, t3, t4 <= 1 as c1 t1 + c2 t2 + c0 >= 0
    ineq = [(F(1), F(0), F(0)), (F(-1), F(0), F(1)), (F(0), F(1), F(0)), (F(0), F(-1), F(1))]
    for idx in (2, 3):
        c1, c2, c0 = T.param(idx)
        ineq += [(c1, c2, c0), (-c1, -c2, 1 - c0)]
    (p1, p2, p0), (q1, q2, q0) = eqs
    det = p1 * q2 - p2 * q1
    if det != 0:
        t1 = (-p0 * q2 + q0 * p2) / det
        t2 = (-p1 * q0 + q1 * p0) / det
        pts = [(t1, t2)]
        sliding = False
    else:
        pts = _singular_points(eqs, ineq)
        sliding = True
    out = []
    for t1, t2 in pts:
        if not all(c1 * t1 + c2 * t2 + c0 >= 0 for c1, c2, c0 in ineq):
            continue
        V = T.corners(t1, t2)
        s2 = (V[1][0] - V[0][0]) ** 2 + (V[1][1] - V[0][1]) ** 2
        if s2 == 0:
            continue
        out.append((V, s2, tup, sliding))
    return out


def _singular_points(eqs, ineq):
    """The vertices of {(t1, t2): eqs = 0, ineq >= 0} when the two equations are dependent."""
    nontriv = []
    for c1, c2, c0 in eqs:
        if c1 == 0 and c2 == 0:
            if c0 != 0:
                return []
        else:
            nontriv.append((c1, c2, c0))
    if nontriv:
        (c1, c2, c0) = nontriv[0]
        for d1, d2, d0 in nontriv[1:]:
            # dependent coefficients; the constants must agree
            if c1 * d0 != d1 * c0 or c2 * d0 != d2 * c0:
                return []
        # the line c1 t1 + c2 t2 + c0 = 0: a point and a direction
        if c2 != 0:
            p0, w = (F(0), -c0 / c2), (c2, -c1)
        else:
            p0, w = (-c0 / c1, F(0)), (F(0), F(1))
        lo, hi = None, None
        for a1, a2, a0 in ineq:
            # a . (p0 + lam w) + a0 >= 0
            k = a1 * w[0] + a2 * w[1]
            v = a1 * p0[0] + a2 * p0[1] + a0
            if k == 0:
                if v < 0:
                    return []
                continue
            b = -v / k
            if k > 0:
                lo = b if lo is None else max(lo, b)
            else:
                hi = b if hi is None else min(hi, b)
        if lo is None or hi is None or lo > hi:
            return []
        return [(p0[0] + lam * w[0], p0[1] + lam * w[1]) for lam in {lo, hi}]
    # no equation: the feasible set is a polygon; its vertices are among the pairwise
    # intersections of the boundary lines
    pts = set()
    for x in range(len(ineq)):
        for y in range(x + 1, len(ineq)):
            a1, a2, a0 = ineq[x]
            b1, b2, b0 = ineq[y]
            dt = a1 * b2 - a2 * b1
            if dt == 0:
                continue
            pts.add(((-a0 * b2 + b0 * a2) / dt, (-a1 * b0 + b1 * a0) / dt))
    return list(pts)


def all_squares(P, exhaustive=False, tol=1e-3):
    """All inscribed squares of the polygon P (a list of exact rational vertices).

    Returns a dict:
      squares : list of (vertices, side^2, tuple, sliding); one entry for each distinct square,
                and for each sliding family the end points of the family
      sliding : the tuples with a sliding family of squares
      largest_side2 : the exact largest side squared (0 if there is no square)
      tuples_solved : the number of tuples solved exactly
    """
    P = [(F(x), F(y)) for x, y in P]
    n = len(P)
    if exhaustive:
        tuples = [(i, j, k, l) for i in range(n) for j in range(n) for k in range(n) for l in range(n)]
    else:
        tuples = sorted(candidate_tuples(P, tol))
    found = {}
    sliding = []
    for tup in tuples:
        for V, s2, t, sl in solve_tuple(P, tup):
            found.setdefault(frozenset(V), (V, s2, t, sl))
            if sl and t not in sliding:
                sliding.append(t)
    sq = list(found.values())
    return dict(squares=sq, sliding=sliding, largest_side2=max((s[1] for s in sq), default=F(0)),
                tuples_solved=len(tuples))


def side(s2):
    return math.sqrt(s2)
