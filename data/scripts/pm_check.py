"""Paloviita's polygons P(m) satisfy s >= nu for every integer m >= 30.

    python scripts/pm_check.py [--exact-up-to 3000] [--squares-up-to 399]

The proof by hand (the paper, "Results by hand") has three parts. This script checks the
computational part of each one. All checks use exact rational arithmetic (fractions.Fraction),
except the cross-check in part 4, which also computes nu.

Part 1. The hub square exists (Proposition J2q, a contraction argument). The four walls e1, e5,
  e8, e10 of the hub form a pinwheel. From the wall data (slopes t_k, offsets beta_k, positions
  ell_k, lengths L'_k) the proposition computes predicted corner positions d*_k, a contraction
  constant theta and an error bound delta. If theta < 1 and delta < d*_k < L'_k - delta for each
  k, there is an inscribed square with one corner on each wall.
  (a) exact arithmetic for each m with 30 <= m <= M (default M = 3000);
  (b) one rational interval enclosure for all m >= 400 (and one for all m >= 3000), in x = 1/m.
Part 2. Its side is >= nu (Lemma V'). The corners on e1 and e5 are adjacent. Each of the two arcs
  of P(m) between e1 and e5 has a vertex at distance >= r = diam/4 from every point of e1 and of
  e5. Then each pair (x on e1, y on e5) is a neck pair, so the side is >= |x - y| >= nu.
  (a) exact squared distances for each m with 30 <= m <= 399;
  (b) for all m >= 400: linear and quadratic polynomial inequalities in m.
Part 3. P(m) is a simple polygon.
  (a) the exact simplicity test for each m with 30 <= m <= 399;
  (b) for all real m >= 400: each orientation determinant that the test uses is a polynomial of
      degree <= 2 in m with a constant sign on [400, oo), and P(400) is simple.
Part 4 (cross-check, not needed for the proof). For 30 <= m <= S (default 399) and m = 400:
  the exact square finder finds the hub square, and its side is >= the upper bound of nu.
"""
import argparse
import math
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from tools import neck, polygon, squares          # noqa: E402
from tools.shapes import ROOMS13, P_of             # noqa: E402

U = [(-1, 0), (0, -1), (1, 0), (0, 1)]      # u_k = R^k u with u = (-1, 0)
WALLS = [(1, 2), (5, 6), (9, 8), (10, 11)]  # (hub end, far end) of the walls e1, e5, e8, e10
HUB_EDGES = [1, 5, 8, 10]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


# ------------------------------------------------------------------ part 1: Proposition J2q
def wall_data(m):
    P = P_of(m)
    t, beta, Lp, p = [], [], [], []
    for k, (h, f) in enumerate(WALLS):
        uk = (F(U[k][0]), F(U[k][1]))
        d = sub(P[f], P[h])
        t.append(cross(uk, d) / dot(uk, d))
        Lp.append(dot(uk, d))
        beta.append(cross(uk, P[h]))
        p.append(P[h])
    return t, beta, Lp, p


def criterion(m):
    """Returns (holds, margin, theta, d*) of the J2q criterion for P(m), exactly."""
    t, beta, Lp, p = wall_data(m)
    M = beta[0] - beta[1] + beta[2] - beta[3]
    a0, b0 = (beta[3] - beta[1]) / 2, (beta[0] - beta[2]) / 2
    c0 = (-a0, -b0)                    # c0 = a0 u + b0 J u with u = (-1, 0), J u = (0, -1)
    ell = [dot((F(U[k][0]), F(U[k][1])), sub(p[k], c0)) for k in range(4)]
    T = t[0] - t[1] + t[2] - t[3]
    rho = (sum((-1) ** k * t[k] * ell[k] for k in range(4)) - M) / T
    ds = [rho - ell[k] for k in range(4)]
    kap = (abs(t[0] - t[2]) * (abs(t[1]) + abs(t[3])) + abs(t[1] - t[3]) * (abs(t[0]) + abs(t[2]))) / (2 * abs(T))
    th = kap + max((abs(t[1]) + abs(t[3])) / 2, (abs(t[0]) + abs(t[2])) / 2)
    if th >= 1:
        return False, None, th, ds
    delta = th * max(abs(d) for d in ds) / (1 - th)
    margin = min(min(ds[k] - delta, Lp[k] - delta - ds[k]) for k in range(4))
    return margin > 0, margin, th, ds


class I:
    """A closed interval of rationals."""

    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)

    def __add__(s, o):
        o = o if isinstance(o, I) else I(o)
        return I(s.lo + o.lo, s.hi + o.hi)

    __radd__ = __add__

    def __neg__(s):
        return I(-s.hi, -s.lo)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, I) else I(o)))

    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        c = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        return I(min(c), max(c))

    __rmul__ = __mul__

    def inv(s):
        assert s.lo > 0 or s.hi < 0
        return I(1 / s.hi, 1 / s.lo)

    def __truediv__(s, o):
        return s * (o if isinstance(o, I) else I(o)).inv()

    def abs(s):
        if s.lo >= 0:
            return s
        if s.hi <= 0:
            return -s
        return I(0, max(-s.lo, s.hi))

    def __repr__(s):
        return f'[{float(s.lo):.6g}, {float(s.hi):.6g}]'


def tail(mstart):
    """All m >= mstart at once. With x = 1/m in (0, X], X = 1/mstart, the slopes are t_k = x s_k(x)
    with s0 = -1/(3(1 - x)), s1 = 4/(7 - 15x), s2 = 1/(6 - 4x), s3 = -2/(3 - 4x). Each s_k is
    monotone in x, so it lies between its values at 0 and X. beta = (3, 3, 0, 0) and the hub ends do
    not depend on m, so M = 0 and ell = (9/2, 29/2, 15/2, 21/2). rho* depends only on the s_k, and
    theta = x * theta(s). L'_k >= 6m - 15."""
    X = F(1, mstart)
    fs = [lambda x: -1 / (3 * (1 - x)), lambda x: F(4) / (7 - 15 * x), lambda x: F(1) / (6 - 4 * x),
          lambda x: F(-2) / (3 - 4 * x)]
    # the closed forms agree with the vertex table (exactly, at two values of m; all are rational
    # functions of degree 1 over degree 1, and the check at the sample values below is exact)
    for mm in (mstart, mstart + 1, 10 ** 6):
        t, beta, Lp, p = wall_data(mm)
        xx = F(1, mm)
        assert all(fs[k](xx) * xx == t[k] for k in range(4)), 'slopes'
        assert beta == [3, 3, 0, 0], 'beta'
        assert Lp == [6 * mm - 6, 7 * mm - 15, 6 * mm - 4, 6 * mm - 8], 'lengths'
    s = [I(min(f(F(0)), f(X)), max(f(F(0)), f(X))) for f in fs]
    ell = [F(9, 2), F(29, 2), F(15, 2), F(21, 2)]
    Th = s[0] - s[1] + s[2] - s[3]
    rho = (s[0] * ell[0] - s[1] * ell[1] + s[2] * ell[2] - s[3] * ell[3]) / Th
    ds = [rho - e for e in ell]
    kap = ((s[0] - s[2]).abs() * (s[1].abs() + s[3].abs())
           + (s[1] - s[3]).abs() * (s[0].abs() + s[2].abs())) / (2 * Th.abs())
    m1 = (s[1].abs() + s[3].abs()) * F(1, 2)
    m2 = (s[0].abs() + s[2].abs()) * F(1, 2)
    th_max = X * (kap.hi + max(m1.hi, m2.hi))
    dmax = max(max(abs(d.lo), abs(d.hi)) for d in ds)
    delta = th_max * dmax / (1 - th_max)
    ok1 = th_max < 1 and all(d.lo > delta for d in ds)
    ok2 = all(d.hi + delta < 6 * mstart - 15 for d in ds)
    print(f'  all m >= {mstart}: rho* in {rho}, d* in {ds}, theta <= {float(th_max):.5f}, '
          f'delta <= {float(delta):.5f}; delta < d*_k: {ok1}; d*_k < L\'_k - delta: {ok2}')
    return ok1 and ok2


# ------------------------------------------------------------------ part 2: Lemma V'
def seg_dist2(p, a, b):
    d = sub(b, a)
    t = dot(sub(p, a), d) / dot(d, d)
    t = min(max(t, F(0)), F(1))
    q = (a[0] + t * d[0] - p[0], a[1] + t * d[1] - p[1])
    return dot(q, q)


def v_prime(m):
    """Each arc between e1 and e5 has a vertex at distance >= r from both walls (exact)."""
    P = P_of(m)
    n = len(P)
    r2 = polygon.diam2(P) / 16
    w1, w5 = (P[1], P[2]), (P[5], P[6])
    arc1 = [P[i] for i in range(2, 6)]                      # v2 .. v5
    arc2 = [P[i % n] for i in range(6, n + 2)]              # v6 .. v12, v0, v1

    def far(v):
        return seg_dist2(v, *w1) >= r2 and seg_dist2(v, *w5) >= r2
    return any(far(v) for v in arc1) and any(far(v) for v in arc2)


def lin(i):
    """The coordinates of vertex i as polynomials in m: ([b, a], [d, c]) for (a m + b, c m + d)."""
    x, y, dx, dy = ROOMS13[i]
    return [F(dx), F(x)], [F(dy), F(y)]


def padd(p, q, sgn=1):
    n = max(len(p), len(q))
    p = list(p) + [F(0)] * (n - len(p))
    q = list(q) + [F(0)] * (n - len(q))
    return [a + sgn * b for a, b in zip(p, q)]


def pmul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def shift(p, m0):
    """The coefficients of p(m0 + y) in powers of y."""
    out = [F(0)] * len(p)
    for k, a in enumerate(p):
        for j in range(k + 1):
            out[j] += a * math.comb(k, j) * F(m0) ** (k - j)
    return out


def sign_beyond(p, m0):
    """+1 or -1 if p has a constant nonzero sign on [m0, oo): all coefficients of p(m0 + y) have
    one sign and the constant one is not zero. 0 if p is zero. None if this test cannot decide."""
    q = shift(p, m0)
    while q and q[-1] == 0:
        q.pop()
    if not q:
        return 0
    nz = [c for c in q if c != 0]
    if q[0] != 0 and (all(c > 0 for c in nz) or all(c < 0 for c in nz)):
        return 1 if q[0] > 0 else -1
    return None


def v_prime_tail(m0=400):
    """For all m >= m0. The bounding box of P(m) is [x(v0), x(v7)] x [y(v7), y(v11)]: check that
    these vertices are extreme (linear inequalities). Then diam^2 <= W^2 + H^2. The vertices v3
    (arc 1) and v12 (arc 2) are separated from e1 = [v1, v2] and e5 = [v5, v6] by a horizontal or a
    vertical gap g (linear in m). Check 16 g^2 - W^2 - H^2 > 0, so g > diam/4 = r."""
    ok = True
    X = [lin(i)[0] for i in range(13)]
    Y = [lin(i)[1] for i in range(13)]
    for i in range(13):
        for p in (padd(X[i], X[0], -1), padd(X[7], X[i], -1), padd(Y[i], Y[7], -1), padd(Y[11], Y[i], -1)):
            ok &= sign_beyond(p, m0) in (0, 1)
    W, H = padd(X[7], X[0], -1), padd(Y[11], Y[7], -1)
    gaps = [
        padd(Y[1], Y[3], -1), padd(Y[2], Y[3], -1),        # v3 below e1: y(v1), y(v2) - y(v3)
        padd(X[5], X[3], -1), padd(X[6], X[3], -1),        # v3 left of e5
        padd(Y[12], Y[1], -1), padd(Y[12], Y[2], -1),      # v12 above e1
        padd(X[5], X[12], -1), padd(X[6], X[12], -1),      # v12 left of e5
    ]
    WH = padd(pmul(W, W), pmul(H, H))
    for g in gaps:
        ok &= sign_beyond(g, m0) == 1
        ok &= sign_beyond(padd(pmul([F(16)], pmul(g, g)), WH, -1), m0) == 1
    return ok


# ------------------------------------------------------------------ part 3: simplicity
def orient_poly(i, j, k):
    A, B, C = lin(i), lin(j), lin(k)
    bx, by = padd(B[0], A[0], -1), padd(B[1], A[1], -1)
    cx, cy = padd(C[0], A[0], -1), padd(C[1], A[1], -1)
    return padd(pmul(bx, cy), pmul(by, cx), -1)


def simple_tail(m0=400):
    n = len(ROOMS13)
    trip = set()
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            a, b = (i, (i + 1) % n), (j, (j + 1) % n)
            for (u, v, w) in ((a[0], a[1], b[0]), (a[0], a[1], b[1]), (b[0], b[1], a[0]), (b[0], b[1], a[1])):
                if len({u, v, w}) == 3:
                    trip.add((u, v, w))
    bad = [tr for tr in sorted(trip) if sign_beyond(orient_poly(*tr), m0) in (0, None)]
    simple400 = polygon.is_simple(P_of(m0))[0]
    print(f'  all real m >= {m0}: {len(trip)} orientation polynomials, each with a constant nonzero '
          f'sign on [{m0}, oo): {not bad}; P({m0}) exactly simple: {simple400}')
    return not bad and simple400


# ------------------------------------------------------------------ main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--exact-up-to', type=int, default=3000)
    ap.add_argument('--squares-up-to', type=int, default=399)
    a = ap.parse_args()
    T0 = time.time()
    allok = True

    print('Part 1. The hub square exists (Proposition J2q).')
    t0 = time.time()
    fails, worst = [], None
    for m in range(30, a.exact_up_to + 1):
        ok, margin, th, ds = criterion(m)
        if not ok:
            fails.append(m)
        elif worst is None or margin < worst[1]:
            worst = (m, margin)
    small = [m for m in range(8, 30) if not criterion(m)[0]]
    print(f'  exact, 30 <= m <= {a.exact_up_to}: criterion fails for {len(fails)} values {fails[:10]}; '
          f'smallest margin {float(worst[1]):.4f} at m = {worst[0]} ({time.time() - t0:.1f} s)')
    print(f'  (for 8 <= m <= 29 the criterion does not decide: {len(small)} of 22 values)')
    ok = tail(400) and tail(3000)
    allok &= not fails and ok

    print("Part 2. The side of the hub square is >= nu (Lemma V' for the walls e1, e5).")
    t0 = time.time()
    vf = [m for m in range(30, 400) if not v_prime(m)]
    print(f'  exact, 30 <= m <= 399: fails for {vf or "no m"} ({time.time() - t0:.1f} s)')
    vt = v_prime_tail(400)
    print(f'  all m >= 400 (polynomial inequalities): {vt}')
    allok &= not vf and vt

    print('Part 3. P(m) is simple.')
    t0 = time.time()
    sf = [m for m in range(30, 400) if not polygon.is_simple(P_of(m))[0]]
    print(f'  exact, 30 <= m <= 399: not simple for {sf or "no m"} ({time.time() - t0:.1f} s)')
    allok &= not sf and simple_tail(400)

    print('Part 4 (cross-check). Exact squares and nu.')
    t0 = time.time()
    bad = []
    ms = sorted(set(range(30, a.squares_up_to + 1)) | {399, 400})
    for m in ms:
        P = P_of(m)
        res = squares.all_squares(P)
        hub = [q for q in res['squares'] if sorted(q[2]) == HUB_EDGES]
        lo, hi, D, x, y = neck.nu_of(P, rel_tol=1e-6)
        s_hub = max((math.sqrt(q[1]) for q in hub), default=0)
        # the corners on e1 and e5 are adjacent: e5 follows e1 or e1 follows e5 in the tuple
        adj = all(any((q[2][i], q[2][(i + 1) % 4]) in ((1, 5), (5, 1)) for i in range(4)) for q in hub)
        if not hub or not adj or s_hub < hi:
            bad.append(m)
        if m in (30, 100, 399, 400):
            print(f'  m = {m}: {len(res["squares"])} square(s), hub square side {s_hub:.6f}, '
                  f'nu in [{lo:.6f}, {hi:.6f}], s/nu >= {s_hub / hi:.4f}')
    print(f'  {len(ms)} values of m: hub square found with adjacent corners on e1, e5 and side >= nu, '
          f'except {bad or "none"} ({time.time() - t0:.1f} s)')
    allok &= not bad

    print(f'All checks pass: {allok}. Total time {time.time() - T0:.0f} s.')


if __name__ == '__main__':
    main()
