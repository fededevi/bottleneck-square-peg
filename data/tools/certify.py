"""Certificates for s and for the bottleneck width nu, in exact rational arithmetic.

This module makes a certificate. The script scripts/check_certificate.py verifies it. The checker
does not import this module, so an error here cannot hide an error there.

Notation. P is a simple polygon with rational vertices, D = diam(P), r = D/4. A point of P is a
position (k, t): the point P_k + t (P_{k+1} - P_k) of edge k, with 0 <= t <= 1 rational. Two points
x != y are a neck pair if each of the two closed arcs between x and y has a point z with
|z - x| >= r. nu is the infimum of |x - y| over the neck pairs. All comparisons of distances use
squared distances, so no square root is needed. D^2 and r^2 = D^2/16 are rational.

The certificate has three parts.

1. The square. Four positions on edges (i, j, k, l) with exact parameters. The four points are
   the vertices of a square in this order, with side^2 = s2 > 0. So s >= sqrt(s2). The largest
   square of tools.squares is used. Its maximality is not part of the certificate.

2. The upper bound of nu: a neck pair (x, y) with two witnesses z1, z2. In the cyclic order of P,
   x < z1 <= y <= z2 < x, and |z1 - x|^2 >= r^2, |z2 - x|^2 >= r^2. So nu <= |x - y|, and
   nu_hi2 = |x - y|^2 is exact.

3. The lower bound of nu: a partition of each edge into pieces X = [x0, x1] with |x1 - x0| < r. For
   each piece, two points a and b on P and a rational number L >= 0, such that:
     (a) each point of P strictly between x1 and a (forward) has distance < r from x0 and from x1,
         and |a - x0|, |a - x1| <= r. It is enough to check the vertices on the way, because the
         squared distance to a fixed point is convex along a segment.
     (b) the same for the backward walk from x0 to b.
     (c) the forward arc [a, b] has distance >= L from X (each sub-segment, exact).
   Proof that L <= f(x) for each x in X: |z - x| <= max(|z - x0|, |z - x1|) for x in X (convexity),
   so each point strictly before a is at distance < r from x. So the first point a(x) after x with
   |a(x) - x| >= r is at or after a. In the same way the last such point b(x) is at or before b. The
   points y that make a neck pair with x are exactly the points of the forward arc [a(x), b(x)].
   So |x - y| >= dist(X, arc[a, b]) >= L. Then nu >= min L over all pieces.

The pieces come from a float branch and bound (tools.neck). The floats only choose the pieces and
the points a, b. Each number of the certificate is then computed again in exact arithmetic.
"""
import math
from fractions import Fraction as F

import numpy as np

from . import neck, polygon, squares

DYADIC = 2 ** 44          # rational parameters are rounded to this grid


# --------------------------------------------------------------------------- exact geometry
def _sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def _d2(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def _pt_seg_d2(p, a, b):
    ab = _sub(b, a)
    L = ab[0] * ab[0] + ab[1] * ab[1]
    ap = _sub(p, a)
    if L == 0:
        return ap[0] ** 2 + ap[1] ** 2
    t = ap[0] * ab[0] + ap[1] * ab[1]
    if t <= 0:
        return ap[0] ** 2 + ap[1] ** 2
    if t >= L:
        return _d2(p, b)
    c = ap[0] * ab[1] - ap[1] * ab[0]
    return c * c / L


def _seg_seg_d2(a, b, c, d):
    """Squared distance of two segments that do not cross (edges of a simple polygon)."""
    return min(_pt_seg_d2(a, c, d), _pt_seg_d2(b, c, d), _pt_seg_d2(c, a, b), _pt_seg_d2(d, a, b))


def floor_sqrt(q, digits=15):
    """A decimal fraction L with L^2 <= q, about `digits` significant digits."""
    if q <= 0:
        return F(0)
    k = max(0, digits - int(math.floor(math.log10(float(q)) / 2)) - 1)
    s = 10 ** k
    return F(math.isqrt(q.numerator * s * s // q.denominator), s)


def _ceil_sqrt(q, digits=15):
    if q <= 0:
        return F(0)
    L = floor_sqrt(q, digits)
    return L if L * L == q else L + F(1, L.denominator)


class Exact:
    def __init__(self, P):
        self.P = [(F(x), F(y)) for x, y in P]
        self.n = len(self.P)
        self.d = [_sub(self.P[(k + 1) % self.n], self.P[k]) for k in range(self.n)]
        self.D2 = polygon.diam2(self.P)
        self.r2 = self.D2 / 16

    def pt(self, k, t):
        p, d = self.P[k % self.n], self.d[k % self.n]
        return (p[0] + t * d[0], p[1] + t * d[1])

    # roots in floats, then a rational parameter that is checked exactly
    def _root(self, k, c, t_lo, t_hi, larger):
        """Float root of |pt(k, t) - c|^2 = r^2 in [t_lo, t_hi]: the larger root (an exit) or the
        smaller root (an entry)."""
        p, d = self.P[k], self.d[k]
        wx, wy = float(p[0] - c[0]), float(p[1] - c[1])
        dx, dy = float(d[0]), float(d[1])
        A = dx * dx + dy * dy
        B = 2 * (wx * dx + wy * dy)
        C = wx * wx + wy * wy - float(self.r2)
        disc = B * B - 4 * A * C
        if disc < 0:
            return None
        sq = math.sqrt(disc)
        t = (-B + sq) / (2 * A) if larger else (-B - sq) / (2 * A)
        return min(max(t, float(t_lo)), float(t_hi))

    def _rat_down(self, t, lo):
        return max(F(math.floor(t * DYADIC), DYADIC), lo)

    def _rat_up(self, t, hi):
        return min(F(math.ceil(t * DYADIC), DYADIC), hi)

    def _inside(self, v, centres):
        return all(_d2(v, c) < self.r2 for c in centres)

    def _exit(self, e, start_pos, centres):
        """Forward from start_pos: the last rational position pa such that each point in
        [start_pos, pa] is inside all disks B(c, r) (pa itself may be on a circle)."""
        n = self.n
        j0 = int(math.floor(start_pos)) + 1
        for j in range(j0, j0 + n + 1):
            v = self.pt(e + j, 0)
            if self._inside(v, centres):
                continue
            k = e + j - 1
            lo = start_pos - (j - 1) if j == j0 else F(0)
            ts = [self._root(k % n, c, lo, 1, True) for c in centres]
            t = min(x for x in ts if x is not None)
            cand = [self._rat_down(t, lo)]
            for back in (2 ** -40, 2 ** -30, 2 ** -20, 2 ** -10):
                cand.append(self._rat_down(t - back, lo))
            cand.append(lo)
            for ta in cand:
                if all(_d2(self.pt(k, ta), c) <= self.r2 for c in centres):
                    return (j - 1) + ta
            raise AssertionError('no exit point')
        raise AssertionError('all of P is near the piece')

    def _entry(self, e, end_pos, centres):
        """Backward from end_pos: the first rational position pb such that each point in
        [pb, end_pos] is inside all disks B(c, r)."""
        n = self.n
        j0 = int(math.ceil(end_pos)) - 1
        for j in range(j0, j0 - n - 1, -1):
            v = self.pt(e + j, 0)
            if self._inside(v, centres):
                continue
            k = e + j
            hi = end_pos - j if j == j0 else F(1)
            ts = [self._root(k % n, c, 0, hi, False) for c in centres]
            t = max(x for x in ts if x is not None)
            cand = [self._rat_up(t, hi)]
            for back in (2 ** -40, 2 ** -30, 2 ** -20, 2 ** -10):
                cand.append(self._rat_up(t + back, hi))
            cand.append(hi)
            for tb in cand:
                if all(_d2(self.pt(k, tb), c) <= self.r2 for c in centres):
                    return j + tb
            raise AssertionError('no entry point')
        raise AssertionError('all of P is near the piece')

    def _far_exit(self, e, start_pos, x):
        """Forward from start_pos: the first rational position pz with |z - x| >= r (rounded up)."""
        n = self.n
        j0 = int(math.floor(start_pos)) + 1
        for j in range(j0, j0 + n + 1):
            v = self.pt(e + j, 0)
            if _d2(v, x) < self.r2:
                continue
            k = e + j - 1
            lo = start_pos - (j - 1) if j == j0 else F(0)
            t = self._root(k % n, x, lo, 1, True)
            for tz in (self._rat_up(t, F(1)), self._rat_up(t + 2 ** -30, F(1)), F(1)):
                if _d2(self.pt(k, tz), x) >= self.r2:
                    return (j - 1) + tz
        raise AssertionError('no far point')

    def _far_entry(self, e, end_pos, x):
        n = self.n
        j0 = int(math.ceil(end_pos)) - 1
        for j in range(j0, j0 - n - 1, -1):
            v = self.pt(e + j, 0)
            if _d2(v, x) < self.r2:
                continue
            k = e + j
            hi = end_pos - j if j == j0 else F(1)
            t = self._root(k % n, x, 0, hi, False)
            for tz in (self._rat_down(t, F(0)), self._rat_down(t - 2 ** -30, F(0)), F(0)):
                if _d2(self.pt(k, tz), x) >= self.r2:
                    return j + tz
        raise AssertionError('no far point')

    def arc_parts(self, e, pa, pb):
        """The forward arc from position pa to position pb (positions from the start of edge e),
        as a list of (edge, t_start, t_end)."""
        out = []
        j = int(math.floor(pa))
        while True:
            lo, hi = max(pa - j, F(0)), min(pb - j, F(1))
            if lo < hi or (not out and lo == hi and lo <= 1):
                out.append(((e + j) % self.n, lo, hi))
            j += 1
            if j >= pb:
                break
        return out

    def arc_segments(self, e, pa, pb):
        return [(self.pt(k, a), self.pt(k, b)) for k, a, b in self.arc_parts(e, pa, pb)]

    def piece(self, e, s0, s1):
        """The exact certificate entry of the piece [s0, s1] of edge e."""
        n = self.n
        x0, x1 = self.pt(e, s0), self.pt(e, s1)
        pa = self._exit(e, s1, (x0, x1))
        pb = self._entry(e, n + s0, (x0, x1))
        assert pa <= pb
        segs = self.arc_segments(e, pa, pb)
        # floats choose the candidate sub-segments; the minimum among them is exact
        X0, X1 = np.array([float(x0[0]), float(x0[1])]), np.array([float(x1[0]), float(x1[1])])
        A = np.array([[float(a[0]), float(a[1])] for a, b in segs])
        B = np.array([[float(b[0]), float(b[1])] for a, b in segs])
        fd = neck._seg_seg(X0[None], X1[None], A, B)
        fmin = fd.min()
        best = None
        for i in np.nonzero(fd <= fmin * (1 + 1e-7) + 1e-13 * math.sqrt(float(self.D2)))[0]:
            q = _seg_seg_d2(x0, x1, *segs[int(i)])
            best = q if best is None else min(best, q)
        L = floor_sqrt(best)
        ka, ta = self._pos_to_edge(e, pa)
        kb, tb = self._pos_to_edge(e, pb)
        return dict(e=e, s0=s0, s1=s1, ka=ka, ta=ta, kb=kb, tb=tb, L=L)

    def _pos_to_edge(self, e, pos):
        j = int(math.floor(pos))
        if j == pos and j > 0:
            j -= 1
        return (e + j) % self.n, pos - j

    def neck_pair(self, e, s):
        """The exact neck pair of x = (e, s): witnesses z1, z2 (the first and the last point at
        distance >= r, rounded inward) and the nearest point y of the arc [z1, z2] to x."""
        x = self.pt(e, s)
        pz1 = self._far_exit(e, s, x)
        pz2 = self._far_entry(e, self.n + s, x)
        assert pz1 <= pz2
        best = None
        for k, ta, tb in self.arc_parts(e, pz1, pz2):
            a, b = self.pt(k, ta), self.pt(k, tb)
            ab = _sub(b, a)
            L = ab[0] ** 2 + ab[1] ** 2
            u = F(0) if L == 0 else min(F(1), max(F(0), ((x[0] - a[0]) * ab[0] + (x[1] - a[1]) * ab[1]) / L))
            ty = ta + u * (tb - ta)
            q = _d2(x, self.pt(k, ty))
            if best is None or q < best[0]:
                best = (q, k, ty)
        q, k, ty = best
        return dict(x=(e, s), y=(k, ty), z1=self._pos_to_edge(e, pz1), z2=self._pos_to_edge(e, pz2), nu_hi2=q)


# --------------------------------------------------------------------------- float branch and bound
def bnb_leaves(Pf, rel_tol, max_pieces):
    """The float branch and bound of tools.neck, with exact dyadic pieces. Returns the best point
    (e, s as a Fraction) and the leaves (e, s0, s1) as Fractions; the leaves partition each edge."""
    N = neck.Neck(Pf)
    h0 = N.r / 4
    E, M, K, LV = [], [], [], []
    for e in range(N.n):
        m = max(1, int(math.ceil(N.len[e] / h0)))
        E += [e] * m
        M += [m] * m
        K += list(range(m))
        LV += [0] * m
    E, M, K, LV = (np.array(a, dtype=np.int64) for a in (E, M, K, LV))
    ub, ub_at = math.inf, None
    leaves = []
    total = 0
    converged = True
    while len(E):
        total += len(E)
        den = M.astype(float) * np.exp2(LV.astype(float))
        S0, S1 = K / den, (K + 1) / den
        mid = (S0 + S1) / 2
        u = np.concatenate([N.eval(E, mid, mid, False), N.eval(E, S0, S0, False)])
        k = int(np.argmin(u))
        if u[k] < ub:
            ub = float(u[k])
            kk = k % len(E)
            d2 = int(M[kk]) * 2 ** int(LV[kk])
            ub_at = (int(E[kk]), F(2 * int(K[kk]) + 1, 2 * d2) if k < len(E) else F(int(K[kk]), d2))
        lb = N.eval(E, S0, S1, True)
        keep = lb < ub * (1 - rel_tol)
        if keep.any() and (total > max_pieces or LV.max() > 40):
            keep[:] = False
            converged = False
        for i in np.nonzero(~keep)[0]:
            d2 = int(M[i]) * 2 ** int(LV[i])
            leaves.append((int(E[i]), F(int(K[i]), d2), F(int(K[i]) + 1, d2)))
        E, M, K, LV = E[keep], M[keep], K[keep], LV[keep]
        E, M = np.concatenate([E, E]), np.concatenate([M, M])
        K, LV = np.concatenate([2 * K, 2 * K + 1]), np.concatenate([LV + 1, LV + 1])
    return ub, ub_at, leaves, converged


def certificate(P, name='', rel_tol=1e-8, max_pieces=80000):
    """Make the certificate of the polygon P (exact rational vertices). The tolerance of the branch
    and bound is relaxed by factors of 10 until it converges within max_pieces evaluations. (A run
    that stops early still gives a valid, but weaker, lower bound.)"""
    X = Exact(P)
    Pf = np.array([(float(x), float(y)) for x, y in X.P])
    tol = rel_tol
    while True:
        ub, ub_at, leaves, converged = bnb_leaves(Pf, tol, max_pieces)
        if converged or tol >= 1e-2:
            break
        tol *= 10
    # 1. the square
    res = squares.all_squares(X.P)
    V, s2, tup, sl = max(res['squares'], key=lambda q: q[1])
    params = []
    for v, k in zip(V, tup):
        dk = X.d[k]
        t = ((v[0] - X.P[k][0]) * dk[0] + (v[1] - X.P[k][1]) * dk[1]) / (dk[0] ** 2 + dk[1] ** 2)
        assert X.pt(k, t) == v
        params.append(t)
    # 2. the upper bound
    up = X.neck_pair(*ub_at)
    # 3. the lower bound
    pieces = [X.piece(e, s0, s1) for e, s0, s1 in leaves]
    pieces.sort(key=lambda p: (p['e'], p['s0']))
    nu_lo = min(p['L'] for p in pieces)
    q = lambda v: str(F(v))
    cert = {
        'format': 'neck-square-certificate/1',
        'polygon': name,
        'alpha': '1/4',
        'vertices': [[q(x), q(y)] for x, y in X.P],
        'square': {'edges': list(tup), 'params': [q(t) for t in params], 's2': q(s2),
                   'end_of_sliding_family': bool(sl)},
        'upper': {'x': [up['x'][0], q(up['x'][1])], 'y': [up['y'][0], q(up['y'][1])],
                  'z1': [up['z1'][0], q(up['z1'][1])], 'z2': [up['z2'][0], q(up['z2'][1])],
                  'nu_hi2': q(up['nu_hi2'])},
        'lower': {'nu_lo': q(nu_lo), 'branch_and_bound_tolerance': tol, 'converged': converged,
                  'pieces_columns': ['edge', 's0', 's1', 'edge_a', 't_a', 'edge_b', 't_b', 'L'],
                  'pieces': [[p['e'], q(p['s0']), q(p['s1']), p['ka'], q(p['ta']), p['kb'], q(p['tb']), q(p['L'])]
                             for p in pieces]},
        'summary': {'n': X.n, 'squares_found': len(res['squares']), 'sliding_tuples': len(res['sliding']),
                    's2': q(s2), 'nu_hi2': q(up['nu_hi2']), 'nu_lo': q(nu_lo),
                    'D2': q(X.D2),
                    'decision': ('s >= nu' if s2 >= up['nu_hi2'] else
                                 ('s < nu' if s2 < nu_lo * nu_lo else 'undecided'))},
    }
    return cert
