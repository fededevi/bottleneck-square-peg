"""The bottleneck width nu_alpha(P) of a simple polygon, with a lower and an upper bound.

Definition. Let D = diam(P) and r = alpha * D. Two points x != y of P are a neck pair if each of
the two closed arcs of P between x and y contains a point at distance >= r from x. Then
nu_alpha(P) is the smallest |x - y| over all neck pairs. We use alpha = 1/4.

Reduction. Fix x. Go along P from x in the positive direction. Let a(x) be the first point with
|z - x| >= r, and let b(x) be the last such point (the first one in the negative direction). The
point y makes a neck pair with x exactly when y lies on the closed arc from a(x) to b(x) that does
not contain x. So nu = min over x of f(x), with f(x) = dist(x, arc[a(x), b(x)]).

Upper bound. f(x) at a point of an edge is a value of the minimum problem, so the smallest computed
f(x) is an upper bound of nu. Each f(x) uses closed-form roots of quadratics.

Lower bound. Let X = [x0, x1] be a piece of an edge, of length h < r. Each point z with
|z - x| >= r for some x in X lies outside the lens B(x0, r) and B(x1, r) (the distance to a point
of a segment is a convex function on the segment). Let a_G be the first point after x1 outside the
lens, and let b_G be the last point before x0 outside the lens. Then for each x in X, the arc
[a(x), b(x)] is a sub-arc of [a_G, b_G]. So LB(X) = dist(X, arc[a_G, b_G]) <= f(x) for each x in X.
A branch and bound over the pieces gives the lower bound min LB.

Rounding. The computation uses floats. To cover the rounding, the lens uses the radius
r (1 - 1e-9), and each lower bound is decreased by 1e-12 D. So the bounds are certified up to the
float rounding, with this safety margin; they are not interval arithmetic.

nu_bounds(P, rel_tol) returns (lower, upper, D, x, y), with upper - lower <= rel_tol * upper
(unless the piece limit is reached), and (x, y) the best neck pair found.
"""
import math

import numpy as np

SAFE_R = 1 - 1e-9
CHUNK = 3000


def diam(P):
    P = np.asarray(P, float)
    return float(np.sqrt(((P[:, None] - P[None]) ** 2).sum(-1)).max())


def _pt_seg(p, a, b):
    """Distance from p (..., 2) to the segment [a, b] (..., 2), broadcast."""
    ab = b - a
    L = (ab ** 2).sum(-1)
    t = ((p - a) * ab).sum(-1) / np.where(L > 0, L, 1.0)
    t = np.clip(t, 0, 1)
    c = a + t[..., None] * ab
    return np.sqrt(((p - c) ** 2).sum(-1))


def _seg_seg(x0, x1, a, b):
    """Distance between non-crossing segments [x0, x1] and [a, b], broadcast."""
    return np.minimum(np.minimum(_pt_seg(x0, a, b), _pt_seg(x1, a, b)),
                      np.minimum(_pt_seg(a, x0, x1), _pt_seg(b, x0, x1)))


class Neck:
    def __init__(self, P, alpha=0.25):
        self.P = np.asarray(P, float)
        self.n = len(self.P)
        self.d = np.roll(self.P, -1, 0) - self.P
        self.A = (self.d ** 2).sum(1)
        self.len = np.sqrt(self.A)
        self.D = diam(self.P)
        self.r = alpha * self.D

    def _ends(self, e, s0, s1, r):
        """For M pieces (e, s0, s1): the first point (ka, ta) after s1 and the last point (kb, tb)
        before s0 that are at distance >= r from x0 or from x1."""
        P, d, n = self.P, self.d, self.n
        M = len(e)
        x0 = P[e] + s0[:, None] * d[e]
        x1 = P[e] + s1[:, None] * d[e]
        Q = np.stack([x0, x1], 1)                        # M 2 2
        w = P[None, None] - Q[:, :, None]                # M 2 n 2
        A = self.A[None, None]
        B = 2 * (w * d[None, None]).sum(-1)              # M 2 n
        C = (w ** 2).sum(-1) - r * r
        disc = B * B - 4 * A * C
        sq = np.sqrt(np.where(disc > 0, disc, 0.0))
        has = disc > 0
        t1 = np.where(has, (-B - sq) / (2 * A), np.nan)
        t2 = np.where(has, (-B + sq) / (2 * A), np.nan)
        ar = np.arange(M)
        # forward
        t0 = np.zeros((M, n))
        t0[ar, e] = s1
        t0b = t0[:, None]
        f0 = A * t0b ** 2 + B * t0b + C
        cand = np.where(f0 >= 0, t0b, np.where((t2 >= t0b) & (t2 <= 1), t2, np.inf))
        first = np.nanmin(cand, 1)                       # M n
        off = (np.arange(n)[None] - e[:, None]) % n
        key = np.where(np.isfinite(first), off, n + 1)
        ka = np.argmin(key, 1)
        ta = first[ar, ka]
        # backward
        t0 = np.ones((M, n))
        t0[ar, e] = s0
        t0b = t0[:, None]
        f0 = A * t0b ** 2 + B * t0b + C
        cand = np.where(f0 >= 0, t0b, np.where((t1 >= 0) & (t1 <= t0b), t1, -np.inf))
        last = np.nanmax(cand, 1)
        off = (e[:, None] - np.arange(n)[None]) % n
        key = np.where(np.isfinite(last), off, n + 1)
        kb = np.argmin(key, 1)
        tb = last[ar, kb]
        ok = np.isfinite(ta) & np.isfinite(tb)
        return x0, x1, ka, np.where(ok, ta, 0), kb, np.where(ok, tb, 0), ok

    def dist_to_arc(self, e, s0, s1, r):
        """dist([x0, x1], arc[a, b]) for M pieces."""
        P, d, n = self.P, self.d, self.n
        x0, x1, ka, ta, kb, tb, ok = self._ends(e, s0, s1, r)
        O = (kb - ka) % n
        O = np.where((O == 0) & (ta > tb), n, O)
        ar = np.arange(len(e))
        # the first piece of the arc
        a1 = P[ka] + ta[:, None] * d[ka]
        b1 = P[ka] + np.where(O == 0, tb, 1.0)[:, None] * d[ka]
        best = _seg_seg(x0, x1, a1, b1)
        # the last piece
        a2 = P[kb]
        b2 = P[kb] + tb[:, None] * d[kb]
        best = np.where(O >= 1, np.minimum(best, _seg_seg(x0, x1, a2, b2)), best)
        # the full edges with offsets 1 .. O - 1 from ka
        full = _seg_seg(x0[:, None], x1[:, None], P[None], np.roll(P, -1, 0)[None])   # M n
        off = (np.arange(n)[None] - ka[:, None]) % n
        inside = (off >= 1) & (off <= O[:, None] - 1)
        full = np.where(inside, full, np.inf).min(1)
        best = np.minimum(best, full)
        return np.where(ok, best, np.inf)

    def eval(self, e, s0, s1, lower):
        out = np.empty(len(e))
        for i in range(0, len(e), CHUNK):
            sl = slice(i, i + CHUNK)
            if lower:
                out[sl] = np.maximum(0, self.dist_to_arc(e[sl], s0[sl], s1[sl], self.r * SAFE_R)
                                     - 1e-12 * self.D)
            else:
                out[sl] = self.dist_to_arc(e[sl], s0[sl], s1[sl], self.r)
        return out

    def pair(self, e, s):
        """The admissible pair (x, y) with y nearest to x = (e, s)."""
        ee, ss = np.array([e]), np.array([s])
        x0, x1, ka, ta, kb, tb, ok = self._ends(ee, ss, ss, self.r)
        ka, ta, kb, tb = int(ka[0]), float(ta[0]), int(kb[0]), float(tb[0])
        n, P, d = self.n, self.P, self.d
        x = x0[0]
        segs = []
        k, t = ka, ta
        for _ in range(n + 1):
            if k == kb and t <= tb and not (len(segs) == 0 and (kb - ka) % n == 0 and ta > tb):
                segs.append((P[k] + t * d[k], P[k] + tb * d[k]))
                break
            segs.append((P[k] + t * d[k], P[(k + 1) % n]))
            k, t = (k + 1) % n, 0.0
        bestd, besty = math.inf, None
        for a, b in segs:
            ab = b - a
            L = ab @ ab
            u = 0.0 if L == 0 else min(1.0, max(0.0, float((x - a) @ ab / L)))
            y = a + u * ab
            dd = float(np.linalg.norm(x - y))
            if dd < bestd:
                bestd, besty = dd, y
        return x, besty


def nu_bounds(P, alpha=0.25, rel_tol=1e-4, max_pieces=400000):
    N = Neck(P, alpha)
    h0 = N.r / 4
    E, S0, S1 = [], [], []
    for e in range(N.n):
        m = max(1, int(math.ceil(N.len[e] / h0)))
        E += [e] * m
        S0 += [j / m for j in range(m)]
        S1 += [(j + 1) / m for j in range(m)]
    E, S0, S1 = np.array(E), np.array(S0, float), np.array(S1, float)
    ub, ub_at = math.inf, None
    total = 0
    done_lb = math.inf                 # the smallest lower bound of the pieces that were dropped
    while len(E):
        total += len(E)
        mid = (S0 + S1) / 2
        u = np.concatenate([N.eval(E, mid, mid, False), N.eval(E, S0, S0, False)])
        k = int(np.argmin(u))
        if u[k] < ub:
            ub = float(u[k])
            kk = k % len(E)
            ub_at = (int(E[kk]), float(mid[kk] if k < len(E) else S0[kk]))
        lb = N.eval(E, S0, S1, True)
        keep = lb < ub * (1 - rel_tol)
        if total > max_pieces:
            done_lb = min(done_lb, float(lb.min()))
            break
        if (~keep).any():
            done_lb = min(done_lb, float(lb[~keep].min()))
        E, S0, S1 = E[keep], S0[keep], S1[keep]
        m = (S0 + S1) / 2
        E = np.concatenate([E, E])
        S0, S1 = np.concatenate([S0, m]), np.concatenate([m, S1])
    lower = min(done_lb, ub)
    x, y = N.pair(*ub_at)
    return lower, ub, N.D, x, y


def nu_of(P, rel_tol=1e-6):
    """nu_bounds for a polygon with exact (Fraction) or float vertices."""
    Pf = np.array([(float(x), float(y)) for x, y in P])
    return nu_bounds(Pf, rel_tol=rel_tol)
