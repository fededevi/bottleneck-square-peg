"""An exact certificate for a lower bound of the bottleneck width nu = nu_{1/4} of G(m).

Lemma. Let a closed curve be cut into consecutive pieces S_1, ..., S_N (closed arcs, here segments)
and let r = D/4, with D the diameter of the curve. Assume that for each pair (a, b), a = b allowed,
  (i)  dist(S_a, S_b) >= w, or
  (ii) one of the two unions S_a u S_{a+1} u ... u S_b or S_b u ... u S_a (indices mod N) has
       diameter < r.
Then each neck pair (x, y) has |x - y| >= w, so nu >= w.
Proof. Let x be in S_a and y in S_b. In case (i), |x - y| >= w. In case (ii), one of the two arcs
between x and y lies in that union, so each of its points z has |z - x| < r, and (x, y) is not a
neck pair. (If a = b, the arc between x and y inside S_a is used.)

Modes.
  python nu_certificate.py M KAPPA [H [HFINE]]
      exact rational check on the polygon G(M) itself, with w = KAPPA * M; with HFINE, the
      pieces in the strip -192 M <= x <= -182 M (around the narrowest neck) have length <= HFINE M;
  python nu_certificate.py limit M0 KAPPA [H]
      a check on the limit polygon Q = lim G(m)/m (vertices (x_i, y_i)), with margins that make it
      valid for each real m >= M0. Each vertex of G(m)/m is q_i + o_i/m with |o_i| <= C = 288
      (the offsets (dx_i, dy_i)). Each point of a piece then moves by at most C/m, so distances
      and diameters of unions move by at most 2C/m, and D/4 by at most C/(2m). The check uses
      dist_Q >= KAPPA + 2C/M0 for (i) and diam_Q < D_Q/4 - 5C/(2 M0) for (ii).
H is the largest piece length (in units of m); the default is 1.
All comparisons are exact (squared distances of rational points).
"""
import math
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import family  # noqa: E402


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_seg(p, a, b):
    return (orient(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def meet(a, b, c, d):
    o1, o2, o3, o4 = orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)
    if o1 * o2 < 0 and o3 * o4 < 0:
        return True
    return on_seg(c, a, b) or on_seg(d, a, b) or on_seg(a, c, d) or on_seg(b, c, d)


def pt_seg2(p, a, b):
    ab = sub(b, a)
    L = dot(ab, ab)
    if L == 0:
        v = sub(p, a)
        return dot(v, v)
    t = dot(sub(p, a), ab) / L
    t = min(F(1), max(F(0), t))
    c = (a[0] + t * ab[0], a[1] + t * ab[1])
    v = sub(p, c)
    return dot(v, v)


def seg_seg2(a, b, c, d):
    if meet(a, b, c, d):
        return F(0)
    return min(pt_seg2(a, c, d), pt_seg2(b, c, d), pt_seg2(c, a, b), pt_seg2(d, a, b))


def d2(p, q):
    v = sub(p, q)
    return dot(v, v)


def _cut(p, q, H):
    L = math.sqrt(float(d2(p, q)))
    k = max(1, math.ceil(L / H))
    pts = [(p[0] + F(j, k) * (q[0] - p[0]), p[1] + F(j, k) * (q[1] - p[1])) for j in range(k + 1)]
    return [(pts[j], pts[j + 1]) for j in range(k)]


def pieces(P, H, window=None, Hfine=None):
    """Cut each edge into equal pieces of length <= H (lengths estimated in floats; the cut
    points are exact). Pieces that meet the strip window[0] <= x <= window[1] are cut again into
    pieces of length <= Hfine. Returns the list of (start, end) segments in order along the curve.
    (Any cut is valid for the lemma; the lengths only decide whether the check succeeds.)"""
    n = len(P)
    out = []
    for i in range(n):
        for p, q in _cut(P[i], P[(i + 1) % n], H):
            if window and min(p[0], q[0]) <= window[1] and max(p[0], q[0]) >= window[0]:
                out += _cut(p, q, Hfine)
            else:
                out.append((p, q))
    return out


def lower_sqrt(x, digits=10):
    """A rational number y with y >= 0 and y^2 <= x."""
    s = 10 ** digits
    y = F(math.isqrt(math.floor(x * s * s)), s)
    assert y * y <= x
    return y


def certify(P, w, slack_dist, slack_diam, H, window=None, Hfine=None):
    """Check the lemma for the polygon P with (i) dist >= w + slack_dist and (ii) diam < D/4 -
    slack_diam. Returns (ok, report)."""
    t0 = time.time()
    S = pieces(P, H, window, Hfine)
    N = len(S)
    D2 = max(d2(p, q) for p in P for q in P)
    Dlow = lower_sqrt(D2)
    T = Dlow / 4 - slack_diam
    assert T > 0
    T2 = T * T
    # forward reach: the largest j such that S_a u ... u S_{a+j} has diameter < T
    reach = []
    for a in range(N):
        pts = [S[a][0], S[a][1]]
        dia = d2(*S[a])
        if dia >= T2:
            reach.append(-1)
            continue
        j = 0
        while j < N - 1:
            q = S[(a + j + 1) % N][1]
            dia = max(dia, max(d2(q, p) for p in pts))
            if dia >= T2:
                break
            pts.append(q)
            j += 1
        reach.append(j)
    if min(reach) < 0:
        return False, 'a piece is longer than D/4'
    W2 = (w + slack_dist) ** 2
    worst = None
    n_i = n_ii = 0
    for a in range(N):
        for b in range(a + 1, N):
            j = b - a
            if j <= reach[a] or N - j <= reach[b]:
                n_ii += 1
                continue
            dd = seg_seg2(*S[a], *S[b])
            n_i += 1
            if worst is None or dd < worst[0]:
                worst = (dd, a, b)
            if dd < W2:
                return False, (f'pair {a}, {b} fails: distance {math.sqrt(dd):.6f} < '
                               f'{float(w + slack_dist):.6f} and no arc of diameter < D/4')
    dd, a, b = worst
    rep = (f'{N} pieces (length <= {H}), D = {math.sqrt(D2):.6f}, threshold for (ii) {float(T):.6f}; '
           f'{n_ii} pairs by (ii), {n_i} pairs by (i); the smallest distance in (i) is '
           f'{math.sqrt(dd):.6f} >= {float(w + slack_dist):.6f} (pieces {a}, {b} at '
           f'({float(S[a][0][0]):.3f}, {float(S[a][0][1]):.3f}) and '
           f'({float(S[b][0][0]):.3f}, {float(S[b][0][1]):.3f})); {time.time() - t0:.0f} s')
    return True, rep


def main():
    args = sys.argv[1:]
    if args[0] == 'limit':
        m0, kappa = F(args[1]), F(args[2])
        H = F(args[3]) if len(args) > 3 else F(1)
        rows = family.rows()
        Q = [(x, y) for x, y, dx, dy in rows]
        C = 288
        assert all(dx * dx + dy * dy <= C * C for x, y, dx, dy in rows)
        ok, rep = certify(Q, kappa, 2 * C / m0, F(5, 2) * C / m0, H)
        print(f'limit polygon, valid for each m >= {m0}: nu(G(m)) >= {kappa} m: {ok}. {rep}')
    else:
        m, kappa = F(args[0]), F(args[1])
        H = F(args[2]) if len(args) > 2 else F(1)
        # optional: a strip -192 m <= x <= -182 m (the narrowest neck, across the tip wedge)
        # with pieces of length <= HFINE * m
        Hfine = F(args[3]) if len(args) > 3 else None
        P = family.build(m)
        win = (-192 * m, -182 * m) if Hfine else None
        ok, rep = certify(P, kappa * m, F(0), F(0), H * m, win, Hfine * m if Hfine else None)
        print(f'G({m}): nu >= {kappa} m = {float(kappa * m):.3f}: {ok}. {rep}')


if __name__ == '__main__':
    main()
