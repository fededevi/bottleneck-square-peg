"""Verify certificates of s >= nu (independent checker, standard library only).

    python scripts/check_certificate.py certificates/*.json [--polygons polygons]

The checker does not import the tools of this folder. It reads the exact rational data of each
certificate and checks every claim with fractions.Fraction. It compares only squared distances,
so it needs no square root and no floating-point number.

Definitions. P is the closed polygon with the given vertices, D = diam(P) (the largest distance of
two vertices), r = D/4. A position (k, t) is the point P_k + t (P_{k+1} - P_k), 0 <= t <= 1. Two
points x != y of P are a neck pair if each of the two closed arcs of P between x and y has a point
z with |z - x| >= r. nu is the infimum of |x - y| over all neck pairs. s is the side of the
largest inscribed square.

Checks.
  0. P is simple (exact orientation tests). If --polygons is given, the vertices are the same as
     in the polygon file.
  1. Square: the four positions give points a1, a2, a3, a4 with a3 = a2 + R(a2 - a1) and
     a4 = a1 + R(a2 - a1), R a quarter turn, a1 != a2. Then s^2 >= |a2 - a1|^2 = s2.
  2. Upper bound: x != y, and z1, z2 with |z - x|^2 >= r^2, in the cyclic order
     x < z1 <= y <= z2 < x. So (x, y) is a neck pair, and nu^2 <= |x - y|^2 = nu_hi2.
  3. Lower bound: the pieces partition each edge, each piece has |x1 - x0|^2 < r^2, and for each
     piece (see the docstring of tools/certify.py for the proof):
       - every vertex strictly between x1 and a (forward) has squared distance < r^2 from x0 and
         from x1, and a has squared distance <= r^2 from x0 and from x1;
       - the same for the backward walk from x0 to b;
       - a comes before b, and each sub-segment of the forward arc [a, b] has squared distance
         >= L^2 from the piece.
     So nu >= nu_lo = min L.
  4. Decision: s >= nu holds if s2 >= nu_hi2 (the square of the certificate is enough).
     s < nu needs the largest square. Then the checker runs its own exhaustive exact search (5):
     each inscribed square has side^2 <= S2max, and s < nu holds if S2max < nu_lo^2.
  5. Exhaustive squares (always for a claim s < nu, and for each certificate with --exhaustive).
     Label the vertices of a square a1, a2, a3, a4 in clockwise order (each square has such a
     labelling), with a1 = P_i + t1 d_i, a2 = P_j + t2 d_j, a3 = a2 + R(a2 - a1) and
     a4 = a1 + R(a2 - a1), R(x, y) = (y, -x). "a3 on edge k" and "a4 on edge l" are two linear
     equations and four linear inequalities in (t1, t2), with 0 <= t1, t2 <= 1. For each of the
     n^4 tuples (i, j, k, l) the solutions form a bounded convex set (empty, a point, a segment
     or a polygon). side^2 = |a2 - a1|^2 is a convex function of (t1, t2), so its maximum is at
     a vertex of that set, and each vertex is the intersection of two of the boundary lines. The
     checker computes all these points exactly, so S2max is the exact largest side^2.
The last line says whether all certificates hold.
"""
import argparse
import json
import os
import sys
from fractions import Fraction as F


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def d2(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def orient(a, b, c):
    return cross(sub(b, a), sub(c, a))


def on_seg(p, a, b):
    return (orient(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def simple(P):
    n = len(P)
    if n < 3:
        return False
    E = [(P[i], P[(i + 1) % n]) for i in range(n)]
    if any(a == b for a, b in E):
        return False
    for i in range(n):
        for j in range(i + 1, n):
            (a, b), (c, d) = E[i], E[j]
            if j == i + 1 or (i == 0 and j == n - 1):
                # adjacent edges: they share one vertex; they must not overlap
                u, v, w = (a, b, d) if j == i + 1 else (c, d, b)
                if orient(u, v, w) == 0 and (v[0] - u[0]) * (w[0] - v[0]) + (v[1] - u[1]) * (w[1] - v[1]) < 0:
                    return False
                continue
            o1, o2, o3, o4 = orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)
            if o1 * o2 < 0 and o3 * o4 < 0:
                return False
            if on_seg(c, a, b) or on_seg(d, a, b) or on_seg(a, c, d) or on_seg(b, c, d):
                return False
    return True


def pt_seg_d2(p, a, b):
    ab, ap = sub(b, a), sub(p, a)
    L = ab[0] ** 2 + ab[1] ** 2
    if L == 0:
        return ap[0] ** 2 + ap[1] ** 2
    t = ap[0] * ab[0] + ap[1] * ab[1]
    if t <= 0:
        return ap[0] ** 2 + ap[1] ** 2
    if t >= L:
        return d2(p, b)
    return cross(ap, ab) ** 2 / L


def seg_seg_d2(a, b, c, d):
    # valid for segments that do not cross; two edges of a simple polygon never cross
    return min(pt_seg_d2(a, c, d), pt_seg_d2(b, c, d), pt_seg_d2(c, a, b), pt_seg_d2(d, a, b))


def bbox_d2(a, b, c, d):
    dx = max(F(0), min(c[0], d[0]) - max(a[0], b[0]), min(a[0], b[0]) - max(c[0], d[0]))
    dy = max(F(0), min(c[1], d[1]) - max(a[1], b[1]), min(a[1], b[1]) - max(c[1], d[1]))
    return dx * dx + dy * dy


class Poly:
    def __init__(self, V):
        self.P = V
        self.n = len(V)
        self.D2 = max(d2(p, q) for p in V for q in V)
        self.r2 = self.D2 / 16

    def pt(self, k, t):
        need(0 <= k < self.n and 0 <= t <= 1, f'bad position ({k}, {t})')
        a, b = self.P[k], self.P[(k + 1) % self.n]
        return (a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]))

    def pos(self, e, k, t, s_before, s_after):
        """The forward position of (k, t) measured from the start of edge e, in [0, n + 1). On edge
        e itself, t >= s_after gives offset 0 and t <= s_before gives offset n."""
        off = (k - e) % self.n
        if off == 0:
            if t >= s_after:
                return t
            need(t <= s_before, f'position ({k}, {t}) is inside the excluded part of edge {e}')
            return self.n + t
        return off + t

    def walk_vertices(self, e, p_from, p_to):
        """The vertices strictly between forward positions p_from < p_to (from edge e)."""
        j = int(p_from) + 1
        out = []
        while j < p_to:
            out.append(self.P[(e + j) % self.n])
            j += 1
        return out

    def arc(self, e, pa, pb):
        """The sub-segments of the forward arc from position pa to position pb."""
        pts = [self.at(e, pa)]
        j = int(pa) + 1
        while j < pb:
            pts.append(self.P[(e + j) % self.n])
            j += 1
        pts.append(self.at(e, pb))
        return list(zip(pts[:-1], pts[1:]))

    def at(self, e, p):
        j = int(p)
        if j == p and j > 0:
            j -= 1
        return self.pt((e + j) % self.n, p - j)


def check_square(Q, sq):
    tup, prm = sq['edges'], [F(t) for t in sq['params']]
    a = [Q.pt(k, t) for k, t in zip(tup, prm)]
    u = sub(a[1], a[0])
    need(u != (0, 0), 'degenerate square')
    ok = False
    for R in ((u[1], -u[0]), (-u[1], u[0])):
        if (a[2] == (a[1][0] + R[0], a[1][1] + R[1])) and (a[3] == (a[0][0] + R[0], a[0][1] + R[1])):
            ok = True
    need(ok, 'the four points are not a square in this order')
    s2 = u[0] ** 2 + u[1] ** 2
    need(s2 == F(sq['s2']), 'side^2 differs from the claim')
    return s2


def check_upper(Q, up):
    e, s = up['x'][0], F(up['x'][1])
    x = Q.pt(e, s)
    ps = []
    for key in ('z1', 'y', 'z2'):
        k, t = up[key][0], F(up[key][1])
        Q.pt(k, t)
        ps.append(Q.pos(e, k, t, s, s))
    need(s < ps[0] <= ps[1] <= ps[2] < Q.n + s, 'the order x < z1 <= y <= z2 < x fails')
    for key in ('z1', 'z2'):
        need(d2(Q.pt(up[key][0], F(up[key][1])), x) >= Q.r2, f'|{key} - x| < r')
    y = Q.pt(up['y'][0], F(up['y'][1]))
    q = d2(x, y)
    need(q > 0, 'x = y')
    need(q == F(up['nu_hi2']), 'nu_hi2 differs from |x - y|^2')
    return q


def check_lower(Q, low):
    pieces = low['pieces']
    by_edge = {k: [] for k in range(Q.n)}
    nu_lo = None
    for row in pieces:
        e, s0, s1, ka, ta, kb, tb, L = row
        s0, s1, ta, tb, L = F(s0), F(s1), F(ta), F(tb), F(L)
        need(0 <= s0 < s1 <= 1, f'bad piece {row[:3]}')
        need(L >= 0, 'negative L')
        by_edge[e].append((s0, s1))
        x0, x1 = Q.pt(e, s0), Q.pt(e, s1)
        need(d2(x0, x1) < Q.r2, f'piece {row[:3]} is not shorter than r')
        Q.pt(ka, ta)
        Q.pt(kb, tb)
        pa = Q.pos(e, ka, ta, s0, s1)
        pb = Q.pos(e, kb, tb, s0, s1)
        need(s1 <= pa <= pb <= Q.n + s0, f'piece {row[:3]}: order x1 <= a <= b <= x0 fails')
        a, b = Q.pt(ka, ta), Q.pt(kb, tb)
        for c in (x0, x1):
            need(d2(a, c) <= Q.r2 and d2(b, c) <= Q.r2, f'piece {row[:3]}: a or b is outside the lens')
        for v in Q.walk_vertices(e, s1, pa) + Q.walk_vertices(e, pb, Q.n + s0):
            need(d2(v, x0) < Q.r2 and d2(v, x1) < Q.r2, f'piece {row[:3]}: a walk vertex is outside the lens')
        L2 = L * L
        for c, d in Q.arc(e, pa, pb):
            if bbox_d2(x0, x1, c, d) >= L2:
                continue
            need(seg_seg_d2(x0, x1, c, d) >= L2, f'piece {row[:3]}: the arc is nearer than L')
        nu_lo = L if nu_lo is None else min(nu_lo, L)
    for e, iv in by_edge.items():
        iv.sort()
        need(iv and iv[0][0] == 0 and iv[-1][1] == 1, f'edge {e} is not covered')
        for (u0, u1), (v0, v1) in zip(iv, iv[1:]):
            need(u1 == v0, f'edge {e}: gap or overlap at {u1}')
    need(nu_lo == F(low['nu_lo']), 'nu_lo differs from the minimum of L')
    return nu_lo


def rot(v):
    return (v[1], -v[0])


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def largest_square_side2(V):
    """The exact largest side^2 of an inscribed square, over all n^4 edge tuples (check 5)."""
    n = len(V)
    d = [sub(V[(k + 1) % n], V[k]) for k in range(n)]
    zero, one = F(0), F(1)
    box = [(one, zero, zero), (-one, zero, one), (zero, one, zero), (zero, -one, one)]
    best = zero
    for i in range(n):
        Pi, di = V[i], d[i]
        Rdi = rot(di)
        U3 = (-Rdi[0], -Rdi[1])                        # a3 = C3 + t1 U3 + t2 W3
        U4 = sub(di, Rdi)                              # a4 = C4 + t1 U4 + t2 W4
        for j in range(n):
            Pj, dj = V[j], d[j]
            Rdj = rot(dj)
            Rij = rot(sub(Pj, Pi))
            C3, W3 = add(Pj, Rij), add(dj, Rdj)
            C4, W4 = add(Pi, Rij), Rdj
            u0 = sub(Pj, Pi)                           # u = a2 - a1 = u0 - t1 d_i + t2 d_j
            for k in range(n):
                Pk, dk = V[k], d[k]
                Lk = dot(dk, dk)
                w3 = sub(C3, Pk)
                eq3 = (cross(dk, U3), cross(dk, W3), cross(dk, w3))
                in3 = (dot(U3, dk), dot(W3, dk), dot(w3, dk))
                for l in range(n):
                    Pl, dl = V[l], d[l]
                    Ll = dot(dl, dl)
                    w4 = sub(C4, Pl)
                    eq4 = (cross(dl, U4), cross(dl, W4), cross(dl, w4))
                    in4 = (dot(U4, dl), dot(W4, dl), dot(w4, dl))
                    # the inequalities c1 t1 + c2 t2 + c0 >= 0
                    ineq = box + [in3, (-in3[0], -in3[1], Lk - in3[2]), in4, (-in4[0], -in4[1], Ll - in4[2])]
                    det = eq3[0] * eq4[1] - eq3[1] * eq4[0]
                    if det != 0:
                        pts = [((-eq3[2] * eq4[1] + eq4[2] * eq3[1]) / det,
                                (-eq3[0] * eq4[2] + eq4[0] * eq3[2]) / det)]
                    else:
                        lines, empty = [], False
                        for c in (eq3, eq4):
                            if c[0] == 0 and c[1] == 0:
                                empty = empty or c[2] != 0
                            else:
                                lines.append(c)
                        if empty:
                            continue
                        lines += ineq
                        pts = []
                        for x in range(len(lines)):
                            for y in range(x + 1, len(lines)):
                                a, b = lines[x], lines[y]
                                dt = a[0] * b[1] - a[1] * b[0]
                                if dt != 0:
                                    pts.append(((-a[2] * b[1] + b[2] * a[1]) / dt,
                                                (-a[0] * b[2] + b[0] * a[2]) / dt))
                    for t1, t2 in pts:
                        if any(c1 * t1 + c2 * t2 + c0 < 0 for c1, c2, c0 in ineq):
                            continue
                        if any(c[0] * t1 + c[1] * t2 + c[2] != 0 for c in (eq3, eq4)):
                            continue
                        u = (u0[0] - t1 * di[0] + t2 * dj[0], u0[1] - t1 * di[1] + t2 * dj[1])
                        q = u[0] ** 2 + u[1] ** 2
                        if q > best:
                            best = q
    return best


def read_polygon(path):
    pts = []
    for line in open(path):
        line = line.split('#', 1)[0].strip()
        if line:
            a, b = line.split()[:2]
            pts.append((F(a), F(b)))
    return pts


def check(cert, poly_dir=None, exhaustive=False):
    V = [(F(x), F(y)) for x, y in cert['vertices']]
    if poly_dir:
        need(read_polygon(os.path.join(poly_dir, cert['polygon'])) == V, 'vertices differ from the polygon file')
    need(cert['alpha'] == '1/4', 'alpha must be 1/4')
    need(simple(V), 'the polygon is not simple')
    Q = Poly(V)
    s2 = check_square(Q, cert['square'])
    nu_hi2 = check_upper(Q, cert['upper'])
    nu_lo = check_lower(Q, cert['lower'])
    need(nu_lo * nu_lo <= nu_hi2, 'nu_lo > nu_hi')
    S2max = None
    if exhaustive or s2 < nu_hi2:
        S2max = largest_square_side2(V)
        need(S2max >= s2, 'the exhaustive search misses the square of the certificate')
    if s2 >= nu_hi2:
        dec = 's >= nu'
    elif S2max < nu_lo * nu_lo:
        dec = 's < nu'
    else:
        dec = 'undecided'
    need(dec == cert['summary']['decision'], f'the decision ({dec}) differs from the claim')
    return dict(s2=s2, nu_hi2=nu_hi2, nu_lo=nu_lo, D2=Q.D2, decision=dec, S2max=S2max,
                pieces=len(cert['lower']['pieces']))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs='+')
    ap.add_argument('--polygons', help='folder with the polygon files, to compare the vertices')
    ap.add_argument('--exhaustive', action='store_true',
                    help='also compute the exact largest square of each polygon (n^4 tuples, slow)')
    a = ap.parse_args(argv)
    good = bad = 0
    for fn in a.files:
        cert = json.load(open(fn))
        try:
            r = check(cert, a.polygons, a.exhaustive)
        except Fail as ex:
            bad += 1
            print(f'{os.path.basename(fn)}: FAILS: {ex}', flush=True)
            continue
        good += 1
        D = float(r['D2']) ** 0.5
        print(f'{cert["polygon"]}: holds; s/diam >= {float(r["s2"]) ** 0.5 / D:.9f}, '
              f'nu/diam in [{float(r["nu_lo"]) / D:.9f}, {float(r["nu_hi2"]) ** 0.5 / D:.9f}], '
              f'{r["pieces"]} pieces; {r["decision"]}'
              + ('' if r['S2max'] is None else
                 f'; exhaustive largest square: s/diam = {float(r["S2max"]) ** 0.5 / D:.9f}'
                 + (' (COUNTEREXAMPLE to s >= nu)' if r['decision'] == 's < nu' else '')), flush=True)
    print(f'{good} certificates hold, {bad} fail. All hold: {bad == 0}')
    return bad == 0


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
