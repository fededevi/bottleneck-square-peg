"""The exact certificate of s >= nu for the two census polygons with no structural case.

    python scripts/chain_certificate.py

The case procedure covers 575 of the 577 census polygons. The two others (polygons/chain_1.txt
and chain_2.txt) are thin convex wedges with a blunt cap. They are certified by Theorem 1 of the
net chain inequality:

  Let S_0, S_1, ..., S_K be squares with vertices P1, P2, P3, P4 (P4 = P1 + J(P2 - P1) and
  P3 = P2 + J(P2 - P1), J a quarter turn), with P1(S_k) = P2(S_{k-1}). Let E be an edge of the
  polygon with outer unit normal n. The exact identity D(S) - D(S') = P3(S) - P4(S') for
  D = P4 - P1 gives

      n . D(S_0) - n . D(S_K) = sum_k [ l(P3(S_k)) - l(P4(S_{k+1})) ],

  with l the signed distance to the line of E. If P3(S_0) and each P4(S_k), k >= 1, are on E,
  and each P3(S_k), 1 <= k <= K-1, is on the outer side of E, every term is >= 0. So
  side(S_0) >= n . D(S_0) >= n . D(S_K) = dist(P1(S_K), line E).
  If the foot F of P1(S_K) on the line of E is on E, and (P1(S_K), F) is a neck pair, then
  dist(P1(S_K), line E) = |P1(S_K) - F| >= nu.

The certificate of a polygon is the list of edges that carry the vertices (polygons/
chain_certificates.json). The edges were found with the float tools of the working repository.
This script recomputes everything from the vertex file in exact rational arithmetic and checks
each hypothesis:
  S0_on_edges   : S_0 solves a 2 x 2 linear system; its four vertices lie on the four closed
                  edges, so S_0 is an inscribed square and s >= side(S_0);
  Sk_P2_on_A    : P2(S_k) on its closed edge (P1(S_k) = P2(S_{k-1}) is then on the polygon);
  Sk_P4_on_E    : P4(S_k) on the closed edge E;
  P3_outside_E  : l(P3(S_k)) >= 0 for 1 <= k <= K-1;
  foot_on_E     : the foot F of P1(S_K) on the line of E lies on E;
  P1K_inner_side: P1(S_K) is on the inner side of the line of E;
  admissible    : each of the two arcs of the polygon between P1(S_K) and F has a vertex at
                  distance >= r = diam/4 from P1(S_K) (squared distances, exact);
  side_ge_dist  : side(S_0)^2 >= |P1(S_K) - F|^2 (a test of the identity).
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from tools import neck, polygon, squares  # noqa: E402


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def mul(c, p):
    return (c * p[0], c * p[1])


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1]


def n2(p):
    return dot(p, p)


def on_edge(P, V, i):
    a, b = V[i], V[(i + 1) % len(V)]
    if cross(sub(P, a), sub(b, a)) != 0:
        return False
    t = dot(sub(P, a), sub(b, a)) / n2(sub(b, a))
    return 0 <= t <= 1


def certify(V, cert):
    """V: exact vertices. cert: dict with 'orientation' (+1: J(x, y) = (-y, x); -1: J(x, y) = (y, -x))
    and 'edges': for S_0 .. S_K the edges of P1, P2, P3, P4. Returns (checks, data)."""
    n = len(V)
    sgn = cert['orientation']
    e = cert['edges']

    def J(p):
        return (-p[1], p[0]) if sgn > 0 else (p[1], -p[0])

    iE = e[0][2]                                   # the edge of P3(S_0)
    assert all(ek[3] == iE for ek in e[1:]), 'P4(S_k) must be on E for k >= 1'
    a1, b1 = V[e[0][0]], V[(e[0][0] + 1) % n]
    a2, b2 = V[e[0][1]], V[(e[0][1] + 1) % n]
    a4, b4 = V[e[0][3]], V[(e[0][3] + 1) % n]
    a3, b3 = V[iE], V[(iE + 1) % n]

    def pts(t1, t2):
        p1 = add(a1, mul(t1, sub(b1, a1)))
        p2 = add(a2, mul(t2, sub(b2, a2)))
        jd = J(sub(p2, p1))
        return p1, p2, add(p2, jd), add(p1, jd)

    def eqs(t1, t2):
        p1, p2, p3, p4 = pts(t1, t2)
        return cross(sub(p4, a4), sub(b4, a4)), cross(sub(p3, a3), sub(b3, a3))

    # S_0: the two equations are affine in (t1, t2)
    f00, f10, f01 = eqs(Fr(0), Fr(0)), eqs(Fr(1), Fr(0)), eqs(Fr(0), Fr(1))
    M = [[f10[0] - f00[0], f01[0] - f00[0]], [f10[1] - f00[1], f01[1] - f00[1]]]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    t1 = (-f00[0] * M[1][1] + f00[1] * M[0][1]) / det
    t2 = (-M[0][0] * f00[1] + M[1][0] * f00[0]) / det
    S = [pts(t1, t2)]
    chk = dict(S0_on_edges=all(on_edge(S[0][q], V, e[0][q]) for q in range(4)))
    for k in range(1, len(e)):
        Q = S[-1][1]
        j = e[k][1]
        a, b = V[j], V[(j + 1) % n]

        def g(t):
            p2 = add(a, mul(t, sub(b, a)))
            return cross(sub(add(Q, J(sub(p2, Q))), a3), sub(b3, a3))

        g0, g1 = g(Fr(0)), g(Fr(1))
        t = -g0 / (g1 - g0)
        p2 = add(a, mul(t, sub(b, a)))
        jd = J(sub(p2, Q))
        S.append((Q, p2, add(p2, jd), add(Q, jd)))
        chk[f'S{k}_P2_on_A'] = 0 <= t <= 1
        chk[f'S{k}_P4_on_E'] = on_edge(S[-1][3], V, iE)
    # the outer side of E: for a counterclockwise polygon the outside is on the right of b3 - a3
    out_sign = -1 if polygon.signed_area2(V) > 0 else 1

    def lE(p):
        return out_sign * cross(sub(b3, a3), sub(p, a3))

    chk['P3_outside_E'] = all(lE(S[k][2]) >= 0 for k in range(1, len(S) - 1))
    PK = S[-1][0]
    dE = sub(b3, a3)
    tF = dot(sub(PK, a3), dE) / n2(dE)
    Fp = add(a3, mul(tF, dE))
    chk['foot_on_E'] = 0 <= tF <= 1
    chk['P1K_inner_side'] = lE(PK) <= 0
    r2 = polygon.diam2(V) / 16
    eK = e[-1][0]
    chk['P1K_on_its_edge'] = on_edge(PK, V, eK)
    arc1 = [V[(eK + 1 + q) % n] for q in range((iE - eK) % n)]      # the vertices from P1(S_K) to F
    arc2 = [V[(iE + 1 + q) % n] for q in range((eK - iE) % n)]      # the vertices from F to P1(S_K)
    chk['admissible'] = (any(n2(sub(v, PK)) >= r2 for v in arc1)
                         and any(n2(sub(v, PK)) >= r2 for v in arc2))
    side2 = n2(sub(S[0][1], S[0][0]))
    dist2 = n2(sub(Fp, PK))
    chk['side_ge_dist'] = side2 >= dist2
    return chk, dict(side=math.sqrt(side2), dist=math.sqrt(dist2), K=len(S) - 1, tF=float(tF), S=S)


def main():
    t0 = time.time()
    poly_dir = os.path.join(ROOT, 'polygons')
    certs = json.load(open(os.path.join(poly_dir, 'chain_certificates.json')))
    allok = True
    for fn, cert in certs.items():
        V = polygon.read_polygon(os.path.join(poly_dir, fn))
        chk, d = certify(V, cert)
        ok = all(chk.values())
        allok &= ok
        s2 = squares.all_squares(V)['largest_side2']
        lo, hi, D, x, y = neck.nu_of(V, rel_tol=1e-6)
        print(f'{fn}: K = {d["K"]}, edges of P1 P2 P3 P4 for S_0 .. S_K: {cert["edges"]}')
        print('   ' + ', '.join(f'{k} {v}' for k, v in chk.items()))
        print(f'   side(S_0) = {d["side"]:.9f}, |P1(S_K) - F| = {d["dist"]:.9f}, foot parameter {d["tF"]:.4f}')
        print(f'   all exact checks pass: {ok}; so s >= side(S_0) >= |P1(S_K) - F| >= nu.')
        print(f'   for comparison: s = {math.sqrt(s2):.9f} (exact finder), nu in [{lo:.9f}, {hi:.9f}]')
    print(f'Both certificates hold: {allok}. Time {time.time() - t0:.1f} s.')


if __name__ == '__main__':
    main()
