"""Generators of the polygons of the adversarial search and of the census.

Each function returns an (n, 2) float array (a closed polygon, either orientation). Simplicity is
tested by the caller. The random generators take a numpy Generator, so a fixed seed gives a fixed
sequence of polygons. The order of the random calls is the same as in the original search
programs, so the seeds reproduce the original polygons (see search/census.py).

Groups:
  rooms     P(m) of Paloviita with opened slits (rooms_wedge, rooms_parallel)
  bands     band, zigzag_band, spiral_band, lens
  beads     beads (disks joined by corridors)
  fractal   koch, random_blob
  Pochuev   pochuev, mirror_glue, island
  census    star, thin, two_rooms (and random_blob)
  local     wedge_triangle, tapered, hourglass, vedge, door, comb (necks of a known type)
FAMILIES maps the name of each family scan to a generator of (label, polygon).
"""
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools import shapes  # noqa: E402


def orient_ccw(P):
    P = np.asarray(P, float)
    x, y = P[:, 0], P[:, 1]
    a = np.sum(x * np.roll(y, -1) - np.roll(x, -1) * y)
    return P if a > 0 else P[::-1].copy()


def rooms(m):
    return np.array([(m * x + dx, m * y + dy) for x, y, dx, dy in shapes.ROOMS13], float)


def pochuev():
    return orient_ccw(np.array(shapes.POCHUEV, float) / 1200.0)


# --- three rooms with opened slits ----------------------------------------------------------------
def rooms_wedge(m, c):
    """P(m) with the slits opened to a wedge: they open by about 2c units at their far ends."""
    P = rooms(m)
    th = c / m
    P[0, 1] += 8 * m * th
    P[2, 1] -= 6 * m * th
    P[4, 0] -= 6 * m * th
    P[6, 0] += 7 * m * th
    return P


def rooms_parallel(m, c):
    """P(m) with the far ends of both slits moved apart by c units."""
    P = rooms(m)
    P[0, 1] += c / 2
    P[2, 1] -= c / 2
    P[4, 0] -= c / 2
    P[6, 0] += c / 2
    return P


# --- bands ----------------------------------------------------------------------------------------
def band(C, w):
    """The boundary of a band of width w around the polyline C (mitered joins, flat ends)."""
    C = np.asarray(C, float)
    t = np.diff(C, axis=0)
    t /= np.linalg.norm(t, axis=1)[:, None]
    nrm = np.stack([-t[:, 1], t[:, 0]], 1)
    left, right = [], []
    for i in range(len(C)):
        if i == 0:
            m, f = nrm[0], 1.0
        elif i == len(C) - 1:
            m, f = nrm[-1], 1.0
        else:
            m = nrm[i - 1] + nrm[i]
            m /= np.linalg.norm(m)
            f = 1.0 / max(1e-3, m @ nrm[i])
        left.append(C[i] + 0.5 * w * f * m)
        right.append(C[i] - 0.5 * w * f * m)
    return np.array(right + left[::-1])


def zigzag_band(k, beta_deg, w, seg=1.0):
    """A band of width w around a zigzag with k segments of length seg and turning angle beta."""
    b = math.radians(beta_deg) / 2
    C = [(0.0, 0.0)]
    for j in range(k):
        a = b if j % 2 == 0 else -b
        C.append((C[-1][0] + seg * math.cos(a), C[-1][1] + seg * math.sin(a)))
    return band(C, w)


def spiral_band(turns, w, gap, per_turn=28, r0=None):
    """An Archimedean spiral band: the centre line has radius r0 + (w + gap) theta / (2 pi)."""
    r0 = r0 if r0 is not None else 1.5 * (w + gap)
    th = np.linspace(0, 2 * np.pi * turns, int(per_turn * turns) + 1)
    r = r0 + (w + gap) * th / (2 * np.pi)
    return band(np.stack([r * np.cos(th), r * np.sin(th)], 1), w)


def lens(n_side, width, rng, length=10.0, jitter=0.3):
    """A long lens: random top and bottom polylines, width `width` in the middle, 0 at the ends."""
    xs_t = np.sort(rng.uniform(0, length, n_side))
    xs_b = np.sort(rng.uniform(0, length, n_side))
    prof = lambda x: np.sin(np.pi * x / length) ** 0.5
    top = [(x, 0.5 * width * prof(x) * (1 + jitter * rng.uniform(-1, 1))) for x in xs_t]
    bot = [(x, -0.5 * width * prof(x) * (1 + jitter * rng.uniform(-1, 1))) for x in xs_b]
    return np.array([(0.0, 0.0)] + bot + [(length, 0.0)] + top[::-1])


# --- beads and fractals -----------------------------------------------------------------------------
def beads(k, c, gap=0.6, per=24):
    """k disks of radius 1 in a row (centres 2 + gap apart), joined by corridors of width c < 2."""
    beta = math.asin(c / 2)
    L = 2 + gap
    pts = []
    for j in range(k):
        a0 = math.pi if j == 0 else math.pi + beta
        a1 = 2 * math.pi if j == k - 1 else 2 * math.pi - beta
        for a in np.linspace(a0, a1, per, endpoint=(j < k - 1)):
            pts.append((j * L + math.cos(a), math.sin(a)))
    for j in range(k - 1, -1, -1):
        a0 = 0.0 if j == k - 1 else beta
        a1 = math.pi if j == 0 else math.pi - beta
        for a in np.linspace(a0, a1, per, endpoint=(j > 0)):
            pts.append((j * L + math.cos(a), math.sin(a)))
    return np.array(pts)


def koch(level, rng=None, amp=1.0, flip_p=0.0, base=3):
    """A Koch curve on a regular base-gon; with rng, random bump heights and random inward bumps."""
    P = [np.array([math.cos(2 * math.pi * j / base), math.sin(2 * math.pi * j / base)]) for j in range(base)]
    P = P[::-1]
    for _ in range(level):
        Q = []
        for i in range(len(P)):
            a, b = P[i], P[(i + 1) % len(P)]
            d = b - a
            nrm = np.array([d[1], -d[0]])
            h = amp * math.sqrt(3) / 6
            if rng is not None:
                h *= rng.uniform(0.5, 1.2)
                if rng.random() < flip_p:
                    h = -h
            Q += [a, a + d / 3, a + d / 2 - h * nrm, a + 2 * d / 3]
        P = Q
    return np.array(P)


def random_blob(n, rng, rough=0.25, modes=6):
    """A star-shaped polygon r(theta) = 1 + low Fourier modes."""
    th = np.sort(rng.uniform(0, 2 * np.pi, n))
    r = np.ones(n)
    for k in range(1, modes + 1):
        r += rng.normal(0, rough / k) * np.cos(k * th + rng.uniform(0, 2 * np.pi))
    r = np.maximum(r, 0.2)
    return np.stack([r * np.cos(th), r * np.sin(th)], 1)


# --- combinations of Pochuev's 10-gon, and islands ------------------------------------------------------
def mirror_glue(P, edge, u, v, g):
    """P and its mirror image across the line of `edge`, moved out by g, joined by a doorway that is
    the part [u, v] of that edge."""
    P = orient_ccw(P)
    n = len(P)
    A, B = P[edge], P[(edge + 1) % n]
    d = (B - A) / np.linalg.norm(B - A)
    nout = np.array([d[1], -d[0]])

    def refl(p):
        q = p - A
        return A + 2 * (q @ d) * d - q + g * nout

    D1, D2 = A + u * (B - A), A + v * (B - A)
    first = [D2] + [P[(edge + 1 + j) % n] for j in range(n)] + [D1]
    second = [refl(D1)] + [refl(P[(edge - j) % n]) for j in range(n)] + [refl(D2)]
    return np.array(first + second)


def _locate(poly, p0, direction):
    bestt, out = 1e18, None
    N = len(poly)
    for e in range(N):
        a, b = poly[e], poly[(e + 1) % N]
        M = np.array([direction, a - b]).T
        if abs(np.linalg.det(M)) < 1e-14:
            continue
        t, s = np.linalg.solve(M, a - p0)
        if -1e-12 <= s <= 1 + 1e-12 and t >= 0 and t < bestt:
            bestt, out = t, (e, p0 + t * direction)
    return out


def _long_path(poly, h1, h2):
    N = len(poly)
    (e1, p1), (e2, p2) = h1, h2
    fw = [p1]
    e = e1
    while True:
        if e == e2 and (e != e1 or len(fw) > 1 or np.dot(p2 - p1, poly[(e1 + 1) % N] - poly[e1]) >= 0):
            break
        e = (e + 1) % N
        fw.append(poly[e])
    fw.append(p2)
    bw = [p1]
    e = e1
    while True:
        if e == e2 and (e != e1 or len(bw) > 1 or np.dot(p2 - p1, poly[(e1 + 1) % N] - poly[e1]) <= 0):
            break
        bw.append(poly[e])
        e = (e - 1) % N
    bw.append(p2)
    L = lambda Q: np.linalg.norm(np.diff(np.array(Q), axis=0), axis=1).sum()
    return fw if L(fw) > L(bw) else bw


def island(outer, inner_scale, inner_rot, c, edge=0, shift=(0.0, 0.0)):
    """A room `outer` with an island (a scaled, rotated copy of `outer`) joined to the wall by a
    straight corridor of width c. The curve runs along the outer wall, through the corridor,
    around the island and back. Returns None if the corridor does not fit."""
    O = orient_ccw(outer)
    cen = O.mean(0) + np.asarray(shift)
    R = np.array([[math.cos(inner_rot), -math.sin(inner_rot)], [math.sin(inner_rot), math.cos(inner_rot)]])
    I = orient_ccw((O - O.mean(0)) @ R.T * inner_scale + cen)
    n = len(O)
    Mo = (O[edge] + O[(edge + 1) % n]) / 2
    u = Mo - cen
    u /= np.linalg.norm(u)
    v = np.array([-u[1], u[0]])
    hs = []
    for sgn in (+1, -1):
        base = cen + sgn * 0.5 * c * v
        hi = _locate(I, base, u)
        ho = _locate(O, base, u)
        if hi is None or ho is None:
            return None
        hs.append((hi, ho))
    (hi_p, ho_p), (hi_m, ho_m) = hs
    return np.array(_long_path(O, ho_p, ho_m) + _long_path(I, hi_m, hi_p))


# --- random sources of the census -------------------------------------------------------------------
def star(rng, n, spike_p=0.3):
    th = np.sort(rng.uniform(0, 2 * np.pi, n))
    r = rng.uniform(0.5, 1.0, n)
    sp = rng.uniform(size=n) < spike_p
    r = np.where(sp, rng.uniform(0.05, 0.3, n), r)
    return np.stack([r * np.cos(th), r * np.sin(th)], 1)


def thin(rng):
    """A random convex polygon with 3 to 7 vertices, stretched to an aspect ratio 5 to 60, and
    sometimes bent."""
    n = int(rng.integers(3, 8))
    th = np.sort(rng.uniform(0, 2 * np.pi, n))
    P = np.stack([np.cos(th), np.sin(th)], 1) * np.array([1.0, 1.0 / rng.uniform(5, 60)])
    if rng.uniform() < 0.3:
        P[:, 1] += rng.uniform(-0.3, 0.3) * np.abs(P[:, 0] - rng.uniform(-0.5, 0.5))
    return P


def two_rooms(rng):
    """Two random blobs joined by a straight corridor of random width and length."""
    w = rng.uniform(0.05, 0.4)
    Lc = rng.uniform(0.2, 2.0)
    out = []
    for side in (-1, 1):
        B = random_blob(int(rng.integers(6, 10)), rng, rough=0.3)
        B = B[np.argsort(np.arctan2(B[:, 1], B[:, 0]))]
        B[:, 0] = side * (B[:, 0] - B[:, 0].min() if side > 0 else B[:, 0].max() - B[:, 0])
        out.append(B)
    L, R = out
    R = R + np.array([Lc / 2, 0])
    L = L - np.array([Lc / 2, 0])
    Rk = R[np.abs(R[:, 1]) > w / 2]
    Lk = L[np.abs(L[:, 1]) > w / 2]
    Rk = Rk[Rk[:, 0] > Lc / 2]
    Lk = Lk[Lk[:, 0] < -Lc / 2]
    Rb = sorted([p for p in Rk if p[1] < 0], key=lambda p: p[0])
    Rt = sorted([p for p in Rk if p[1] > 0], key=lambda p: -p[0])
    Lt = sorted([p for p in Lk if p[1] > 0], key=lambda p: -p[0])
    Lb = sorted([p for p in Lk if p[1] < 0], key=lambda p: p[0])
    P = [(-Lc / 2, -w / 2), (Lc / 2, -w / 2)] + [tuple(p) for p in Rb] + [tuple(p) for p in Rt] + \
        [(Lc / 2, w / 2), (-Lc / 2, w / 2)] + [tuple(p) for p in Lt] + [tuple(p) for p in Lb]
    return np.array(P, float)


# --- local families: necks of a known type --------------------------------------------------------------
def rooms_poly(bottom_mid, top_mid, a, k, Lc, nu=1.0):
    """Two box rooms joined by a neck. The legs have horizontal length a and slope k."""
    xb0, xb1 = bottom_mid[0][0], bottom_mid[-1][0]
    xt1, xt0 = top_mid[0][0], top_mid[-1][0]
    hb, ht = -k * a, nu + k * a
    P = [(xb0 - a - Lc, hb), (xb0 - a, hb)] + list(bottom_mid) + [(xb1 + a, hb), (xb1 + a + Lc, hb),
         (xt1 + a + Lc, ht), (xt1 + a, ht)] + list(top_mid) + [(xt0 - a, ht), (xt0 - a - Lc, ht)]
    return np.array(P, float)


def hourglass(k, a=3.0, Lc=6.0):
    return rooms_poly([(0, 0)], [(0, 1)], a, k, Lc)


def vedge(k, a=3.0, Lc=6.0):
    P = [(-a - Lc, -k * a), (-a, -k * a), (0, 0), (a, -k * a), (a + Lc, -k * a), (a + Lc, 1 + 2 * a),
         (a, 1 + 2 * a), (a, 1), (-a, 1), (-a, 1 + 2 * a), (-a - Lc, 1 + 2 * a)]
    return np.array(P, float)


def door(l, k, a=3.0, Lc=6.0):
    return rooms_poly([(-l, 0), (l, 0)], [(l, 1), (-l, 1)], a, k, Lc)


def comb(period=1.0, gap=0.5, depth=0.3, half=3.0, room=6.0, shift=0.5):
    """Walls y = 0 and y = 1 on [-half, half] with notches, and box rooms at the ends."""
    H = room / 3

    def wall(h, sgn, off):
        pts = []
        for j in range(int(np.floor(-half / period)) - 1, int(np.ceil(half / period)) + 1):
            x0 = j * period + off * period
            x1 = x0 + gap * period
            if x0 < -half + 0.2 or x1 > half - 0.2:
                continue
            pts += [(x0, h), (x0, h + sgn * depth), (x1, h + sgn * depth), (x1, h)]
        return pts
    bot = wall(0.0, -1, 0.0)
    top = wall(1.0, +1, shift)[::-1]
    P = [(-half - room, -H), (-half, -H), (-half, 0)] + bot + [(half, 0), (half, -H), (half + room, -H),
         (half + room, 1 + H), (half, 1 + H), (half, 1)] + top + [(-half, 1), (-half, 1 + H),
                                                                   (-half - room, 1 + H)]
    return np.array(P, float)


def wedge_triangle(theta_deg, Lw=10.0):
    t = np.tan(np.radians(theta_deg))
    return np.array([(0, 0), (Lw, -Lw * t), (Lw, Lw * t)], float)


def tapered(w0, w1, Lw=8.0, room=6.0):
    R = room / 2
    return np.array([(-room, -R), (0, -R), (0, -w0 / 2), (Lw, -w1 / 2), (Lw, w1 / 2), (0, w0 / 2), (0, R),
                     (-room, R)], float)


# --- the family scans of the adversarial search --------------------------------------------------------
def fam_rooms_wedge():
    for m in (100, 1000):
        for c in (0, 1 / 64, 1 / 32, 1 / 16, 1 / 8, 3 / 16, 1 / 4, 5 / 16, 3 / 8, 1 / 2, 3 / 4, 1, 2, 4):
            yield f'P({m}) wedge c = {c:.4f}', rooms_wedge(m, c)


def fam_rooms_parallel():
    for m in (100, 1000):
        for c in (0, 0.25, 0.5, 1, 1.5, 2, 3, 4, 6, 8, 12, 20, 40):
            yield f'P({m}) parallel opening c = {c}', rooms_parallel(m, c)


def fam_spiral():
    for turns in (1, 1.5, 2, 2.5):
        for w, gap in ((1, 1), (1, 0.5), (1, 2), (1, 0.25), (0.5, 1), (2, 1)):
            for per in (16, 24):
                yield f'spiral turns {turns} w {w} gap {gap} per_turn {per}', spiral_band(turns, w, gap, per)


def fam_zigzag():
    for k in (2, 3, 4, 6, 8):
        for beta in (30, 60, 90, 120, 150):
            for w in (0.1, 0.25, 0.5):
                yield f'zigzag band k {k} turn {beta} w {w}', zigzag_band(k, beta, w)


def fam_lens():
    rng = np.random.default_rng(11)
    for rep in range(60):
        for width in (0.5, 1.5, 3.0):
            yield f'lens rep {rep} width {width}/10', lens(12, width, rng)


def fam_beads():
    for k in (2, 3, 4, 5):
        for c in (0.3, 0.6, 1.0, 1.4, 1.8):
            for gap in (0.2, 0.6, 1.5):
                yield f'beads k {k} corridor {c} gap {gap}', beads(k, c, gap, per=9)


def fam_fractal():
    rng = np.random.default_rng(5)
    yield 'Koch level 1', koch(1)
    yield 'Koch level 2', koch(2)
    yield 'Koch square level 1', koch(1, base=4)
    for rep in range(40):
        yield f'random Koch level 2 rep {rep}', koch(2, rng=rng, flip_p=0.3)
    for rep in range(40):
        yield f'random Koch level 1 base 5 rep {rep}', koch(1, rng=rng, flip_p=0.4, base=5)
    for rep in range(60):
        n = int(rng.integers(24, 48))
        yield f'rough blob n {n} rep {rep}', random_blob(n, rng, rough=rng.uniform(0.1, 0.5),
                                                         modes=int(rng.integers(3, 16)))


def fam_pochuev():
    Q = pochuev()
    yield 'Pochuev 10-gon', Q
    for e in range(10):
        for u, v in ((0.1, 0.9), (0.3, 0.7), (0.45, 0.55)):
            for g in (0.0005, 0.05, 0.3):
                yield f'Pochuev mirrored on edge {e}, door [{u}, {v}], wall {g}', mirror_glue(Q, e, u, v, g)
    for e in range(10):
        for sc in (0.2, 0.3, 0.45):
            for rot in (0.0, 1.0, 2.0, 3.0, 4.0, 5.0):
                for c in (0.05, 0.2):
                    yield f'Pochuev room with Pochuev island: edge {e} scale {sc} rot {rot} corridor {c}', \
                        island(Q, sc, rot, c, edge=e)
    for m in (5, 20, 100):
        yield f'P({m})', rooms(m)


def fam_rooms_island():
    sq = np.array([(0, 0), (1, 0), (1, 1), (0, 1)], float)
    oct_ = np.array([(math.cos(2 * math.pi * k / 8), math.sin(2 * math.pi * k / 8)) for k in range(8)])
    for name, O in (('square', sq), ('octagon', oct_), ('Pochuev', pochuev())):
        for sc in (0.3, 0.5, 0.7, 0.8):
            for rot in (0.0, 0.4, 0.785):
                for c in (0.03, 0.1, 0.25):
                    for e in range(min(len(O), 4)):
                        yield f'{name} with island scale {sc} rot {rot} corridor {c} edge {e}', \
                            island(O, sc, rot, c, edge=e)
    for sc in (0.55, 0.7):
        for c in (0.05, 0.15):
            P1 = island(oct_, sc, 0.3, c, edge=0)
            if P1 is None:
                continue
            yield f'octagon, island in island scale {sc} corridor {c}', island(P1, sc, 1.1, c * sc, edge=2)


def fam_bands():
    """Rectangles and bent bands (the formula s / nu = 1 / cos(beta / 2))."""
    for L in (2, 4, 6, 10, 30):
        yield f'rectangle 1 x {L}', np.array([(0, 0), (L, 0), (L, 1), (0, 1)], float)
    for k in (2, 3, 5):
        for w in (0.01, 0.03, 0.1, 0.2):
            for b in (5, 15, 30, 45, 60, 90, 120):
                yield f'bent band k {k} w {w} turn {b}', zigzag_band(k, b, w)


def fam_beads_scan():
    """Beads near the corridor width sqrt(2)."""
    for k, gap, per in ((3, 1.5, 9), (3, 1.5, 14), (2, 3.0, 14)):
        for c in np.arange(1.30, 1.62, 0.02):
            yield f'beads k {k} gap {gap} per {per} corridor {c:.3f}', beads(k, c, gap, per=per)


FAMILIES = dict(rooms_wedge=fam_rooms_wedge, rooms_parallel=fam_rooms_parallel, spiral=fam_spiral,
                zigzag=fam_zigzag, lens=fam_lens, beads=fam_beads, fractal=fam_fractal,
                pochuev=fam_pochuev, rooms_island=fam_rooms_island, bands=fam_bands,
                beads_scan=fam_beads_scan)
