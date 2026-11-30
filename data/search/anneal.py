"""Simulated annealing on s / nu, with a fixed number of steps (reproducible with a seed).

    python -m search.anneal START SEED STEPS [--nmax 24] [--mode plain|local] [--out DIR]

START: pochuev, fat, comb, rect, rooms20, lens, blob, or file:<path> (a polygon file).

Score (search.score): s = the exact largest inscribed square of the snapped polygon, nu_lower =
the float lower bound of nu with the relative tolerance 3e-3. The score s / nu_lower is a
heuristic; the best polygon of a run gets a certificate at the end (tools.certify).

Moves: one vertex (Gaussian, scale 10^-3.5 .. 10^-0.5 of the median edge), a vertex of an edge
that carries the largest square or the neck pair, a run of 2-4 vertices, the insertion and the
deletion of a vertex (at most NMAX vertices). Metropolis acceptance with a temperature that falls
linearly with the step number, and a restart from the best polygon after 1500 steps with no gain.

Mode local: the score is J = (sum of the sides of the non-local squares + the largest side of a
local square) / nu_lower. A square is local if no side is a neck pair. Each non-local square adds
at least 1 to J, and if all squares are local, J = s / nu.

The original runs had a time limit (12 minutes) instead of a number of steps, so they are not
reproduced step by step. Their best polygons are in polygons/adversary_anneal_*.txt.
"""
import argparse
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from search import families as FA  # noqa: E402
from search.score import score as score_of, to_float  # noqa: E402
from tools import certify, neck, polygon  # noqa: E402

NU_TOL = 3e-3


def start(kind, rng):
    if kind == 'pochuev':
        return FA.pochuev()
    if kind == 'fat':
        n = 14
        a = np.sort(rng.uniform(0, 2 * np.pi, n))
        r = rng.uniform(0.6, 1.0, n)
        return np.stack([r * np.cos(a), r * np.sin(a)], 1)
    if kind == 'comb':
        pts = []
        for k in range(5):
            a0 = 2 * np.pi * k / 5
            for t in np.linspace(0, 0.8, 3):
                a = a0 + t * 2 * np.pi / 5
                pts.append((0.5 * np.cos(a), 0.5 * np.sin(a)))
            a = a0 + 0.9 * 2 * np.pi / 5
            pts.append((0.28 * np.cos(a), 0.28 * np.sin(a)))
        return np.array(pts) + rng.normal(0, 1e-3, (len(pts), 2))
    if kind == 'rect':
        xs = np.linspace(0, 6, 6)
        P = np.array([(x, 0.0) for x in xs] + [(x, 1.0) for x in xs[::-1]])
        return P + rng.normal(0, 3e-3, P.shape)
    if kind == 'rooms20':
        return FA.rooms(20)
    if kind == 'lens':
        return FA.lens(9, 2.5, rng)
    if kind == 'blob':
        return FA.random_blob(16, rng, rough=0.35, modes=5)
    if kind.startswith('file:'):
        return to_float(polygon.read_polygon(kind[5:]))
    raise ValueError(kind)


def nearest_edge(P, p):
    n = len(P)
    best, arg = math.inf, 0
    for e in range(n):
        a, b = P[e], P[(e + 1) % n]
        ab = b - a
        t = np.clip((p - a) @ ab / max(1e-300, ab @ ab), 0, 1)
        d = np.linalg.norm(p - (a + t * ab))
        if d < best:
            best, arg = d, e
    return arg


def targets(sc):
    P = to_float(sc['Q'])
    big = max(sc['squares'], key=lambda q: q[1])
    edges = set(big[2])
    edges |= {nearest_edge(P, p) for p in sc['pair'] if p is not None}
    return sorted(edges)


def edge_param(P, p, e):
    a, b = P[e], P[(e + 1) % len(P)]
    return float(np.clip((p - a) @ (b - a) / ((b - a) @ (b - a)), 0, 1))


def is_neck_pair(N, x_pos, y_pos):
    """Float test: y lies on the arc [a(x), b(x)] of the neck partners of x."""
    e, s = x_pos
    E, S = np.array([e]), np.array([s])
    x0, x1, ka, ta, kb, tb, ok = N._ends(E, S, S, N.r)
    n = N.n
    off = lambda u: (u - (e + s)) % n
    ua, ub = float(ka[0] + ta[0]), float(kb[0] + tb[0])
    return off(ua) - 1e-12 <= off(y_pos[0] + y_pos[1]) <= off(ub) + 1e-12


def local_score(sc):
    P = to_float(sc['Q'])
    N = neck.Neck(P)
    tot, loc_max, nl = 0.0, 0.0, 0
    for V, s2, tup, _ in sc['squares']:
        side = math.sqrt(float(s2))
        Vf = [np.array([float(a), float(b)]) for a, b in V]
        pos = [(tup[i], edge_param(P, Vf[i], tup[i])) for i in range(4)]
        adm = any(is_neck_pair(N, pos[i], pos[(i + 1) % 4]) or is_neck_pair(N, pos[(i + 1) % 4], pos[i])
                  for i in range(4))
        if adm:
            tot += side
            nl += 1
        else:
            loc_max = max(loc_max, side)
    sc['J'] = (tot + loc_max) / sc['nu_lo']
    sc['nonlocal'] = nl
    return sc


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('start')
    ap.add_argument('seed', type=int)
    ap.add_argument('steps', type=int)
    ap.add_argument('--nmax', type=int, default=24)
    ap.add_argument('--mode', choices=['plain', 'local'], default='plain')
    ap.add_argument('--out', default=os.path.join(ROOT, 'search_out'))
    a = ap.parse_args(argv)
    rng = np.random.default_rng(a.seed)
    key = 'J' if a.mode == 'local' else 'ratio'

    def score(Q):
        r = score_of(Q, nu_tol=NU_TOL)
        if r is not None and a.mode == 'local':
            r = local_score(r)
        return r

    sc = None
    while sc is None:
        sc = score(start(a.start, rng))
    tag = a.start.replace('file:', '').replace('\\', '/').split('/')[-1].replace('.txt', '')
    print(f'start {a.start} seed {a.seed}: n = {len(sc["Q"])}, {key} = {sc[key]:.6f}', flush=True)
    cur = best = sc
    t0 = time.time()
    acc = last_gain = 0
    T0 = 0.03
    for it in range(1, a.steps + 1):
        Q = to_float(cur['Q'])
        n = len(Q)
        scale = np.median(np.linalg.norm(np.roll(Q, -1, 0) - Q, axis=1))
        u = rng.random()
        if u < 0.35:
            i = rng.integers(n)
            Q[i] += rng.normal(0, scale * 10 ** rng.uniform(-3.5, -0.5), 2)
        elif u < 0.6:
            e = int(rng.choice(targets(cur)))
            i = (e + int(rng.integers(2))) % n
            Q[i] += rng.normal(0, scale * 10 ** rng.uniform(-3.5, -0.7), 2)
        elif u < 0.8:
            i, k = rng.integers(n), rng.integers(2, 5)
            Q[[(i + j) % n for j in range(k)]] += rng.normal(0, scale * 10 ** rng.uniform(-3.5, -1), 2)
        elif u < 0.92 and n < a.nmax:
            i = rng.integers(n)
            mid = (Q[i] + Q[(i + 1) % n]) / 2 + rng.normal(0, 0.2 * np.linalg.norm(Q[(i + 1) % n] - Q[i]), 2)
            Q = np.insert(Q, i + 1, mid, axis=0)
        elif n > 6:
            Q = np.delete(Q, rng.integers(n), axis=0)
        s = score(Q)
        if s is None:
            continue
        temp = T0 * max(0.0, 1 - it / a.steps) + 1e-4
        if s[key] < cur[key] or rng.random() < math.exp(-(s[key] - cur[key]) / (temp * cur[key])):
            cur = s
            acc += 1
            if s[key] < best[key] * (1 - 1e-6):
                best = s
                last_gain = it
        if it - last_gain > 1500:
            cur = best
            last_gain = it
        if it % 250 == 0:
            print(f'  step {it} ({time.time() - t0:.0f} s): current {cur[key]:.6f}, best {best[key]:.6f} '
                  f'(n = {len(best["Q"])})', flush=True)
    os.makedirs(a.out, exist_ok=True)
    name = f'anneal_{tag}_{a.seed}{"_local" if a.mode == "local" else ""}.txt'
    polygon.write_polygon(os.path.join(a.out, name), best['Q'],
                          f'search.anneal {a.start} seed {a.seed}, {a.steps} steps, mode {a.mode}')
    c = certify.certificate(best['Q'], name)
    import json
    with open(os.path.join(a.out, name[:-4] + '.json'), 'w', newline='\n') as fh:
        json.dump(c, fh, separators=(',', ':'))
    print(f'RESULT {a.steps} steps, {acc} accepted, {time.time() - t0:.0f} s; best search score {best[key]:.6f}; '
          f'saved {name}; certificate: {c["summary"]["decision"]}', flush=True)


if __name__ == '__main__':
    main()
