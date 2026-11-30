"""The census: regenerate its polygons with fixed seeds, and certify s >= nu for each one.

    python -m search.census random --seed 1 --count 141 [--out DIR] [--no-certify]
    python -m search.census special
    python -m search.census saved

Sets (the same as in the census of the case procedure):
  random   the random sources, in a fixed rotation k = 1, 2, 3, ...: star (k = 1 mod 4),
           two rooms (k = 2), thin (k = 3), blob (k = 0). The original census used the seeds
           1, 2, 3 and stopped after a time limit, at k = 141, 155 and 153. With these seeds and
           counts this script makes the same polygons (the calls to numpy's Generator are in the
           same order; numpy does not promise the same stream in all future versions).
  special  P(m) for m = 20, 100, 1000, 10^4, Pochuev's 10-gon, the local families (wedges,
           hourglasses, vertex-edge necks, doors, tapered corridors, combs) and P(m) with opened
           slits.
  saved    the polygon files in search/census_saved/: the polygons of earlier searches (thin
           annealing, chamber tests, polygons that no earlier lemma explained, and the best
           polygons of the adversarial search). These were made by searches with a time limit,
           so they are stored as files.
Each polygon is snapped (search.score.prepare). A polygon that is not simple or has more than 40
vertices is skipped, as in the original census. For each other polygon the script writes the
snapped polygon file and its certificate to DIR, and verifies the certificate with the independent
checker. The last line gives the counts, the smallest certified lower bound of s/nu, and each
polygon with s < nu or an undecided ratio.
"""
import argparse
import glob
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
from search import families as FA  # noqa: E402
from search.score import prepare  # noqa: E402
from tools import certify, polygon, shapes  # noqa: E402
import check_certificate as CHK  # noqa: E402

MAX_N = 40


def random_sources(seed, count):
    rng = np.random.default_rng(seed)
    for k in range(1, count + 1):
        t = k % 4
        if t == 3:
            yield f'thin {k}', FA.thin(rng)
        elif t == 0:
            yield f'blob {k}', FA.random_blob(int(rng.integers(8, 18)), rng, rough=float(rng.uniform(0.2, 0.6)))
        elif t == 1:
            yield f'star {k}', FA.star(rng, int(rng.integers(6, 15)))
        else:
            yield f'two rooms {k}', FA.two_rooms(rng)


def special_sources():
    fl = lambda P: np.array([(float(x), float(y)) for x, y in P])
    for m in (20, 100, 1000, 10 ** 4):
        yield f'P({m})', fl(shapes.P_of(m))
    yield 'Pochuev 10-gon', fl(shapes.pochuev())
    for th in (2, 5, 10):
        yield f'wedge {th} deg', FA.wedge_triangle(th)
    for k in (0.4, 0.95, 1.0, 1.5, 3.0):
        yield f'hourglass k={k}', FA.hourglass(k)
    for k in (0.5, 1.5, 1.9, 2.5, 3.0):
        yield f'vedge k={k}', FA.vedge(k)
    for l, k in ((0.25, 3.0), (0.4, 1.5), (0.51, 2.0)):
        yield f'door l={l} k={k}', FA.door(l, k)
    for w0, w1 in ((2.0, 0.3), (1.0, 0.3), (2.0, 1.0)):
        yield f'tapered {w0}->{w1}', FA.tapered(w0, w1)
    for gap, depth in ((0.5, 0.3), (0.6, 0.1), (0.7, 0.6)):
        yield f'comb gap={gap} depth={depth}', FA.comb(gap=gap, depth=depth)
    for m in (20, 100):
        for c in (0.5, 1.0, 2.0, 4.0):
            yield f'rooms_wedge m={m} c={c}', FA.rooms_wedge(m, c)


def saved_sources():
    for f in sorted(glob.glob(os.path.join(HERE, 'census_saved', '*', '*.txt'))):
        P = polygon.read_polygon(f)
        rel = os.path.relpath(f, os.path.join(HERE, 'census_saved')).replace('\\', '/')
        yield f'saved {rel}', np.array([(float(x), float(y)) for x, y in P])


def safe(label):
    return ''.join(c if c.isalnum() or c in '.-' else '_' for c in label)


def certify_retry(Q, name, rel_tol, max_pieces, tries=10):
    """certify.certificate, retried after a pause if the computer is short of memory (on a shared
    computer another program can use all memory for a while)."""
    for k in range(tries):
        try:
            return certify.certificate(Q, name, rel_tol=rel_tol, max_pieces=max_pieces)
        except MemoryError:
            if k == tries - 1:
                raise
            print(f'{name}: out of memory, retry in 30 s', flush=True)
            time.sleep(30)


def run(src, out, tag, do_cert=True, rel_tol=1e-6, max_pieces=8000):
    os.makedirs(out, exist_ok=True)
    t0 = time.time()
    cnt = dict(generated=0, skipped=0, certified=0, decided=0)
    worst, cex, und, fails = None, [], [], []
    for label, P in src:
        cnt['generated'] += 1
        try:
            Q = prepare(P)
        except Exception as ex:                       # a degenerate random instance
            print(f'{label}: skipped ({type(ex).__name__})', flush=True)
            cnt['skipped'] += 1
            continue
        if len(Q) < 3 or len(Q) > MAX_N or not polygon.is_simple(Q)[0]:
            cnt['skipped'] += 1
            continue
        name = f'{tag}_{safe(label)}.txt'
        polygon.write_polygon(os.path.join(out, name), Q, f'{tag}: {label} (snapped to the grid 1e-9, diameter 1)')
        if not do_cert:
            print(f'{label}: n = {len(Q)}, written {name}', flush=True)
            continue
        t1 = time.time()
        c = certify_retry(Q, name, rel_tol, max_pieces)
        with open(os.path.join(out, name[:-4] + '.json'), 'w', newline='\n') as fh:
            json.dump(c, fh, separators=(',', ':'))
        try:
            r = CHK.check(c, out)
        except CHK.Fail as ex:
            fails.append(label)
            print(f'{label}: CERTIFICATE FAILS: {ex}', flush=True)
            continue
        cnt['certified'] += 1
        D = float(r['D2']) ** 0.5
        s = float(r['s2']) ** 0.5
        lo, hi = float(r['nu_lo']), float(r['nu_hi2']) ** 0.5
        ratio_lo = s / hi
        if r['decision'] == 's >= nu':
            cnt['decided'] += 1
            if worst is None or ratio_lo < worst[0]:
                worst = (ratio_lo, label)
        elif r['decision'] == 's < nu':
            cex.append(label)
        else:
            und.append(label)
        print(f'{label}: n = {len(Q)}, s/diam = {s / D:.6f}, nu/diam in [{lo / D:.6f}, {hi / D:.6f}], '
              f's/nu >= {ratio_lo:.6f}, {r["decision"]}, {r["pieces"]} pieces ({time.time() - t1:.1f} s)', flush=True)
    print(f'{tag}: {time.time() - t0:.0f} s, {cnt}. Smallest certified lower bound of s/nu: '
          + (f'{worst[0]:.7f} ({worst[1]})' if worst else '-')
          + f'. s < nu (COUNTEREXAMPLE): {cex or "none"}. Undecided: {und or "none"}. '
          f'Failed certificates: {fails or "none"}.', flush=True)
    return dict(cnt=cnt, worst=worst, cex=cex, und=und, fails=fails)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('set', choices=['random', 'special', 'saved'])
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--count', type=int, default=20)
    ap.add_argument('--out', default=None)
    ap.add_argument('--no-certify', action='store_true')
    a = ap.parse_args(argv)
    if a.set == 'random':
        src, tag = random_sources(a.seed, a.count), f'random{a.seed}'
    elif a.set == 'special':
        src, tag = special_sources(), 'special'
    else:
        src, tag = saved_sources(), 'saved'
    out = a.out or os.path.join(ROOT, 'census_out', tag)
    res = run(src, out, tag, not a.no_certify)
    return not (res['cex'] or res['und'] or res['fails'])


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
