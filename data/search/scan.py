"""Scan a family of the adversarial search, and certify its best polygon.

    python -m search.scan FAMILY [--limit K] [--out DIR] [--certify-all]

FAMILY is a key of search.families.FAMILIES: rooms_wedge, rooms_parallel, spiral, zigzag, lens,
beads, fractal, pochuev, rooms_island, bands, beads_scan. The families are deterministic (fixed
seeds). Each line gives the label, n, the number of squares, s/diam, nu/diam (float lower bound)
and the search score s / nu_lower. The best polygon of the family is written to DIR with its
certificate (tools.certify). With --certify-all, each polygon of the family gets a certificate.

The original scans used the same lists, with a time limit of 14 minutes for each family. A
polygon with a sliding family of squares was moved by 2e-5 diam at random there; here the exact
square finder handles sliding families, so no polygon is moved.
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from search import families as FA  # noqa: E402
from search.score import score  # noqa: E402
from tools import certify, polygon  # noqa: E402


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('family', choices=sorted(FA.FAMILIES))
    ap.add_argument('--limit', type=int, default=None, help='only the first K polygons')
    ap.add_argument('--out', default=os.path.join(ROOT, 'search_out'))
    ap.add_argument('--certify-all', action='store_true')
    a = ap.parse_args(argv)
    os.makedirs(a.out, exist_ok=True)
    t0 = time.time()
    best, count, skipped, worst_cert = None, 0, 0, None
    for i, (label, P) in enumerate(FA.FAMILIES[a.family]()):
        if a.limit is not None and i >= a.limit:
            break
        sc = None if P is None else score(P, nu_tol=1e-3)
        if sc is None:
            skipped += 1
            print(f'{label}: skipped (not simple or no square)', flush=True)
            continue
        count += 1
        line = (f'{label}: n = {len(sc["Q"])}, squares {sc["nsq"]}, s/diam = {sc["s"] / sc["D"]:.4f}, '
                f'nu/diam = {sc["nu_lo"] / sc["D"]:.4f}, score {sc["ratio"]:.4f}')
        if a.certify_all:
            c = certify.certificate(sc['Q'], label, rel_tol=1e-6, max_pieces=8000)
            line += f', certificate: {c["summary"]["decision"]}'
            if c['summary']['decision'] != 's >= nu':
                worst_cert = (worst_cert or []) + [label]
        print(line, flush=True)
        if best is None or sc['ratio'] < best[0]['ratio']:
            best = (sc, label)
    if best:
        sc, label = best
        name = f'family_{a.family}.txt'
        polygon.write_polygon(os.path.join(a.out, name), sc['Q'], f'best polygon of the family {a.family}: {label}')
        c = certify.certificate(sc['Q'], name)
        with open(os.path.join(a.out, f'family_{a.family}.json'), 'w', newline='\n') as fh:
            json.dump(c, fh, separators=(',', ':'))
        print(f'BEST {a.family}: {label}; score {sc["ratio"]:.6f}; certificate: {c["summary"]["decision"]}; '
              f'saved {name}', flush=True)
    print(f'{count} polygons scored, {skipped} skipped, {time.time() - t0:.0f} s'
          + (f'; not decided by a certificate: {worst_cert}' if a.certify_all else ''), flush=True)


if __name__ == '__main__':
    main()
