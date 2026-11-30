"""Regenerate the census and samples of the adversarial search, and certify each polygon.

    python scripts/reproduce_search.py            # the full census: 577 polygons
    python scripts/reproduce_search.py --reduced  # a short run (a few minutes)

Full run:
  - census random, seeds 1, 2, 3, counts 142, 156, 154 (the 434 random polygons of the census),
  - census special (P(m), Pochuev's 10-gon, local families, P(m) with opened slits),
  - census saved (the stored polygons of earlier searches, search/census_saved/).
  Each polygon that is simple and has at most 40 vertices gets a certificate, and the independent
  checker (scripts/check_certificate.py) verifies it.
Reduced run: the first 8 random polygons of each seed, the special set, the first 10 saved
polygons, the first 10 members of the family "zigzag", and 40 steps of annealing from a random
fat 14-gon.
The output goes to census_out/ and search_out/ (not part of the repository).
"""
import argparse
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from search import anneal, census, scan  # noqa: E402

COUNTS = {1: 142, 2: 156, 3: 154}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--reduced', action='store_true')
    ap.add_argument('--only', default='random1,random2,random3,special,saved',
                    help='comma-separated sets to run (default: all)')
    a = ap.parse_args(argv)
    only = set(a.only.split(','))
    t0 = time.time()
    out = os.path.join(ROOT, 'census_out')
    results = []
    for seed, count in COUNTS.items():
        if f'random{seed}' not in only:
            continue
        results.append(census.run(census.random_sources(seed, 8 if a.reduced else count),
                                  os.path.join(out, f'random{seed}'), f'random{seed}'))
    if 'special' in only:
        results.append(census.run(census.special_sources(), os.path.join(out, 'special'), 'special'))
    if 'saved' in only:
        saved = census.saved_sources()
        if a.reduced:
            saved = itertools.islice(saved, 10)
        results.append(census.run(saved, os.path.join(out, 'saved'), 'saved'))
    if a.reduced:
        scan.main(['zigzag', '--limit', '10'])
        anneal.main(['fat', '3', '40'])
    n = sum(r['cnt']['certified'] for r in results)
    dec = sum(r['cnt']['decided'] for r in results)
    cex = [x for r in results for x in r['cex']]
    und = [x for r in results for x in r['und']]
    fails = [x for r in results for x in r['fails']]
    worst = min((r['worst'] for r in results if r['worst']), default=None)
    print(f'TOTAL: {n} polygons certified, s >= nu decided for {dec}; s < nu: {cex or "none"}; '
          f'undecided: {und or "none"}; failed certificates: {fails or "none"}; smallest certified lower '
          f'bound of s/nu: {worst[0]:.7f} ({worst[1]}); {time.time() - t0:.0f} s.' if worst else 'TOTAL: nothing run')
    return not (cex or und or fails)


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
