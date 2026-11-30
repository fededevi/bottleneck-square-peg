"""Make the certificate of each polygon of polygons/manifest.tsv (or of the given files).

    python scripts/certify_all.py [FILE ...] [--out certificates] [--tol 1e-8]

For each polygon the script writes certificates/<name>.json (see tools/certify.py) and prints one
line: n, s/diam, the certified interval of nu/diam, an interval of s/nu and the decision. The
decision is exact: "s >= nu" means s^2 >= nu_hi^2 in rational arithmetic, for an explicit square
and an explicit neck pair. Verify the certificates with scripts/check_certificate.py. The table
is also written to certificates/summary.tsv.
"""
import argparse
import decimal
import json
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from tools import certify, polygon  # noqa: E402

decimal.getcontext().prec = 40


def sqrt_dec(q):
    return (decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator)).sqrt()


def row(name, c, secs):
    sm = c['summary']
    s2, hi2, lo = F(sm['s2']), F(sm['nu_hi2']), F(sm['nu_lo'])
    D = sqrt_dec(F(sm['D2']))
    s, hi = sqrt_dec(s2), sqrt_dec(hi2)
    lo_d = decimal.Decimal(lo.numerator) / decimal.Decimal(lo.denominator)
    r_lo = s / hi                       # s / nu >= s / nu_hi
    r_hi = s / lo_d if lo > 0 else decimal.Decimal('Infinity')
    return dict(name=name, n=sm['n'], s_over_D=s / D, nu_lo_over_D=lo_d / D, nu_hi_over_D=hi / D,
                ratio_lo=r_lo, ratio_hi=r_hi, decision=sm['decision'], pieces=len(c['lower']['pieces']),
                tol=c['lower']['branch_and_bound_tolerance'], secs=secs, s2=sm['s2'])


def fmt(r):
    close = (f' (s/nu - 1 >= {float(r["ratio_lo"] - 1):.3e})'
             if 0 <= r['ratio_lo'] - 1 < decimal.Decimal('1e-3') else '')
    return (f'{r["name"]}: n = {r["n"]}, s/diam = {r["s_over_D"]:.9f}, '
            f'nu/diam in [{r["nu_lo_over_D"]:.9f}, {r["nu_hi_over_D"]:.9f}], '
            f's/nu in [{r["ratio_lo"]:.9f}, {r["ratio_hi"]:.9f}]{close}, {r["decision"]}, '
            f'{r["pieces"]} pieces (tol {r["tol"]:g}), {r["secs"]:.1f} s')


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('files', nargs='*')
    ap.add_argument('--out', default=os.path.join(ROOT, 'certificates'))
    ap.add_argument('--tol', type=float, default=1e-8)
    a = ap.parse_args(argv)
    poly_dir = os.path.join(ROOT, 'polygons')
    if a.files:
        files = a.files
    else:
        rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(poly_dir, 'manifest.tsv'))][1:]
        files = [os.path.join(poly_dir, r[0]) for r in rows]
    os.makedirs(a.out, exist_ok=True)
    t0 = time.time()
    out = []
    for fn in files:
        name = os.path.basename(fn)
        t1 = time.time()
        P = polygon.read_polygon(fn)
        ok, why = polygon.is_simple(P)
        if not ok:
            print(f'{name}: not simple ({why}); no certificate', flush=True)
            out.append(dict(name=name, decision='not simple'))
            continue
        c = certify.certificate(P, name, rel_tol=a.tol)
        with open(os.path.join(a.out, os.path.splitext(name)[0] + '.json'), 'w', newline='\n') as fh:
            json.dump(c, fh, separators=(',', ':'))
        r = row(name, c, time.time() - t1)
        out.append(r)
        print(fmt(r), flush=True)
    with open(os.path.join(a.out, 'summary.tsv'), 'w', newline='\n') as fh:
        fh.write('polygon\tn\ts2\ts/diam\tnu_lo/diam\tnu_hi/diam\ts/nu_lo_bound\ts/nu_hi_bound\tdecision\tpieces\n')
        for r in out:
            if 'n' not in r:
                fh.write(f'{r["name"]}\t\t\t\t\t\t\t\t{r["decision"]}\t\n')
                continue
            fh.write(f'{r["name"]}\t{r["n"]}\t{r["s2"]}\t{r["s_over_D"]:.12f}\t{r["nu_lo_over_D"]:.12f}\t'
                     f'{r["nu_hi_over_D"]:.12f}\t{r["ratio_lo"]:.12f}\t{r["ratio_hi"]:.12f}\t{r["decision"]}\t'
                     f'{r["pieces"]}\n')
    dec = [r for r in out if r['decision'] == 's >= nu']
    cex = [r['name'] for r in out if r['decision'] == 's < nu']
    und = [r['name'] for r in out if r['decision'] not in ('s >= nu', 's < nu')]
    worst = min(dec, key=lambda r: r['ratio_lo']) if dec else None
    print(f'{len(out)} polygons, {time.time() - t0:.0f} s. s >= nu decided for {len(dec)}. '
          f's < nu (counterexample): {cex or "none"}. Undecided or not simple: {und or "none"}.'
          + (f' Smallest certified lower bound of s/nu: {worst["ratio_lo"]:.12f} ({worst["name"]}).' if worst else ''))


if __name__ == '__main__':
    main()
