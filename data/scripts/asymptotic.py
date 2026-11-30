"""Exact proof, for all m >= m0, that G(m) is simple, with the list of all inscribed squares of G(m).

Method. The vertices of G(m) are affine in m. We run the exact algorithms of the checker
(tools.polygon.is_simple, and tools.squares.solve_tuple on all n^4 tuples with no float filter) on
coordinates in the ordered field Q(m) of rational functions, ordered at m = +infinity: a rational
function is positive when the leading coefficients of its numerator and its denominator have the
same sign. Each comparison (<, <=, ==, ...) and each division of the algorithms is recorded as
polynomials in m (the numerator and the denominator of the difference, or the divisor). Let m0 be
larger than each real root of each recorded nonzero polynomial. Then each comparison has the same
answer for each real m >= m0 as at infinity, and no divisor is zero. So for each m >= m0 the
algorithms take the same path and return the same squares, with coordinates given by the computed
rational functions. We bound the roots with the Fujiwara bound, checked exactly in integers, and
with --m0 more sharply with exact Sturm sequences.

    python asymptotic.py TOOLS_DIR [--tuples N]

TOOLS_DIR is the folder that contains the package `tools` (the checker). The polygon is scaled by 2
so that all coefficients are integers. A common scale does not change simplicity or the squares
(the sides are divided by 2 again in the output).
"""
import argparse
import itertools
import math
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))

RECORD = set()       # primitive polynomials (tuples of ints, low degree first, leading coeff > 0)


# ------------------------------------------------------------------ integer polynomials
def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pneg(a):
    return tuple(-x for x in a)


def pmul(a, b):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return ptrim(out)


def record(p):
    """Record a polynomial whose sign (or non-vanishing) the proof uses."""
    if len(p) <= 1:          # a constant has no root
        return
    g = 0
    for c in p:
        g = math.gcd(g, c)
    q = tuple(c // g for c in p)
    if q[-1] < 0:
        q = pneg(q)
    RECORD.add(q)


class RF:
    """n / d with integer polynomials n, d in m and d != 0, ordered at m = +infinity."""
    __slots__ = ('n', 'd')

    def __init__(self, n, d=(1,)):
        self.n, self.d = ptrim(n), ptrim(d)
        assert self.d, 'zero denominator'
        if self.d[-1] < 0:
            self.n, self.d = pneg(self.n), pneg(self.d)

    @staticmethod
    def of(x):
        if isinstance(x, RF):
            return x
        x = F(x)
        return RF((x.numerator,), (x.denominator,))

    def __add__(self, o):
        o = RF.of(o)
        if self.d == o.d:
            return RF(padd(self.n, o.n), self.d)
        return RF(padd(pmul(self.n, o.d), pmul(o.n, self.d)), pmul(self.d, o.d))

    __radd__ = __add__

    def __neg__(self):
        return RF(pneg(self.n), self.d)

    def __sub__(self, o):
        return self + (-RF.of(o))

    def __rsub__(self, o):
        return RF.of(o) - self

    def __mul__(self, o):
        o = RF.of(o)
        return RF(pmul(self.n, o.n), pmul(self.d, o.d))

    __rmul__ = __mul__

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        out = RF((1,))
        for _ in range(k):
            out = out * self
        return out

    def __truediv__(self, o):
        o = RF.of(o)
        assert o.n, 'division by the zero function'
        record(o.n)
        return RF(pmul(self.n, o.d), pmul(self.d, o.n))

    def __rtruediv__(self, o):
        return RF.of(o) / self

    def sign(self):
        record(self.n)
        record(self.d)
        if not self.n:
            return 0
        return 1 if self.n[-1] > 0 else -1

    def __eq__(self, o):
        return (self - RF.of(o)).sign() == 0

    def __ne__(self, o):
        return not self == o

    def __lt__(self, o):
        return (self - RF.of(o)).sign() < 0

    def __le__(self, o):
        return (self - RF.of(o)).sign() <= 0

    def __gt__(self, o):
        return (self - RF.of(o)).sign() > 0

    def __ge__(self, o):
        return (self - RF.of(o)).sign() >= 0

    def __hash__(self):
        return 0

    def at(self, m):
        m = F(m)
        ev = lambda p: sum(F(c) * m ** i for i, c in enumerate(p))
        return ev(self.n) / ev(self.d)

    def degrees(self):
        return len(self.n) - 1, len(self.d) - 1

    def limit(self):
        dn, dd = self.degrees()
        if not self.n or dn < dd:
            return F(0)
        if dn == dd:
            return F(self.n[-1], self.d[-1])
        return math.inf


# ------------------------------------------------------------------ root bound
def fujiwara_ok(p, B):
    """Exact check that each complex root z of p has |z| <= B, with the Fujiwara bound
    |z| <= 2 max(|a_{n-1}/a_n|, |a_{n-2}/a_n|^(1/2), ..., |a_0/(2 a_n)|^(1/n)):
    it is enough that |a_{n-i}| (2/B)^i <= |a_n| for i < n and |a_0| 2 (2/B)^n <= |a_n|."""
    n = len(p) - 1
    an = abs(p[-1])
    for i in range(1, n + 1):
        lhs = abs(p[n - i]) * 2 ** i * (2 if i == n else 1)
        if lhs > an * B ** i:
            return False
    return True


def fujiwara_float(p):
    n = len(p) - 1
    an = abs(p[-1])
    best = 0.0
    for i in range(1, n + 1):
        c = abs(p[n - i]) / an / (2 if i == n else 1)
        if c:
            best = max(best, math.exp(math.log(c) / i))
    return 2 * best


def _prem(a, b):
    """Remainder of a by b, with Fraction coefficients (lists, low degree first)."""
    a = list(a)
    while len(a) >= len(b) and any(a):
        c = a[-1] / b[-1]
        k = len(a) - len(b)
        for i, x in enumerate(b):
            a[i + k] -= c * x
        a.pop()
        while a and a[-1] == 0:
            a.pop()
    return a


def sturm_roots_above(p, T):
    """The number of distinct real roots of p in (T, +infinity), exactly (Sturm's theorem).
    Requires p(T) != 0."""
    p = [F(c) for c in p]
    seq = [p, [i * c for i, c in enumerate(p)][1:]]
    while len(seq[-1]) > 1:
        r = _prem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    ev = lambda q, x: sum(c * x ** i for i, c in enumerate(q))
    assert ev(p, F(T)) != 0

    def changes(vals):
        vals = [v for v in vals if v != 0]
        return sum(1 for u, v in zip(vals, vals[1:]) if (u > 0) != (v > 0))
    at_T = changes([ev(q, F(T)) for q in seq])
    at_inf = changes([q[-1] for q in seq])
    return at_T - at_inf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('tools_dir', nargs='?', default=os.path.dirname(HERE))
    ap.add_argument('--tuples', type=int, default=0, help='only the first N tuples (a test)')
    ap.add_argument('--m0', type=int, default=0,
                    help='also prove with Sturm sequences that no recorded polynomial has a root > m0')
    a = ap.parse_args()
    sys.path.insert(0, a.tools_dir)
    sys.path.insert(0, HERE)
    from tools import polygon, squares
    import family

    # vertex = m (x, y) + (dx, dy), scaled by 2 to integer coefficients
    P = []
    for x, y, dx, dy in family.rows():
        vals = [2 * x, 2 * y, 2 * dx, 2 * dy]
        assert all(v.denominator == 1 for v in vals)
        P.append((RF((int(vals[2]), int(vals[0]))), RF((int(vals[3]), int(vals[1])))))
    n = len(P)
    t0 = time.time()
    simple, why = polygon.is_simple(P)
    print(f'simple for all large m: {simple} ({why})', flush=True)
    found = []
    tuples = list(itertools.product(range(n), repeat=4))
    if a.tuples:
        tuples = tuples[:a.tuples]
    for c, tup in enumerate(tuples):
        found += squares.solve_tuple(P, tup)
        if c % 8192 == 8191:
            print(f'  {c + 1} tuples, {len(found)} solutions, {len(RECORD)} polynomials, '
                  f'{time.time() - t0:.0f} s', flush=True)
    # distinct squares: equal vertex sets, compared exactly in Q(m)
    distinct = []
    for q in found:
        same = lambda r: all(any(p[0] == w[0] and p[1] == w[1] for w in r[0]) for p in q[0])
        if not any(same(r) for r in distinct):
            distinct.append(q)
    print(f'\n{len(found)} solutions from {len(tuples)} tuples, {len(distinct)} distinct squares:')
    S2 = []
    for V, s2, t, sl in distinct:
        lim = s2.limit()
        dn, dd = s2.degrees()
        side_lim = math.sqrt(lim) / 2 if lim != math.inf else math.inf
        print(f'  edges {t}, sliding family: {sl}; side^2 has degrees {dn}/{dd}; side of G(m) '
              f'-> {side_lim:.9f} as m -> infinity; side at m = 1000: {math.sqrt(s2.at(1000)) / 2:.9f}')
        S2.append(s2)
    bounded = all(s.limit() != math.inf for s in S2)
    print(f'each square stays bounded as m -> infinity: {bounded}')
    # uniform bound: side of G(m) < 69, i.e. (2 * 69)^2 - side^2 > 0 at infinity (recorded)
    for s2 in S2:
        assert (RF.of(4 * 69 ** 2) - s2).sign() > 0
    polys = sorted(RECORD)
    Bf = max(fujiwara_float(p) for p in polys)
    B = int(Bf * 1.01) + 2
    assert all(fujiwara_ok(p, B) for p in polys)
    worst = max(polys, key=fujiwara_float)
    print(f'{len(polys)} distinct polynomials recorded, maximal degree {max(len(p) - 1 for p in polys)}; '
          f'each real root is at most {B} (Fujiwara bound, checked exactly). '
          f'The bound comes from the polynomial {worst}.')
    if a.m0:
        # the smallest integer M >= a.m0 such that no recorded polynomial has a real root > M - 1/2
        T = a.m0
        hard = [p for p in polys if fujiwara_float(p) * 1.01 + 2 > T - F(1, 2)]
        M = T
        for p in hard:
            if sturm_roots_above(p, M - F(1, 2)) == 0:
                continue
            lo, hi = M, int(fujiwara_float(p) * 1.01) + 3     # no root > hi - 1/2
            assert sturm_roots_above(p, hi - F(1, 2)) == 0
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if sturm_roots_above(p, mid - F(1, 2)) == 0:
                    hi = mid
                else:
                    lo = mid
            M = hi
        assert all(sturm_roots_above(p, M - F(1, 2)) == 0 for p in hard)
        print(f'Sturm: {len(hard)} polynomials have a Fujiwara bound above {T}; with exact Sturm '
              f'counts no recorded polynomial has a real root above {M} - 1/2.')
        B = M
    print(f'RESULT: for each real m >= {B}, G(m) is simple: {simple}; its inscribed squares are '
          f'exactly the {len(distinct)} squares above, and each has side < 69.')
    print(f'time {time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
