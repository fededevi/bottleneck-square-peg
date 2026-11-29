"""Polygon files, exact simplicity and the diameter.

A polygon file has one vertex "x y" on each line. The numbers are integers, decimals or fractions
such as 3/7. A line that starts with '#' is a comment. The polygon is closed: the last vertex
connects to the first. Each number is read exactly as a fractions.Fraction, so a decimal file
describes one exact rational polygon.
"""
from fractions import Fraction as F


def read_polygon(path):
    pts = []
    with open(path) as fh:
        for line in fh:
            line = line.split('#', 1)[0].strip()
            if not line:
                continue
            a, b = line.split()[:2]
            pts.append((F(a), F(b)))
    return pts


def write_polygon(path, pts, comment=None):
    with open(path, 'w', newline='\n') as fh:
        if comment:
            for c in comment.splitlines():
                fh.write(f'# {c}\n')
        for x, y in pts:
            fh.write(f'{_fmt(x)} {_fmt(y)}\n')


def _fmt(q):
    q = F(q)
    if q.denominator == 1:
        return str(q.numerator)
    return f'{q.numerator}/{q.denominator}'


def to_float(pts):
    return [(float(x), float(y)) for x, y in pts]


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def _on_segment(p, a, b):
    return (orient(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def _segments_meet(a, b, c, d):
    o1, o2, o3, o4 = orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)
    if o1 * o2 < 0 and o3 * o4 < 0:
        return True
    return _on_segment(c, a, b) or _on_segment(d, a, b) or _on_segment(a, c, d) or _on_segment(b, c, d)


def is_simple(P):
    """Exact test: no zero-length edge, non-adjacent edges do not meet, adjacent edges meet only
    at their common vertex (they do not fold back). Returns (bool, reason)."""
    n = len(P)
    if n < 3:
        return False, 'fewer than 3 vertices'
    E = [(P[i], P[(i + 1) % n]) for i in range(n)]
    for i in range(n):
        if E[i][0] == E[i][1]:
            return False, f'zero-length edge {i}'
    for i in range(n):
        for j in range(i + 1, n):
            a, b = E[i]
            c, d = E[j]
            if j == i + 1 or (i == 0 and j == n - 1):
                u, v, w = (a, b, d) if j == i + 1 else (c, d, b)
                if orient(u, v, w) == 0 and ((v[0] - u[0]) * (w[0] - v[0]) + (v[1] - u[1]) * (w[1] - v[1])) < 0:
                    return False, f'edges {i}, {j} fold back'
                continue
            if _segments_meet(a, b, c, d):
                return False, f'edges {i}, {j} meet'
    return True, 'simple'


def diam2(P):
    """The exact squared diameter (the largest squared distance of two vertices)."""
    return max((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for p in P for q in P)


def signed_area2(P):
    n = len(P)
    return sum(P[i][0] * P[(i + 1) % n][1] - P[(i + 1) % n][0] * P[i][1] for i in range(n))
