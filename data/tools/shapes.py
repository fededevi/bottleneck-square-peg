"""Two known polygons with small inscribed squares.

POCHUEV : G. Pochuev's 10-gon (sharp-big-peg-counterexample, counterexample.json), integer
          coordinates. The source divides them by 1200; a common scale does not change s / nu.
P_of(m) : O. Paloviita's three-room 13-gon P(m), vertex i = (m x_i + dx_i, m y_i + dy_i), with
          the table ROOMS13 of his preprint (small-inscribed-squares).
H_of(m) : O. Paloviita's hub 16-gon H(m), vertex i = m (x_i, y_i) + (dx_i, dy_i), with the table
          HUB16 (repository small-inscribed-squares, tag v2.0, file data/hub16.txt, Theorem 1).
          H(20) is not simple.
"""
from fractions import Fraction as F

POCHUEV = [(4114, -558), (2022, 1568), (-1234, 1006), (-868, 2516), (-1089, 2814),
           (-3769, 1169), (-3459, 81), (141, -1348), (571, -1449), (1105, -485)]

# x, y, dx, dy
ROOMS13 = [(-8, 0, 0, 3), (0, 0, -3, -3), (-6, 0, 3, -1), (-6, -6, -2, 1), (0, -6, 4, -2),
           (0, 0, 3, -16), (0, -7, 7, -1), (6, -8, 8, 2), (6, 0, 5, 1), (0, 0, 9, 0),
           (0, 0, 0, 9), (0, 6, 4, 1), (-7, 6, -8, 1)]


def pochuev():
    return [(F(x), F(y)) for x, y in POCHUEV]


def P_of(m):
    m = F(m)
    return [(m * x + dx, m * y + dy) for x, y, dx, dy in ROOMS13]


# x, y, dx, dy (tag v2.0, data/hub16.txt)
HUB16 = [(-8, 0, -4, 15), (0, 0, 15, 15), (0, 0, -128, -21), (-6, 0, 39, -2), (-6, -6, 6, 16),
         (0, -6, 39, 13), (0, 0, 12, -95), (0, 0, 41, -12), (0, -7, 55, 4), (6, -8, 49, -3),
         (6, 0, 38, 14), (0, 0, 71, 11), (0, 0, -10, 101), (0, 6, 25, 6), (-7, 6, -3, -10),
         (-8, 3, 5, -3)]


def H_of(m):
    m = F(m)
    return [(m * x + dx, m * y + dy) for x, y, dx, dy in HUB16]
