"""The family G(m) of 16-gons: Paloviita's hub polygon H(m) with its upper-left room drawn out
into a long arm.

    python family.py M [M ...]        writes polygons/G_<M>.txt

Vertex i of G(m) is m * (x_i, y_i) + (dx_i, dy_i), with the table ROWS below (columns x, y, dx, dy).
All entries are rational, so each G(m) with rational m is an exact rational polygon.

Changes against H(m) (data/hub16.txt of Paloviita, v2.0):
  * vertex 14 -> T   = (-126 m, 6 m - 282): the end of the top side of the arm;
  * vertex 15 -> tip = (-252 m, 11/2 m - 288): the tip of the arm;
  * vertex 0  -> Bt  = (-110 m, 15): the end of the bottom side of the arm;
  * vertex 1  -> (-15, 8) instead of (15, 15): the end of the bottom side at the hub.
The arm is the chain 12 -> 13 -> 14 -> 15 -> 0 -> 1: top side 13 -> 14 (on the line of the top
wall of the room of H(m) up to O(1/m)), tip edges 14 -> 15 -> 0, bottom side 0 -> 1 (y = 15 up to
a slope of 7/(110 m + 15)). The other 12 vertices are those of H(m).
"""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))

# x, y, dx, dy
ROWS = [(-110, 0, 0, 15),           # 0  Bt: end of the bottom side of the arm
        (0, 0, -15, 8),             # 1  hub: start of the bottom side
        (0, 0, -128, -21),          # 2  hub
        (-6, 0, 39, -2),            # 3  room A
        (-6, -6, 6, 16),            # 4  room A (lower left corner)
        (0, -6, 39, 13),            # 5  room A
        (0, 0, 12, -95),            # 6  hub
        (0, 0, 41, -12),            # 7  hub
        (0, -7, 55, 4),             # 8  room B
        (6, -8, 49, -3),            # 9  room B
        (6, 0, 38, 14),             # 10 room B
        (0, 0, 71, 11),             # 11 hub
        (0, 0, -10, 101),           # 12 hub
        (0, 6, 25, 6),              # 13 arm room: corner of the right wall and the top side
        (-126, 6, 0, -282),         # 14 T: end of the top side of the arm
        (-252, F(11, 2), 0, -288)]  # 15 tip of the arm


def rows():
    return [tuple(F(v) for v in r) for r in ROWS]


def build(m):
    m = F(m)
    return [(m * x + dx, m * y + dy) for x, y, dx, dy in rows()]


def fmt(q):
    q = F(q)
    return str(q.numerator) if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def write(m, path=None):
    path = path or os.path.join(HERE, 'polygons', f'G_{m}.txt')
    with open(path, 'w', newline='\n') as fh:
        fh.write(f'# G({m}): Paloviita hub polygon H(m) with the upper-left room drawn out into an arm '
                 f'(data/scripts/family.py), m = {m}\n')
        for x, y in build(m):
            fh.write(f'{fmt(x)} {fmt(y)}\n')
    return path


if __name__ == '__main__':
    for a in sys.argv[1:]:
        print(write(a))
