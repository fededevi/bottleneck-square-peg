# Data and scripts for the evidence

This folder lets a reader check the computations behind the sections "Evidence" and "Results by
hand" of `paper/paper.tex` and `NOTE.md`. It has the key polygons as text files, a small Python
package that computes inscribed squares and the bottleneck width, exact certificates for each
polygon, an independent checker of the certificates, and the programs of the adversarial search
and of the census.

Notation. `s` is the side of the largest inscribed square of a polygon. `nu` is the bottleneck
width `nu_{1/4}`, and `r = diam/4`. Two points `x != y` of the polygon are a *neck pair* if each
of the two arcs between `x` and `y` has a point at distance `>= r` from `x`. `nu` is the smallest
distance of a neck pair.

## What is rigorous and what is heuristic

| result | status |
|---|---|
| `s >= nu` for a polygon with a certificate that says `s >= nu` | **rigorous**: exact rational arithmetic, verified by `scripts/check_certificate.py` |
| the interval `[nu_lo, nu_hi]` in a certificate | **rigorous**: exact rational arithmetic, verified by the checker |
| `s < nu` for `paloviita_arm16.txt` | **rigorous**: the checker computes the largest square by its own exhaustive exact search |
| `s` is the largest square (all other polygons) | exact for the squares found. The candidate filter of `tools/squares.py` uses floats with a loose tolerance. The exhaustive exact search of the checker agrees on each manifest polygon with at most 26 vertices (41 of 44). The decision `s >= nu` does not need this: the square of the certificate is enough. |
| `nu` in `tools/neck.py`, `tools/check.py`, `scripts/recompute_all.py` | heuristic: float branch and bound with a safety margin, no interval arithmetic |
| the search score, the family scans, the annealing | heuristic (floats); each reported polygon is certified afterwards |
| the case classification of the census (531 structural, 44 G6, 2 chain) | heuristic, not in this folder |
| `P(m)` for all `m >= 30` (`scripts/pm_check.py`) | exact computational steps of an argument by hand |

## Contents

| path | content |
|---|---|
| `tools/polygon.py` | read and write polygon files; exact simplicity test; exact diameter |
| `tools/squares.py` | all inscribed squares of a polygon in exact rational arithmetic, with sliding families |
| `tools/neck.py` | `nu` with a lower bound and an upper bound (float branch and bound, for the search) |
| `tools/certify.py` | the certificate of a polygon: a square, a neck pair, and exact lower bounds on pieces of edges |
| `tools/shapes.py` | Pochuev's 10-gon, Paloviita's three-room polygons `P(m)` and hub 16-gons `H(m)` |
| `tools/check.py` | the float checker: prints `s`, `nu` and `s/nu` for polygon files |
| `polygons/*.txt` | 44 polygons, one vertex `x y` on each line |
| `polygons/manifest.tsv` | what each polygon is |
| `polygons/chain_certificates.json` | the data of the chain certificates of `chain_1.txt` and `chain_2.txt` |
| `certificates/*.json` | the certificate of each polygon of the manifest |
| `certificates/summary.tsv` | the certified table: `s^2` (exact), `s/diam`, the bounds of `nu/diam` and of `s/nu`, the decision |
| `scripts/certify_all.py` | makes the certificates of the manifest polygons |
| `scripts/check_certificate.py` | the independent checker of certificates (standard library only) |
| `scripts/reproduce_search.py` | regenerates the census (577 polygons) and certifies each polygon |
| `scripts/recompute_all.py` | `s`, `nu` and `s/nu` with the float checker, for each polygon of the manifest |
| `scripts/pm_check.py` | `s >= nu` for `P(m)`, for each integer `m >= 30` |
| `scripts/chain_certificate.py` | the exact certificate of the two census polygons with no structural case |
| `scripts/selftest.py` | tests of the tools (exhaustive square search, closed forms of `nu`) |
| `search/families.py` | the polygon families of the search and the random sources of the census |
| `search/score.py` | snapping to a rational grid; the search score `s / nu_lower` |
| `search/scan.py` | scans a family and certifies its best polygon |
| `search/anneal.py` | simulated annealing with a seed and a fixed number of steps |
| `search/census.py` | regenerates the census sets with fixed seeds and certifies each polygon |
| `search/census_saved/` | 113 stored polygons of earlier searches that the census uses |

## How to run

You need Python 3.8 or later and numpy (`pip install -r requirements.txt`). The exact parts use
only `fractions.Fraction` from the standard library. The checker `scripts/check_certificate.py`
uses only the standard library. Run each command from this folder (`data/`):

```sh
python scripts/check_certificate.py certificates/*.json --polygons polygons   # about 20 s
python scripts/certify_all.py           # makes the certificates again, about 90 s
python scripts/reproduce_search.py --reduced   # a short census and search, about 35 s
python scripts/reproduce_search.py      # the full census of 577 polygons, about 6 min
python scripts/selftest.py              # about 45 s
python scripts/recompute_all.py         # about 45 s
python scripts/pm_check.py              # about 30 s
python scripts/chain_certificate.py     # less than 1 s
python -m tools.check polygons/pochuev_10gon.txt --squares
```

The times are for one core of a desktop computer. The last line of each script says if all checks
pass. Add `--exhaustive` to the checker to also compute the exact largest square of each polygon
(`n^4` edge tuples; a few seconds for `n <= 16`, about 20 s for `n = 26`, too slow for `n = 54`).

## The polygon files

A polygon file has one vertex `x y` on each line. Each number is an integer, a decimal or a
fraction such as `3/7`. A line that starts with `#` is a comment. The polygon is closed. The tools
read each number exactly as a rational number. So a file describes one exact polygon, and `s` is
exact for that polygon. A similarity does not change `s/nu`, so the scale of a file is not
important.

The groups of `polygons/manifest.tsv`:

- **known** (9 files): Pochuev's 10-gon, `P(m)` for `m = 30, 100, 1000, 10000`, and Paloviita's
  hub 16-gon `H(m)` for `m = 30, 100, 1000, 10000` (`H(20)` is not simple).
- **counterexample to the sharp form** (1 file): Paloviita's 16-gon `quasi_prod_K2best_best`
  (`paloviita_arm16.txt`). It has `s < nu`.
- **sharpness** (1 file): the rectangle `10 x 1`. It has `s = nu = 1`.
- **adversary family** (9 files): the best polygon of each family of the adversarial search (rooms
  with wide doorways, islands, spirals, bent bands, lenses, beads, fractal edges, Pochuev variants).
- **adversary annealing** (11 files): the best polygon of each run of simulated annealing.
- **chain certificate** (2 files): the two census polygons that no structural case of the case
  procedure covers.
- **census sample** (11 files): a sample of the census of the case procedure. The manifest gives
  the first case that applied: BE (band end), CH (chain theorem), PE (pointed end), N3 (slab
  lemma), F (funnel) or G6 (finite check).

## The certified method

### The certificate (`tools/certify.py`)

A position `(k, t)` is the point `P_k + t (P_{k+1} - P_k)` of edge `k`, with a rational
`0 <= t <= 1`. All coordinates and parameters are rational, and each comparison of distances
compares squared distances. `D^2` (the largest squared distance of two vertices) and
`r^2 = D^2/16` are rational, so no square root is necessary. A certificate is a JSON file with the
exact vertices and three parts.

1. **The square.** Four positions on edges `(i, j, k, l)`. The four points are the vertices of a
   square in this order, with side squared `s2 > 0`. So `s^2 >= s2`.
2. **The upper bound of `nu`.** A neck pair `(x, y)` with two witnesses `z1`, `z2`. In the cyclic
   order of the polygon, `x < z1 <= y <= z2 < x`, and `|z1 - x|^2 >= r^2`, `|z2 - x|^2 >= r^2`.
   So each arc between `x` and `y` contains a witness, `(x, y)` is a neck pair, and
   `nu^2 <= nu_hi2 = |x - y|^2`. This part is a certificate that anyone can check by hand.
3. **The lower bound of `nu`.** A partition of each edge into pieces `X = [x0, x1]` with
   `|x1 - x0| < r`. For each piece, two positions `a`, `b` and a rational `L >= 0` such that:
   - each vertex strictly between `x1` and `a` (forward) has squared distance `< r^2` from `x0`
     and from `x1`, and `a` has squared distance `<= r^2` from both;
   - the same holds for the backward walk from `x0` to `b`;
   - each sub-segment of the forward arc from `a` to `b` has squared distance `>= L^2` from `X`.

   Why this gives `f(x) >= L` for each `x` in `X`: for a fixed point `z`, the distance `|z - x|` is
   a convex function of `x` on the segment `X`, so `|z - x| <= max(|z - x0|, |z - x1|)`. The
   squared distance to a fixed point is also convex along each edge. So every point of the
   polygon strictly between `x1` and `a` is at distance `< r` from `x`, and the first point
   `a(x)` after `x` with `|a(x) - x| >= r` is at or after `a`. In the same way, the last such
   point `b(x)` is at or before `b`. The points `y` that make a neck pair with `x` are exactly the
   points of the forward arc `[a(x), b(x)]`, so `|x - y| >= dist(X, arc[a, b]) >= L`. Then
   `nu >= nu_lo = min L`.

A float branch and bound (the one of `tools/neck.py`, with dyadic pieces) chooses the pieces, and
floats give first values of `a`, `b` and the neck pair. Then each number of the certificate is
computed again in exact arithmetic: the parameters of `a` and `b` are rounded inward to the grid
`2^-44` and checked exactly; `y` is the exact nearest point of the arc `[z1, z2]` to `x`; `L` is
a decimal with `L^2 <= ` the exact smallest squared distance. The default relative tolerance of
the branch and bound is `1e-8`. If the branch and bound does not converge within 80 000 piece
evaluations, the tolerance is relaxed by factors of 10. This happens for polygons with
`nu = diam/4` (fractal, blob) and for `P(1000)`, `P(10000)`, `H(10000)` and two `P(m)` variants.
The tolerance used is in each certificate.

### The checker (`scripts/check_certificate.py`)

The checker does not import the tools of this folder. It reads a certificate and checks, in
exact rational arithmetic:

0. the polygon is simple, and (with `--polygons`) its vertices are those of the polygon file;
1. the four points of the square form a square, with the claimed `s2`;
2. the order of `x, z1, y, z2`, the inequalities `|z - x|^2 >= r^2`, and `nu_hi2 = |x - y|^2`;
3. the pieces partition each edge, each piece is shorter than `r`, the lens conditions of `a`
   and `b` and of the vertices between, and `dist(X, sub-segment)^2 >= L^2` for each
   sub-segment of the arc (exactly; a bounding box test skips far sub-segments, which is exact
   too);
4. the decision: `s >= nu` if `s2 >= nu_hi2`. For a claim `s < nu`, the checker runs check 5 and
   requires `S2max < nu_lo^2`;
5. (for a claim `s < nu`, or with `--exhaustive`) the exact largest square. For each of the `n^4`
   tuples of edges `(i, j, k, l)`, the squares with clockwise vertices `a1` on edge `i`, `a2` on
   `j`, `a3` on `k`, `a4` on `l` are the solutions of two linear equations and eight linear
   inequalities in the edge parameters `(t1, t2)`. They form a bounded convex set. The side
   squared is convex in `(t1, t2)`, so its maximum is at a vertex of that set. Each vertex is the
   intersection of two boundary lines, and the checker computes all of them exactly. So `S2max`
   is the exact largest side squared, also for sliding families.

Tests. Changing one number of a certificate (a larger `L`, a later `a`, an earlier `b`, a
removed piece, a moved `y` or `z1`, a moved vertex of the square or of the polygon) makes the
checker fail. On 40 random polygons, `nu_lo` is below the minimum of `f` on 4000 sample points of
each edge, and `nu_hi` is within a relative `1e-6` of it.

## The certified results

`python scripts/certify_all.py` gives this table (also in `certificates/summary.tsv`). `s/diam`
and the bounds are rounded for display. The decision is exact.

| polygon | n | s/diam | nu/diam in | s/nu in | decision |
|---|---:|---:|---|---|---|
| pochuev_10gon | 10 | 0.209724907 | [0.173890689, 0.173890692] | [1.206073225, 1.206073235] | s >= nu |
| paloviita_P30 | 13 | 0.058270095 | [0.003454215, 0.003454216] | [16.869269375, 16.869269472] | s >= nu |
| paloviita_P100 | 13 | 0.016384406 | [0.001033213, 0.001033214] | [15.857711981, 15.857712098] | s >= nu |
| paloviita_P1000 | 13 | 0.001599571 | [0.000101399, 0.000101400] | [15.774896594, 15.774897380] | s >= nu |
| paloviita_P10000 | 13 | 0.000159579 | [0.000010121, 0.000010122] | [15.766893488, 15.766900832] | s >= nu |
| paloviita_H30 | 16 | 0.401184145 | [0.021740528, 0.021740529] | [18.453283732, 18.453283733] | s >= nu |
| paloviita_H100 | 16 | 0.296527950 | [0.007091463, 0.007091464] | [41.814777508, 41.814777509] | s >= nu |
| paloviita_H1000 | 16 | 0.002127825 | [0.000730449, 0.000730450] | [2.913035468, 2.913035469] | s >= nu |
| paloviita_H10000 | 16 | 0.000213086 | [0.000073255, 0.000073256] | [2.908791473, 2.908791474] | s >= nu |
| **paloviita_arm16** | 16 | 0.000008003 | [0.001228686, 0.001228687] | [0.006513382, 0.006513383] | **s < nu** |
| rectangle_10x1 | 4 | 0.099503719 | [0.099503719, 0.099503720] | [1.000000000, 1.000000000] | s >= nu |
| adversary_family_beads | 54 | 0.200001548 | [0.199981000, 0.199981001] | [1.000102746, 1.000102747] | s >= nu |
| adversary_family_fractal | 37 | 0.413256463 | [0.249751563, 0.250000000] | [1.653025852, 1.654670178] | s >= nu |
| adversary_family_lens | 26 | 0.049229850 | [0.044009783, 0.044009784] | [1.118611495, 1.118611503] | s >= nu |
| adversary_family_pochuev | 10 | 0.209724956 | [0.173890933, 0.173890936] | [1.206071816, 1.206071826] | s >= nu |
| adversary_family_rooms_island | 11 | 0.567852727 | [0.176759394, 0.176759395] | [3.212574512, 3.212574513] | s >= nu |
| adversary_family_rooms_parallel | 13 | 0.001599595 | [0.000101400, 0.000101401] | [15.775089996, 15.775090782] | s >= nu |
| adversary_family_rooms_wedge | 13 | 0.001599595 | [0.000101400, 0.000101401] | [15.775089996, 15.775090782] | s >= nu |
| adversary_family_spiral | 50 | 0.637453810 | [0.097505044, 0.097505045] | [6.537649538, 6.537649539] | s >= nu |
| adversary_family_zigzag | 6 | 0.052881015 | [0.051079138, 0.051079139] | [1.035276161, 1.035276162] | s >= nu |
| **adversary_anneal_fat_3** | 23 | 0.145359113 | [0.145358970, 0.145358972] | [1.000000969, 1.000000978] | s >= nu |
| **adversary_anneal_lens_7** | 24 | 0.189618372 | [0.189618229, 0.189618230] | [1.000000752, 1.000000756] | s >= nu |
| adversary_anneal_pochuev_1 | 22 | 0.220954822 | [0.220928937, 0.220928938] | [1.000117159, 1.000117160] | s >= nu |
| adversary_anneal_pochuev_2 | 21 | 0.225246728 | [0.225224900, 0.225224901] | [1.000096913, 1.000096914] | s >= nu |
| adversary_anneal_pochuev_2_6 | 24 | 0.216958686 | [0.216831646, 0.216831647] | [1.000585888, 1.000585889] | s >= nu |
| adversary_anneal_comb_4 | 22 | 0.225770411 | [0.225522441, 0.225522442] | [1.001099533, 1.001099534] | s >= nu |
| adversary_anneal_family_zigzag_5 | 11 | 0.052188698 | [0.050486765, 0.050486766] | [1.033710466, 1.033710467] | s >= nu |
| adversary_anneal_fat_33_local | 22 | 0.221920314 | [0.221877350, 0.221877351] | [1.000193634, 1.000193635] | s >= nu |
| adversary_anneal_lens_7_32_local | 20 | 0.176493835 | [0.176491478, 0.176491481] | [1.000013341, 1.000013349] | s >= nu |
| adversary_anneal_pochuev_2_31_local | 23 | 0.221553112 | [0.221483274, 0.221483275] | [1.000315316, 1.000315317] | s >= nu |
| adversary_anneal_rect_34 | 23 | 0.172132912 | [0.172126936, 0.172126937] | [1.000034712, 1.000034717] | s >= nu |
| chain_1 | 5 | 0.102654405 | [0.031812047, 0.031812048] | [3.226903395, 3.226903419] | s >= nu |
| chain_2 | 6 | 0.070621008 | [0.022989015, 0.022989016] | [3.071945695, 3.071945719] | s >= nu |
| census_BE_1 | 6 | 0.032495578 | [0.030943697, 0.030943699] | [1.050151713, 1.050151724] | s >= nu |
| census_BE_2 | 6 | 0.011001437 | [0.010250795, 0.010250796] | [1.073227617, 1.073227626] | s >= nu |
| census_BE_3 | 6 | 0.008039552 | [0.005441998, 0.005441999] | [1.477316017, 1.477316025] | s >= nu |
| census_CH | 7 | 0.011946551 | [0.007893416, 0.007893417] | [1.513482933, 1.513482949] | s >= nu |
| census_PE | 5 | 0.042398337 | [0.018042194, 0.018042195] | [2.349954582, 2.349954600] | s >= nu |
| **census_thin_BE** | 9 | 0.026618047 | [0.026618033, 0.026618034] | [1.000000499, 1.000000507] | s >= nu |
| **census_thin_N3** | 9 | 0.035808152 | [0.035808091, 0.035808092] | [1.000001680, 1.000001681] | s >= nu |
| census_chamber_F | 14 | 0.508952673 | [0.039150205, 0.039150206] | [13.000000000, 13.000000000] | s >= nu |
| census_G6_blob | 15 | 0.649431438 | [0.249757696, 0.250000000] | [2.597725751, 2.600245947] | s >= nu |
| census_G6_star_1 | 13 | 0.499867687 | [0.047085506, 0.047085508] | [10.616168729, 10.616168808] | s >= nu |
| census_G6_star_2 | 9 | 0.397297890 | [0.073381431, 0.073381432] | [5.414147424, 5.414147461] | s >= nu |

The near-equality cases are decided. The certified lower bounds of `s/nu - 1` are `4.998e-7`
(`census_thin_BE`), `7.520e-7` (`adversary_anneal_lens_7`), `9.698e-7`
(`adversary_anneal_fat_3`) and `1.681e-6` (`census_thin_N3`). For the rectangle the certificate
gives `nu_lo = nu_hi = 1 = s` exactly.

**`paloviita_arm16.txt` is a counterexample to the sharp form `s >= nu`.** The exhaustive exact
search of the checker gives the largest square `s = 1.456678048...` (`s^2` is an exact
rational in the certificate), and the certificate gives
`223.643880297 <= nu <= 223.643881117` (diameter `182018.709...`). So `s/nu < 0.006514`. So a
constant `c` with `s >= c nu` for all polygons, if it exists, is at most `0.006514`.

## The search and the census (`search/`)

The search programs of the project are here in a clean form. They use the tools of this folder.

- `search/families.py`: the family generators (P(m) with opened slits, bands, bent bands,
  spirals, lenses, beads, Koch curves, rough blobs, mirrored copies of Pochuev's 10-gon, rooms with
  islands), the random sources of the census (stars, blobs, two rooms joined by a corridor, thin
  convex polygons) and the local families of necks (wedges, hourglasses, vertex-edge necks, doors,
  tapered corridors, combs). `FAMILIES` lists the family scans.
- `search/score.py`: `prepare` moves the centroid to 0, scales to diameter 1, rounds to the grid
  `1e-9` and removes repeated and collinear vertices. `score` gives the exact squares and the
  float `nu`.
- `search/scan.py`: a family scan, with a certificate for the best polygon (or for each polygon
  with `--certify-all`).
- `search/anneal.py`: simulated annealing (modes `plain` and `local`). It has a fixed number of
  steps instead of the time limit of the original runs, so a seed gives the same run.
- `search/census.py`: the three census sets with a certificate for each polygon.

**What is reproduced exactly.** The census had 577 polygons: 434 random polygons (seeds 1, 2, 3),
32 special polygons and 111 saved polygons. `search/census.py` makes the same 434 random
polygons: with the seeds 1, 2, 3 and the counts 142, 156, 154, the labels of the polygons that
pass the filters are the same as in the logs of the original census (139, 148 and 147
polygons), and the 9 stored G6 polygons of seed 3 agree with the regenerated polygons to `1e-11`.
(The streams of numpy's `Generator` are stable in practice, but numpy does not promise this for
all future versions.) The special set gives the same 32 polygons. The 111 saved polygons came
from searches with a time limit, so they are stored as files in `search/census_saved/` (113 files;
2 have more than 40 vertices and are skipped, as in the original census). The family scans use
fixed seeds and are reproduced exactly; the original scans had a time limit of 14 minutes, and
most finished before it. The annealing runs of the paper had a time limit, so they are not
reproduced step by step; their best polygons are in `polygons/`.

**What is not ported.** The case procedure of the census (the classification into the cases BE,
CH, PE, N3, F, NC, JV, G6). It is a large program with many float heuristics. So the counts
"531 by a structural case, 44 by G6, 2 by the chain certificate" are not reproduced here. What is
reproduced and certified is the statement that each census polygon has `s >= nu`.

**Run time.** `python scripts/reproduce_search.py --reduced` took 35 s: 23 random polygons, the
32 special polygons, 10 saved polygons, 10 members of the family `zigzag` and 40 annealing steps,
65 certificates, all with `s >= nu`. The full run took about 330 s. It certifies all 577 census
polygons (139 + 148 + 147 random, 32 special, 111 saved), and each has `s >= nu`. The smallest
certified lower bound of `s/nu` in the census is `1.0000005` (`saved1/thin_best_1.txt`, the same
polygon as `census_thin_BE.txt`). See the expected output below.

## The float tools

These tools are fast, and the search uses them. `tools/squares.py` is exact for each square that
it finds. `tools/neck.py` and `tools/check.py` are not rigorous.

**Inscribed squares (`tools/squares.py`).** Label the vertices of a square `a1, a2, a3, a4` in
clockwise order, with `a1` on edge `i`, `a2` on edge `j`, `a3` on edge `k` and `a4` on edge `l`.
The edge parameters `t1, t2` of `a1` and `a2` fix the square. The conditions on `a3` and `a4` are
two linear equations in `(t1, t2)`. Step 1 solves the `n^4` systems in floats. It keeps each tuple
whose parameters are in `[-0.001, 1.001]`, and each nearly singular tuple. Step 2 solves each kept
tuple again in exact rational arithmetic. If the exact system is singular, the solutions form a
segment or a polygon in the `(t1, t2)` plane: a sliding family of squares. The side squared is a
convex function, so the largest square of the family is at an end point. The tool computes these
end points exactly. So `s` is the exact largest side, also when a sliding family exists. A square
can be lost only if the float error of step 1 is larger than `0.001`. The option `--exhaustive`
solves all `n^4` tuples exactly. `scripts/selftest.py` compares the two methods.

**The bottleneck width (`tools/neck.py`).** For a point `x`, the points `y` that make a neck pair
with `x` form one arc of the polygon, between the first and the last point at distance `>= r`
from `x`. So `nu = min_x f(x)`, with `f(x)` the distance from `x` to that arc. Each computed
`f(x)` is an upper bound of `nu`. For a short piece `X` of an edge, the distance from `X` to a
larger arc gives a lower bound of `f` on `X`. (The larger arc starts and ends outside the lens of
the two disks of radius `r` at the ends of `X`.) A branch and bound on the pieces stops when the two
bounds agree to the relative tolerance. The default tolerance is `1e-6`. The checker uses `1e-9`
when `s/nu` is close to 1. The computation uses floats with a safety margin: the radius
`r (1 - 1e-9)`, and `1e-12 diam` less on each lower bound. It is not interval arithmetic. The certificates replace it for the claims.

**The checker (`tools/check.py`).** It prints `s/nu in [s/upper, s/lower]`. "s >= nu: yes" means
`s >= upper`. "NO" means `s < lower`, which is a counterexample to the sharp form.

## What the other scripts check

### `scripts/recompute_all.py`

The float checker for each polygon of the manifest: exact simplicity, all inscribed squares
(exact), and `nu` with the float branch and bound of `tools/neck.py`. Its values agree with the
certified table above. Its bounds of `nu` are not rigorous; use the certificates for a proof.

### `scripts/pm_check.py`

The claim is: `s(P(m)) >= nu(P(m))` for each integer `m >= 30`. The proof is by hand, in three
parts. The script checks the computational step of each part.

1. **The hub square exists.** The walls `e1, e5, e8, e10` of the hub form a pinwheel. A
   first-order formula gives the positions `d*_k` of the corners of a square with one corner on
   each wall. A contraction argument (Proposition J2q) gives an error bound `delta`. If
   `theta < 1` and `delta < d*_k < L'_k - delta` for each wall, the square exists. The script
   checks this criterion in exact arithmetic for each `30 <= m <= 3000`. It checks it for all
   `m >= 400` with one rational interval enclosure in `x = 1/m`.
2. **The side of the hub square is `>= nu`.** The corners on `e1` and `e5` are adjacent. Each of the
   two arcs between `e1` and `e5` has a vertex at distance `>= r` from both walls (Lemma V'). So a
   point of `e1` and a point of `e5` always make a neck pair, and the side is `>= nu`. The script
   checks this with exact squared distances for `30 <= m <= 399`. For all `m >= 400`, it checks
   polynomial inequalities in `m`.
3. **`P(m)` is simple.** The script uses the exact test for `30 <= m <= 399`. For all real
   `m >= 400`, each of the 143 orientation determinants of the test is a polynomial of degree
   `<= 2` in `m`. Each one has a constant nonzero sign on `[400, oo)`: all coefficients of
   `p(400 + y)` have the same sign. `P(400)` is simple. So the result of the test is the same for
   each `m >= 400`.
4. **Cross-check.** For each `30 <= m <= 400`, the exact square finder finds the hub square. Its
   corners on `e1` and `e5` are adjacent, and its side is larger than the upper bound of `nu`.

The criterion of part 1 does not decide for `m < 30`. This folder makes no claim for `m < 30`.

### `scripts/chain_certificate.py`

The case procedure covers 575 of the 577 census polygons (531 by a structural case, 44 by the
finite check G6). The two other polygons, `chain_1.txt` and `chain_2.txt`, are thin convex
wedges with a blunt cap. A chain of squares `S_0, ..., S_K` stands on one wall. Two consecutive
squares share a vertex. For `D = P4 - P1`, the exact identity `D(S) - D(S') = P3(S) - P4(S')` gives
`side(S_0) >= dist(P1(S_K), line E)` when the free corners are on the outer side of an edge `E`.
If the foot `F` of `P1(S_K)` on the line of `E` is on `E`, and `(P1(S_K), F)` is a neck pair, then
`s >= side(S_0) >= |P1(S_K) - F| >= nu`.

The file `polygons/chain_certificates.json` gives the edges that carry the vertices of each square.
The script computes the squares again from the vertex file in exact rational arithmetic. Then it
checks each hypothesis. The docstring of the script lists the checks. The script also prints `s`
and `nu` for comparison.

### `scripts/selftest.py`

1. The two-step square finder and the exhaustive exact finder give the same squares on 10 small
   polygons and on `P(30)`.
2. `nu` agrees with closed forms: `nu = 1` for the rectangle `10 x 1`, and `nu = diam/4` for the
   regular 64-gon.
3. The rectangle `10 x 1` has a sliding family, and its largest side is exactly 1.

## Expected output

We got the outputs below with Python 3.13 and numpy 2.5. The times can be different on your
computer.

`python scripts/check_certificate.py certificates/*.json --polygons polygons` (selected lines and the last line):

```
adversary_anneal_fat_3.txt: holds; s/diam >= 0.145359113, nu/diam in [0.145358971, 0.145358972], 57 pieces; s >= nu
adversary_anneal_fat_33_local.txt: holds; s/diam >= 0.221920314, nu/diam in [0.221877351, 0.221877351], 139 pieces; s >= nu
adversary_anneal_lens_7.txt: holds; s/diam >= 0.189618372, nu/diam in [0.189618229, 0.189618230], 64 pieces; s >= nu
census_thin_BE.txt: holds; s/diam >= 0.026618047, nu/diam in [0.026618033, 0.026618034], 50 pieces; s >= nu
census_thin_N3.txt: holds; s/diam >= 0.035808152, nu/diam in [0.035808092, 0.035808092], 39 pieces; s >= nu
paloviita_arm16.txt: holds; s/diam >= 0.000008003, nu/diam in [0.001228686, 0.001228686], 69 pieces; s < nu; exhaustive largest square: s/diam = 0.000008003 (COUNTEREXAMPLE to s >= nu)
rectangle_10x1.txt: holds; s/diam >= 0.099503719, nu/diam in [0.099503719, 0.099503719], 36 pieces; s >= nu
44 certificates hold, 0 fail. All hold: True
```

`python scripts/reproduce_search.py` (the summary lines):

```
random1: 98 s, {'generated': 142, 'skipped': 3, 'certified': 139, 'decided': 139}. Smallest certified lower bound of s/nu: 1.0865960 (thin 51). s < nu (COUNTEREXAMPLE): none. Undecided: none. Failed certificates: none.
random2: 91 s, {'generated': 156, 'skipped': 8, 'certified': 148, 'decided': 148}. Smallest certified lower bound of s/nu: 1.1084325 (thin 71). s < nu (COUNTEREXAMPLE): none. Undecided: none. Failed certificates: none.
random3: 96 s, {'generated': 154, 'skipped': 7, 'certified': 147, 'decided': 147}. Smallest certified lower bound of s/nu: 1.1222424 (thin 3). s < nu (COUNTEREXAMPLE): none. Undecided: none. Failed certificates: none.
special: 12 s, {'generated': 35, 'skipped': 3, 'certified': 32, 'decided': 32}. Smallest certified lower bound of s/nu: 1.2060727 (Pochuev 10-gon). s < nu (COUNTEREXAMPLE): none. Undecided: none. Failed certificates: none.
saved: 33 s, {'generated': 113, 'skipped': 2, 'certified': 111, 'decided': 111}. Smallest certified lower bound of s/nu: 1.0000005 (saved saved1/thin_best_1.txt). s < nu (COUNTEREXAMPLE): none. Undecided: none. Failed certificates: none.
```

`python scripts/pm_check.py`:

```
Part 1. The hub square exists (Proposition J2q).
  exact, 30 <= m <= 3000: criterion fails for 0 values []; smallest margin 0.0610 at m = 30 (0.4 s)
  (for 8 <= m <= 29 the criterion does not decide: 22 of 22 values)
  all m >= 400: rho* in [20.0449, 22.9844], d* in [[15.5449, 18.4844], [5.54489, 8.4844], [12.5449, 15.4844], [9.54489, 12.4844]], theta <= 0.02416, delta <= 0.45756; delta < d*_k: True; d*_k < L'_k - delta: True
  all m >= 3000: rho* in [21.2976, 21.6912], d* in [[16.7976, 17.1912], [6.79761, 7.19119], [13.7976, 14.1912], [10.7976, 11.1912]], theta <= 0.00311, delta <= 0.05366; delta < d*_k: True; d*_k < L'_k - delta: True
Part 2. The side of the hub square is >= nu (Lemma V' for the walls e1, e5).
  exact, 30 <= m <= 399: fails for no m (0.2 s)
  all m >= 400 (polynomial inequalities): True
Part 3. P(m) is simple.
  exact, 30 <= m <= 399: not simple for no m (0.6 s)
  all real m >= 400: 143 orientation polynomials, each with a constant nonzero sign on [400, oo): True; P(400) exactly simple: True
Part 4 (cross-check). Exact squares and nu.
  m = 30: 1 square(s), hub square side 33.996843, nu in [2.015310, 2.015312], s/nu >= 16.8693
  m = 100: 1 square(s), hub square side 31.469394, nu in [1.984484, 1.984486], s/nu >= 15.8577
  m = 399: 1 square(s), hub square side 30.722419, nu in [1.945883, 1.945885], s/nu >= 15.7884
  m = 400: 1 square(s), hub square side 30.721808, nu in [1.945852, 1.945854], s/nu >= 15.7883
  371 values of m: hub square found with adjacent corners on e1, e5 and side >= nu, except none (24.7 s)
All checks pass: True. Total time 26 s.
```

`python scripts/chain_certificate.py`:

```
chain_1.txt: K = 2, edges of P1 P2 P3 P4 for S_0 .. S_K: [[3, 4, 0, 1], [4, 4, 0, 0], [4, 4, 0, 0]]
   S0_on_edges True, S1_P2_on_A True, S1_P4_on_E True, S2_P2_on_A True, S2_P4_on_E True, P3_outside_E True, foot_on_E True, P1K_inner_side True, P1K_on_its_edge True, admissible True, side_ge_dist True
   side(S_0) = 0.102654405, |P1(S_K) - F| = 0.089433136, foot parameter 0.7813
   all exact checks pass: True; so s >= side(S_0) >= |P1(S_K) - F| >= nu.
   for comparison: s = 0.102654405 (exact finder), nu in [0.031812025, 0.031812054]
chain_2.txt: K = 2, edges of P1 P2 P3 P4 for S_0 .. S_K: [[1, 2, 3, 4], [2, 2, 3, 3], [2, 2, 3, 3]]
   S0_on_edges True, S1_P2_on_A True, S1_P4_on_E True, S2_P2_on_A True, S2_P4_on_E True, P3_outside_E True, foot_on_E True, P1K_inner_side True, P1K_on_its_edge True, admissible True, side_ge_dist True
   side(S_0) = 0.070621008, |P1(S_K) - F| = 0.064082626, foot parameter 0.8380
   all exact checks pass: True; so s >= side(S_0) >= |P1(S_K) - F| >= nu.
   for comparison: s = 0.070621008 (exact finder), nu in [0.022989008, 0.022989018]
Both certificates hold: True. Time 0.1 s.
```

`python scripts/selftest.py`:

```
1. Two-step finder against the exhaustive exact finder
   pochuev_10gon.txt: n = 10, 1 squares from 162 candidate tuples, 1 from all 10000 tuples; same: True
   chain_1.txt: n = 5, 1 squares from 79 candidate tuples, 1 from all 625 tuples; same: True
   chain_2.txt: n = 6, 1 squares from 94 candidate tuples, 1 from all 1296 tuples; same: True
   census_PE.txt: n = 5, 1 squares from 79 candidate tuples, 1 from all 625 tuples; same: True
   census_BE_1.txt: n = 6, 1 squares from 94 candidate tuples, 1 from all 1296 tuples; same: True
   census_CH.txt: n = 7, 1 squares from 109 candidate tuples, 1 from all 2401 tuples; same: True
   census_thin_BE.txt: n = 9, 9 squares from 187 candidate tuples, 9 from all 6561 tuples; same: True
   census_G6_star_2.txt: n = 9, 5 squares from 155 candidate tuples, 5 from all 6561 tuples; same: True
   adversary_family_zigzag.txt: n = 6, 5 squares from 134 candidate tuples, 5 from all 1296 tuples; same: True
   rectangle_10x1.txt: n = 4, 2 squares from 136 candidate tuples, 2 from all 256 tuples; same: True
   P(30): n = 13, same: True
2. nu against closed forms
   rectangle 10 x 1: nu in [1.0000000000, 1.0000000000], closed form 1: True
   regular 64-gon: nu in [0.4999765, 0.5000000], diam/4 = 0.5000000; consistent: True
3. The sliding family of the rectangle
   largest side^2 = 1, sliding tuples 4: True
All tests pass: True. Time 43 s.
```

## Sources

- Pochuev's 10-gon: G. Pochuev, repository `sharp-big-peg-counterexample`, file
  `counterexample.json`.
- `P(m)`: O. Paloviita, *Inscribed squares can be small: a counterexample to the big peg
  conjecture*, preprint, 2026, https://github.com/ollipal/small-inscribed-squares. The vertex
  table was copied by hand from the preprint. No code from the source is used.
- `H(m)` and `paloviita_arm16.txt`: O. Paloviita, repository
  https://github.com/ollipal/small-inscribed-squares, tag v2.0: `data/hub16.txt` (Theorem 1) and
  the polygon `quasi_prod_K2best_best` of `quasicircles/data/polygons.txt` (the remark after the
  sharp three-point conjecture). Only the vertex tables are used.
- The other polygons come from the adversarial search and the case procedure of this project.
