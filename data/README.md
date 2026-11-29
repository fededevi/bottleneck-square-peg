# Data and scripts for the evidence

This folder lets a reader check the computations behind the sections "Evidence" and "Results by
hand" of `paper/paper.tex` and `NOTE.md`. It has the key polygons as text files, a small Python
package that computes inscribed squares and the bottleneck width, and four scripts.

Notation. `s` is the side of the largest inscribed square of a polygon. `nu` is the bottleneck
width `nu_{1/4}`, and `r = diam/4`. Two points `x != y` of the polygon are a *neck pair* if each
of the two arcs between `x` and `y` has a point at distance `>= r` from `x`. `nu` is the smallest
distance of a neck pair.

## Contents

| path | content |
|---|---|
| `tools/polygon.py` | read and write polygon files; exact simplicity test; exact diameter |
| `tools/squares.py` | all inscribed squares of a polygon in exact rational arithmetic, with sliding families |
| `tools/neck.py` | `nu` with a lower bound and an upper bound (branch and bound) |
| `tools/shapes.py` | Pochuev's 10-gon and Paloviita's three-room polygons `P(m)` |
| `tools/check.py` | the command line checker: prints `s`, `nu` and `s/nu` for polygon files |
| `polygons/*.txt` | 39 polygons, one vertex `x y` on each line |
| `polygons/manifest.tsv` | what each polygon is |
| `polygons/chain_certificates.json` | the data of the chain certificates of `chain_1.txt` and `chain_2.txt` |
| `scripts/recompute_all.py` | `s`, `nu` and `s/nu` for each polygon of the manifest |
| `scripts/pm_check.py` | `s >= nu` for `P(m)`, for each integer `m >= 30` |
| `scripts/chain_certificate.py` | the exact certificate of the two census polygons with no structural case |
| `scripts/selftest.py` | tests of the tools (exhaustive square search, closed forms of `nu`) |

## How to run

You need Python 3.8 or later and numpy (`pip install -r requirements.txt`). The exact parts use
only `fractions.Fraction` from the standard library. Run each command from this folder (`data/`):

```sh
python scripts/selftest.py              # about 45 s
python scripts/recompute_all.py         # about 35 s
python scripts/pm_check.py              # about 30 s
python scripts/chain_certificate.py     # less than 1 s
python -m tools.check polygons/pochuev_10gon.txt --squares
```

The times are for one core of a desktop computer. The last line of each script says if all checks
pass.

## The polygon files

A polygon file has one vertex `x y` on each line. Each number is an integer, a decimal or a
fraction such as `3/7`. A line that starts with `#` is a comment. The polygon is closed. The tools
read each number exactly as a rational number. So a file describes one exact polygon, and `s` is
exact for that polygon. A similarity does not change `s/nu`, so the scale of a file is not
important.

The groups of `polygons/manifest.tsv`:

- **known** (5 files): Pochuev's 10-gon, and `P(m)` for `m = 30, 100, 1000, 10000`.
- **sharpness** (1 file): the rectangle `10 x 1`. It has `s = nu = 1`. So the constant of the sharp
  form cannot be larger than 1.
- **adversary family** (9 files): the best polygon of each family of the adversarial search (rooms
  with wide doorways, islands, spirals, bent bands, lenses, beads, fractal edges, Pochuev variants).
- **adversary annealing** (11 files): the best polygon of each run of simulated annealing.
- **chain certificate** (2 files): the two census polygons that no structural case of the case
  procedure covers.
- **census sample** (11 files): a sample of the census of the case procedure. The manifest gives
  the first case that applied: BE (band end), CH (chain theorem), PE (pointed end), N3 (slab
  lemma), F (funnel) or G6 (finite check).

## What the tools compute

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
`r (1 - 1e-9)`, and `1e-12 diam` less on each lower bound. It is not interval arithmetic.

**The checker (`tools/check.py`).** It prints `s/nu in [s/upper, s/lower]`. "s >= nu: yes" means
`s >= upper`. "NO" means `s < lower`, which is a counterexample to the sharp form.

## What each script checks

### `scripts/recompute_all.py`

For each polygon of the manifest, the script computes the exact simplicity, all inscribed squares
(exact), and `nu` with its two bounds. It gives the smallest upper bound of `s/nu`, each polygon
that is not simple or has `s < nu`, and each polygon where the bounds do not decide.

The output agrees with these claims:

- No polygon has `s < nu`. The smallest ratio is 1. It occurs for the rectangle (`s = nu`). The
  annealed polygons `fat_3` and `lens_7` have `s/nu - 1 = 9.7e-7` and `7.5e-7`. The census polygon
  `census_thin_BE` has `s/nu - 1 = 5.0e-7`.
- Pochuev's 10-gon has `s/nu = 1.206`.
- `P(m)` has `s/nu` near 16 (15.77 for `m = 10000`).
- The best values of the families: rooms with an island 3.21, spirals 6.54, bent bands 1.035,
  lenses 1.119, beads 1.0001, fractal edges 1.653.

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

## What this folder does not contain

- **The case procedure** that classifies the 577 census polygons (531 by a structural case, 44 by
  the finite check G6, 2 by the chain certificate). It is a large program with many float
  heuristics. This folder has a sample of the census and the exact certificate of the 2 polygons
  with no structural case. The counts come from the logs of the census runs: 31 + 58 + 22 saved
  polygons, 139 + 148 + 147 random polygons and 32 special polygons give 577. The structural cases
  give 29 + 58 + 22 + 126 + 126 + 138 + 32 = 531, and G6 alone gives 13 + 22 + 9 = 44.
- **The search programs** (the families and the simulated annealing). The best polygons that they
  found are in `polygons/`.
- **Proofs.** The scripts check the computational steps. The arguments by hand (Proposition J2q,
  Lemma V', the chain identity) are in the paper and in `NOTE.md`. Lean does not check them.

## Expected output

We got the outputs below with Python 3.13 and numpy 2.5. The times in parentheses can be different
on your computer.

`python scripts/recompute_all.py`:

```
pochuev_10gon.txt: n = 10, simple = True, squares = 1, s/diam = 0.209725, nu/diam in [0.173891, 0.173891], s/nu in [1.206073, 1.206074], s >= nu: yes  (0.0 s)
paloviita_P30.txt: n = 13, simple = True, squares = 1, s/diam = 0.058270, nu/diam in [0.003454, 0.003454], s/nu in [16.869268, 16.869283], s >= nu: yes  (0.1 s)
paloviita_P100.txt: n = 13, simple = True, squares = 1, s/diam = 0.016384, nu/diam in [0.001033, 0.001033], s/nu in [15.857708, 15.857721], s >= nu: yes  (0.1 s)
paloviita_P1000.txt: n = 13, simple = True, squares = 1, s/diam = 0.001600, nu/diam in [0.000101, 0.000101], s/nu in [15.774892, 15.774906], s >= nu: yes  (0.1 s)
paloviita_P10000.txt: n = 13, simple = True, squares = 1, s/diam = 0.000160, nu/diam in [0.000010, 0.000010], s/nu in [15.766893, 15.766902], s >= nu: yes  (0.4 s)
rectangle_10x1.txt: n = 4, simple = True, squares = 1, sliding families 4, s/diam = 0.099504, nu/diam in [0.099504, 0.099504], s/nu in [1.000000, 1.000000] (s/nu - 1 >= 0.00e+00), s >= nu: yes  (0.0 s)
adversary_family_beads.txt: n = 54, simple = True, squares = 5, s/diam = 0.200002, nu/diam in [0.199981, 0.199981], s/nu in [1.000103, 1.000103] (s/nu - 1 >= 1.03e-04), s >= nu: yes  (1.1 s)
adversary_family_fractal.txt: n = 37, simple = True, squares = 1, s/diam = 0.413256, nu/diam in [0.249985, 0.250000], s/nu in [1.653026, 1.653126], s >= nu: yes  (20.0 s)
adversary_family_lens.txt: n = 26, simple = True, squares = 9, s/diam = 0.049230, nu/diam in [0.044010, 0.044010], s/nu in [1.118611, 1.118612], s >= nu: yes  (0.1 s)
adversary_family_pochuev.txt: n = 10, simple = True, squares = 1, s/diam = 0.209725, nu/diam in [0.173891, 0.173891], s/nu in [1.206072, 1.206073], s >= nu: yes  (0.1 s)
adversary_family_rooms_island.txt: n = 11, simple = True, squares = 15, s/diam = 0.567853, nu/diam in [0.176759, 0.176759], s/nu in [3.212575, 3.212575], s >= nu: yes  (0.1 s)
adversary_family_rooms_parallel.txt: n = 13, simple = True, squares = 1, s/diam = 0.001600, nu/diam in [0.000101, 0.000101], s/nu in [15.775085, 15.775100], s >= nu: yes  (0.1 s)
adversary_family_rooms_wedge.txt: n = 13, simple = True, squares = 1, s/diam = 0.001600, nu/diam in [0.000101, 0.000101], s/nu in [15.775085, 15.775100], s >= nu: yes  (0.1 s)
adversary_family_spiral.txt: n = 50, simple = True, squares = 71, s/diam = 0.637454, nu/diam in [0.097505, 0.097505], s/nu in [6.537650, 6.537650], s >= nu: yes  (0.9 s)
adversary_family_zigzag.txt: n = 6, simple = True, squares = 5, s/diam = 0.052881, nu/diam in [0.051079, 0.051079], s/nu in [1.035276, 1.035276], s >= nu: yes  (0.0 s)
adversary_anneal_fat_3.txt: n = 23, simple = True, squares = 1, s/diam = 0.145359, nu/diam in [0.145359, 0.145359], s/nu in [1.000001, 1.000001] (s/nu - 1 >= 9.71e-07), s >= nu: yes  (0.1 s)
adversary_anneal_lens_7.txt: n = 24, simple = True, squares = 5, s/diam = 0.189618, nu/diam in [0.189618, 0.189618], s/nu in [1.000001, 1.000001] (s/nu - 1 >= 7.53e-07), s >= nu: yes  (0.1 s)
adversary_anneal_pochuev_1.txt: n = 22, simple = True, squares = 1, s/diam = 0.220955, nu/diam in [0.220929, 0.220929], s/nu in [1.000117, 1.000117] (s/nu - 1 >= 1.17e-04), s >= nu: yes  (0.1 s)
adversary_anneal_pochuev_2.txt: n = 21, simple = True, squares = 5, s/diam = 0.225247, nu/diam in [0.225225, 0.225225], s/nu in [1.000097, 1.000097] (s/nu - 1 >= 9.69e-05), s >= nu: yes  (0.1 s)
adversary_anneal_pochuev_2_6.txt: n = 24, simple = True, squares = 1, s/diam = 0.216959, nu/diam in [0.216832, 0.216832], s/nu in [1.000586, 1.000586] (s/nu - 1 >= 5.86e-04), s >= nu: yes  (0.1 s)
adversary_anneal_comb_4.txt: n = 22, simple = True, squares = 1, s/diam = 0.225770, nu/diam in [0.225522, 0.225522], s/nu in [1.001100, 1.001100], s >= nu: yes  (0.1 s)
adversary_anneal_family_zigzag_5.txt: n = 11, simple = True, squares = 5, s/diam = 0.052189, nu/diam in [0.050487, 0.050487], s/nu in [1.033710, 1.033710], s >= nu: yes  (0.0 s)
adversary_anneal_fat_33_local.txt: n = 22, simple = True, squares = 1, s/diam = 0.221920, nu/diam in [0.221877, 0.221877], s/nu in [1.000194, 1.000194] (s/nu - 1 >= 1.94e-04), s >= nu: yes  (0.1 s)
adversary_anneal_lens_7_32_local.txt: n = 20, simple = True, squares = 1, s/diam = 0.176494, nu/diam in [0.176491, 0.176491], s/nu in [1.000013, 1.000013] (s/nu - 1 >= 1.33e-05), s >= nu: yes  (0.1 s)
adversary_anneal_pochuev_2_31_local.txt: n = 23, simple = True, squares = 1, s/diam = 0.221553, nu/diam in [0.221483, 0.221483], s/nu in [1.000315, 1.000315] (s/nu - 1 >= 3.15e-04), s >= nu: yes  (0.1 s)
adversary_anneal_rect_34.txt: n = 23, simple = True, squares = 3, s/diam = 0.172133, nu/diam in [0.172127, 0.172127], s/nu in [1.000035, 1.000035] (s/nu - 1 >= 3.47e-05), s >= nu: yes  (0.1 s)
chain_1.txt: n = 5, simple = True, squares = 1, s/diam = 0.102654, nu/diam in [0.031812, 0.031812], s/nu in [3.226903, 3.226906], s >= nu: yes  (0.0 s)
chain_2.txt: n = 6, simple = True, squares = 1, s/diam = 0.070621, nu/diam in [0.022989, 0.022989], s/nu in [3.071945, 3.071947], s >= nu: yes  (0.0 s)
census_BE_1.txt: n = 6, simple = True, squares = 1, s/diam = 0.032496, nu/diam in [0.030944, 0.030944], s/nu in [1.050151, 1.050152], s >= nu: yes  (0.0 s)
census_BE_2.txt: n = 6, simple = True, squares = 1, s/diam = 0.011001, nu/diam in [0.010251, 0.010251], s/nu in [1.073227, 1.073228], s >= nu: yes  (0.0 s)
census_BE_3.txt: n = 6, simple = True, squares = 3, s/diam = 0.008040, nu/diam in [0.005442, 0.005442], s/nu in [1.477316, 1.477316], s >= nu: yes  (0.0 s)
census_CH.txt: n = 7, simple = True, squares = 1, s/diam = 0.011947, nu/diam in [0.007893, 0.007893], s/nu in [1.513482, 1.513483], s >= nu: yes  (0.0 s)
census_PE.txt: n = 5, simple = True, squares = 1, s/diam = 0.042398, nu/diam in [0.018042, 0.018042], s/nu in [2.349954, 2.349956], s >= nu: yes  (0.0 s)
census_thin_BE.txt: n = 9, simple = True, squares = 9, s/diam = 0.026618, nu/diam in [0.026618, 0.026618], s/nu in [1.000001, 1.000001] (s/nu - 1 >= 5.01e-07), s >= nu: yes  (0.0 s)
census_thin_N3.txt: n = 9, simple = True, squares = 5, s/diam = 0.035808, nu/diam in [0.035808, 0.035808], s/nu in [1.000002, 1.000002] (s/nu - 1 >= 1.68e-06), s >= nu: yes  (0.0 s)
census_chamber_F.txt: n = 14, simple = True, squares = 12, sliding families 4, s/diam = 0.508953, nu/diam in [0.039150, 0.039150], s/nu in [13.000000, 13.000000], s >= nu: yes  (0.2 s)
census_G6_blob.txt: n = 15, simple = True, squares = 1, s/diam = 0.649431, nu/diam in [0.249985, 0.250000], s/nu in [2.597726, 2.597883], s >= nu: yes  (7.0 s)
census_G6_star_1.txt: n = 13, simple = True, squares = 3, s/diam = 0.499868, nu/diam in [0.047085, 0.047086], s/nu in [10.616166, 10.616171], s >= nu: yes  (0.1 s)
census_G6_star_2.txt: n = 9, simple = True, squares = 5, s/diam = 0.397298, nu/diam in [0.073381, 0.073381], s/nu in [5.414146, 5.414151], s >= nu: yes  (0.1 s)
39 polygons, 32 s. Smallest upper bound of s/nu: 1.0000000 (rectangle_10x1.txt). Not simple or s < nu: none. Undecided: none.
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
- The other polygons come from the adversarial search and the case procedure of this project.
