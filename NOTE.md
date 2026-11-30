# The bottleneck conjecture for inscribed squares (retracted)

> **Retraction (2026-11-30).** The bottleneck conjecture of this repository is **false**.
> O. Paloviita found polygons with s/ν < 0.0066 and reported them in
> [issue #1](https://github.com/fededevi/bottleneck-square-peg/issues/1). A family built on his
> hub polygons has s/ν → 0, so the conjecture fails for every constant c > 0; see Section
> "The conjecture is false" of the paper and `data/`. The proved results below do not depend on
> the conjecture and remain valid. The repository is kept as a record.


Federico Devigili, 2026. Written with the help of AI tools. The Lean code is checked by Lean;
the results marked "by hand" are not peer reviewed. The paper `paper/paper.pdf` is the main
text; this note is a short summary.

## 1. The problem

The square peg problem of Toeplitz (1911) asks: does each Jordan curve in the plane contain the
four vertices of a square? The answer is yes for convex curves, for smooth curves and for
polygons. It is open for general Jordan curves.

The usual method approximates a Jordan curve by polygons or smooth curves. Each approximation
has a square. The problem is the limit: the squares can shrink to a point. A lower bound on the
size of the square that does not depend on the approximation solves the problem.

The *big peg conjecture* (Paloviita attributes it to R. E. Schwartz, Bull. AMS 2022) uses the
largest disk inside the curve: "a curve that contains a disk of radius ρ has a square of size at
least c ρ". O. Paloviita (2026, preprint) refutes this bound with
13-gons made of three large rooms around a small hub. Their only square stays small while the
disk inside grows without limit. A grid curve built with the same idea refutes Conjecture C of
Pettersson, Tverberg and Östergård (2014), a lattice analogue (see the repository
`grid-square-peg-counterexample`).

## 2. The bottleneck width

The three rooms of Paloviita meet through narrow doorways and slits. The bound fails because the
disk inside ignores these narrow places. The bottleneck width measures them.

**Definition.** Let γ be a Jordan curve with diameter D, and let 0 < α ≤ 1/4. Two points x ≠ y
of γ are a *neck pair* if each of the two arcs of γ between x and y contains a point at distance
at least α D from x. The *bottleneck width* ν_α(γ) is the smallest distance |x − y| of a neck
pair. The definition works for 0 < α ≤ 1. We use ν = ν_{1/4}.

A neck pair is a narrow place that separates two large parts of the curve. A short arc, such as
a small dent or a thin spike, does not make a neck pair, because one of its two arcs stays near x.

Facts (proved in Lean):

- The bottleneck width of a Jordan curve is positive (`neckWidth_pos`).
- It does not change under translations, rotations and scaling.
- If two adjacent vertices of a square form a neck pair, the side of the square is at least ν
  (`neckWidth_le_side`).
- If x and y are on different arcs between two points of the curve, and x is far from both of
  these points, then (x, y) is a neck pair (`isNeckPair_of_guard`, the diameter guard).

## 3. The conjecture

**The bottleneck conjecture.** There is a constant c > 0 such that each Jordan curve has an
inscribed square with side at least c · ν(γ).

The sharp form is c = 1: *each Jordan curve has an inscribed square at least as large as its
bottleneck width.* The constant 1 cannot be larger: a thin w × L rectangle (L ≥ 4w) has ν = w
and its largest square has side w.

The Lean statement (`neck_bound`) is for smooth Jordan curves and uses the half-diagonal of the
square, so its constant is c/√2 in terms of the side.

## 4. The reduction

**Theorem (Lean: `toeplitz_of_neck_bound`).** The bottleneck conjecture for smooth Jordan curves
implies the square peg theorem for all Jordan curves, including non-smooth ones. The Lean theorem
takes the classical approximation of a Jordan curve by smooth Jordan curves as a hypothesis.

The proof: approximate a Jordan curve by smooth Jordan curves that are uniformly close as
parametrized curves (a classical result, given as a hypothesis). Neck pairs of nearby curves
stay apart by a fixed amount (`neckPair_norm_lower_bound`). So the squares of the approximations do not
shrink, and a limit gives a square of the curve.

The convergence must be uniform as parametrized curves. For Hausdorff convergence the reduction
fails: thin C-shaped bands near a circle have tiny bottleneck widths.

## 5. Proved cases

### In Lean (no `sorry`, standard axioms only; run `lake env lean Axioms.lean`)

| result | Lean name |
|---|---|
| The reduction to smooth curves | `toeplitz_of_neck_bound` |
| Convex curves, sharp form: each inscribed square has side ≥ ν; each inscribed rectangle has its longer side ≥ ν | `neckWidth_le_side_of_square_of_convex`, `neckWidth_le_longSide_of_convex` |
| Thin triangles: every inscribed square is far from every narrowest neck | `thin_triangle_squares_far_from_necks` |
| A square between a one-bump graph and a straight wall | `exists_square_straight_wall` |
| The slab lemma: a square across a neck with gentle walls, side ≥ ν | `exists_square_slab` |
| The band-end lemma: a square that stands on a floor and reaches the top wall or the end | `exists_square_band_end` |
| The funnel lemma: a square on a floor between two monotone walls | `exists_square_funnel` |
| The safe-set lemma: a change of the curve inside a small set that no near-square reaches keeps all large squares | `safe_disk` |
| The diameter guard and the side bound from a neck pair | `isNeckPair_of_guard`, `neckWidth_le_side` |

The convex case also uses the theorem of Emch (1913) for convex curves, which is proved in Lean in
this repository. Its key step is a corner lemma: no point of a convex set lies beyond a right-angled
corner of an inscribed rectangle in both directions.

### By hand, with exact computation

- **Proved:** the three-room polygons P(m) of Paloviita satisfy s ≥ ν for every integer m ≥ 30.
  A first-order "pinwheel" formula gives the hub square; a contraction argument controls the
  error; exact arithmetic covers 30 ≤ m ≤ 399 and interval arithmetic covers m ≥ 400. P(m) is a
  simple polygon for every real m ≥ 400 (signs of polynomials in m). For P(m) the ratio s/ν is
  about 16, so this family is far from extremal.
- **Conjecture, with a proof strategy that misses one step:** a chain statement for thin polygons that are monotone in
  some direction and have pointed ends: s ≥ ν (1 − O(ε²)), where ε is the relative width.
- **A localization idea** (not in the paper): for a set K whose points are closer than s, the
  inscribed squares of side greater than s with a vertex in K are the crossings of the curve
  inside K with a "free-corner curve" that depends only on the curve outside K. A related parity
  rule appears in note v378 of the research archive of B. J. Schulz.

## 6. Evidence

- **Adversarial search.** About 1100 polygons from many families (rooms with wide doorways,
  nested rooms, spirals, combs, fractal edges, bent bands) and simulated annealing. The inscribed
  squares are exact. The bottleneck width is computed in floating point with a safety margin; it
  is not interval arithmetic. No polygon with s < ν was found. The smallest ratios were about
  1 + 10⁻⁶, so rounding could matter there. The search programs are not published; the best
  polygons are in `data/`.
- **A heuristic classification.** A floating-point program that starts at the narrowest neck
  assigned 531 of 577 census polygons to a structural case and 44 to a finite check. The last 2
  have an exact certificate (`data/scripts/chain_certificate.py`). The program is not published,
  and its result is not a proof.

## 7. What is open, and what failed

The bottleneck conjecture implies the square peg theorem, so a proof for all polygons solves the
square peg problem. The case analysis above does not close:

- **Open:** polygons in which no inscribed square has a side that is a neck pair; thin polygons
  that are not convex, bent or branched.
- **No local form** (proved in the paper; parts (1)–(3) in Lean): in thin triangles every inscribed square is far from
  every narrowest neck pair, at a distance that no multiple of ν bounds, while s/ν > 3. So a
  proof must use the curve far from the narrowest neck.

## 8. Related work

- R. E. Schwartz, *Rectangles, curves, and Klein bottles*, Bull. Amer. Math. Soc. 59 (2022).
- O. Paloviita, *Inscribed squares can be small: a counterexample to the big peg conjecture*,
  preprint, November 2026, https://github.com/ollipal/small-inscribed-squares. His preprint also
  states a conjecture with the radius of the largest disk that is not "trapped" in the polygon.
- V. Pettersson, H. Tverberg, P. R. J. Östergård, *A note on Toeplitz' conjecture*, Discrete
  Comput. Geom. 51 (2014) 722–728.
- B. Matschke, *A survey on the square peg problem*, Notices AMS 61 (2014) 346–352; *On the
  square peg problem and its relatives*, Trans. Amer. Math. Soc. 375 (2022) 6255–6280.
- J. E. Greene, A. Lobb, *Square pegs between two graphs*, arXiv:2407.07798.
- R. E. Schwartz, *A trichotomy for rectangles inscribed in Jordan loops*, Geom. Dedicata 208
  (2020), arXiv:1804.00740.
- B. J. Schulz, research archive on the square peg problem,
  https://github.com/HiroSakuraba/Toeplitz.-Round-peg (note v378, the surgery rule).
- A. Emch, *Some properties of closed convex curves in a plane*, Amer. J. Math. 35 (1913).

A short literature search found no lower bound for inscribed squares in terms of a neck or
bottleneck width. The search read abstracts only. We do not claim that the conjecture is new.
