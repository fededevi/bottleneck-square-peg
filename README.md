# The bottleneck conjecture for inscribed squares (retracted)

> **Retraction (2026-11-30).** The bottleneck conjecture of this repository is **false**.
> O. Paloviita found polygons with s/ν < 0.0066 and reported them in
> [issue #1](https://github.com/fededevi/bottleneck-square-peg/issues/1). A family built on his
> hub polygons has s/ν → 0, so the conjecture fails for every constant c > 0; see Section
> "The conjecture is false" of the paper and `data/`. The proved results below do not depend on
> the conjecture and remain valid. The repository is kept as a record.


A refuted conjecture on the size of inscribed squares, with the results that remain: a Lean 4
proof that a size bound of this kind would imply the square peg theorem of Toeplitz, a sharp Lean
theorem for convex curves, and other proved cases.

**Paper:** [paper/paper.pdf](paper/paper.pdf) (LaTeX source [paper/paper.tex](paper/paper.tex)).

**The bottleneck conjecture (false).** It said: there is `c > 0` such that each Jordan curve has
an inscribed square with side at least `c` times its *bottleneck width*, the smallest distance
between two points of the curve that separate two large parts of it. Our adversarial search found
no counterexample, but it never tried a long arm with nearly parallel walls. Such arms make the
bottleneck width large and carry no square; this is how the counterexamples work.

**What remains.** The Lean theorem `toeplitz_of_neck_bound` shows that the conjecture for smooth
curves would imply the square peg theorem for all Jordan curves; since the conjecture is false,
this gives nothing by itself, but the same argument works for any size bound that survives uniform
approximation. The theorem for convex curves (each inscribed square has side at least the
bottleneck width, sharp) and the other proved results below are unaffected.

Read [`NOTE.md`](NOTE.md) for the definitions, the results, the evidence and what is open. A paper in the arXiv style is in [`paper/paper.pdf`](paper/paper.pdf) (source: `paper/paper.tex`; build it with `tectonic paper/paper.tex`).

## Main Lean results

| result | Lean name |
|---|---|
| The conjecture (open, stated with `sorry`) | `neck_bound` |
| The conjecture implies the square peg theorem | `toeplitz_of_neck_bound` |
| The bottleneck width of a Jordan curve is positive | `neckWidth_pos` |
| The sharp conjecture holds for convex curves: each inscribed square has side at least the bottleneck width | `neckWidth_le_side_of_square_of_convex`, `exists_square_neckWidth_le_of_convex` |
| No square lies on two lines that are neither parallel nor perpendicular | `not_square_subset_two_lines` |
| Thin triangles: every inscribed square is far from every narrowest neck | `thin_triangle_squares_far_from_necks` |
| Squares across a neck: straight wall, slab, band end, funnel | `exists_square_straight_wall`, `exists_square_slab`, `exists_square_band_end`, `exists_square_funnel` |
| A change inside a small set keeps the large squares | `safe_disk` |
| A square with a neck pair as a side has side at least the bottleneck width | `neckWidth_le_side` |

The definitions are in `InscribedSquare/Definitions/` (`IsSquare`, `IsJordanParam`, `IsNeckPair`,
`neckWidth`). The conjecture is in `InscribedSquare/Conjectures/`. All other files have no `sorry`.

## Check

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

The last command prints the axioms of the main theorems. The proved theorems use only `propext`,
`Classical.choice` and `Quot.sound`. The conjecture `neck_bound` uses `sorryAx`, because it is
open. Lean `v4.34.1`, Mathlib revision `d13f23b7`.

This is not a proof of the square peg conjecture. The proofs were written with the help of AI tools
and checked by Lean.

## License and citation

License: CC BY 4.0 (Creative Commons Attribution), see `LICENSE`. You may use and change this work
if you give credit. Cite it as given in `LICENSE` and `CITATION.cff`.
