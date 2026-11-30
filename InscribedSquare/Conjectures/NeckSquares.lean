import InscribedSquare.Definitions.JordanCurve
import InscribedSquare.Definitions.NeckWidth

/-!
# A size bound for inscribed squares by the neck width

The known curves with only small inscribed squares have narrow necks: thin bands, slits and
doorways. The conjecture `neck_bound` says that narrow necks are the only reason for small
squares. It is the bottleneck conjecture of `NOTE.md`.
-/

open Complex

namespace InscribedSquare

/-- **The neck bound (the bottleneck conjecture). This statement is false.** It says: there is
`c > 0` such that each smooth Jordan curve `γ` has an inscribed square with
`‖w‖ ≥ c * neckWidth (1/4) γ`.

- **Refuted.** Polygons of O. Paloviita have a side below `0.0066` times the neck width, and a
  family built on them has a ratio that tends to `0`. Rounding the corners gives smooth curves with
  the same property. See the section "The conjecture is false" of `paper/paper.tex` and `data/`.
  The statement stays here, with `sorry`, only as a record; do not use it as a hypothesis.

- The README and the paper state the conjecture for all Jordan curves. This form is for smooth
  curves. By `toeplitz_of_neck_bound`, this form already implies the square peg theorem for all
  Jordan curves. The forms are probably equivalent, but this repository does not prove it.
- The side of the square is `√2 * ‖w‖`. The README bounds the side, so its constant is
  different, but the statement is the same.
- The neck width of a Jordan curve is positive (`neckWidth_pos`). So the bound forces `w ≠ 0`.
- The bound implies the square peg conjecture: see `toeplitz_of_neck_bound`.
- An adversarial search (see `NOTE.md` and `data/`) found no polygon with a side smaller than
  the neck width. The smallest ratios were about `1 + 10⁻⁶`, with the neck width computed in
  floating point. So the data agree with `c = 1/√2` in this form (side at least the neck width),
  but they do not exclude a slightly smaller sharp constant. -/
theorem neck_bound : ∃ c > 0, ∀ γ : ℝ → ℂ, IsSmoothJordanParam γ →
    ∃ z w : ℂ, c * neckWidth (1 / 4) γ ≤ ‖w‖ ∧ z + w ∈ Set.range γ ∧
      z + I * w ∈ Set.range γ ∧ z - w ∈ Set.range γ ∧ z - I * w ∈ Set.range γ := by
  sorry

end InscribedSquare
