import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Complex.Basic

/-!
# The neck width of a closed curve

A neck of a closed curve is a pair of points that are near to each other, while each of the two
arcs between them goes far away. The neck width is the smallest distance of such a pair. A thin
annulus and a slit have a small neck width. A round curve has a large neck width.
-/

open Metric

namespace InscribedSquare

/-- The parameters `s < t < s + 1` are a neck pair of `φ` for the ratio `α`. Each of the parameter
arcs `[s, t]` and `[t, s + 1]` contains a parameter `u` with `‖φ u - φ s‖ ≥ α * diam (range φ)`.
For a map with period 1, the two arcs are the two arcs of the closed curve between `φ s` and
`φ t`. -/
def IsNeckPair (α : ℝ) (φ : ℝ → ℂ) (s t : ℝ) : Prop :=
  s < t ∧ t < s + 1 ∧
    (∃ u ∈ Set.Icc s t, α * diam (Set.range φ) ≤ ‖φ u - φ s‖) ∧
    ∃ u ∈ Set.Icc t (s + 1), α * diam (Set.range φ) ≤ ‖φ u - φ s‖

/-- The neck width `ν_α` of the closed curve `φ`: the infimum of `‖φ s - φ t‖` over the neck pairs
`(s, t)` of `φ` for the ratio `α`.

Conventions of Mathlib: the infimum of the empty set is 0, and the diameter of an unbounded set is
0. These cases do not occur for the curves of the statements. Each continuous map with period 1
has a neck pair for `0 ≤ α ≤ 1` (the pair of a diameter), and its image is bounded. For a Jordan
curve and `0 < α ≤ 1`, the neck width is positive (`neckWidth_pos`). -/
noncomputable def neckWidth (α : ℝ) (φ : ℝ → ℂ) : ℝ :=
  sInf {r | ∃ s t, IsNeckPair α φ s t ∧ r = ‖φ s - φ t‖}

end InscribedSquare
