import InscribedSquare.Definitions.Polygons
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A square that stands on the floor of a funnel

This is the funnel lemma (the lemma in `NOTE.md` and in the paper).

The floor is a segment of the real axis. The two walls are graphs over the heights `[0, H]`: the
left wall is `x = g_L(y)` and goes up and to the right, the right wall is `x = g_R(y)` and goes up
and to the left. The width at the height `y` is `w(y) = g_R(y) - g_L(y)`. If `w(H) ≤ H`, then an
axis-parallel square of side `S ∈ (0, H]` stands on the floor, and its two top vertices are on the
two walls. The side is at least `min(h, w(h))` for each height `h ∈ [0, H]`.

The proof applies the intermediate value theorem to `w(y) - y`. The walls are graphs over `y`, so
the crossing is explicit and the proof needs no first exit and no Jordan curve theorem.
-/

open Complex Set

namespace InscribedSquare

/-- The axis-parallel square with the bottom side from `u` to `u + S`. -/
private theorem isSquare_axis_floor {u S : ℝ} (hS : S ≠ 0) :
    IsSquare u ↑(u + S) (↑(u + S) + S * I) (u + S * I) := by
  refine ⟨u + S / 2 + S / 2 * I, -(S / 2) * (1 + I), ?_, ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero (by norm_cast; simpa using hS) fun h0 => ?_
    simpa using congrArg Complex.im h0
  all_goals apply Complex.ext <;> simp <;> ring

/-- **The funnel lemma.** Let `gL` and `gR` be continuous on `[0, H]`, with `gL` monotone and `gR`
antitone there, and `gL 0 < gR 0`. The floor `[gL 0, gR 0]` of the real axis is in `P`. The left
wall `gL y + y i` and the right wall `gR y + y i` are in `P` for `y ∈ [0, H]`. Let the width at
the top be at most the height: `gR H - gL H ≤ H`.

Then there is a side `S ∈ (0, H]` with `gR S = gL S + S`, such that the axis-parallel square with
the vertices `gL S`, `gL S + S`, `gL S + S + S i` and `gL S + S i` has its four vertices in `P`.
The two bottom vertices are on the floor, the vertex `gL S + S + S i` is on the right wall and
the vertex `gL S + S i` is on the left wall. For each height `h ∈ [0, H]` the side is at least
`min(h, gR h - gL h)`.

**The neck bound.** Let the full-width chord from `gL h + h i` to `gR h + h i` be an admissible
pair of `P`. The neck width `ν` is the smallest length of an admissible pair, so
`gR h - gL h ≥ ν`, and the side is at least `min(h, ν)`. So the side is at least `ν` if `h ≥ ν`. -/
theorem exists_square_funnel {P : Set ℂ} {gL gR : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hcL : ContinuousOn gL (Icc 0 H)) (hcR : ContinuousOn gR (Icc 0 H))
    (hmL : MonotoneOn gL (Icc 0 H)) (hmR : AntitoneOn gR (Icc 0 H)) (h0 : gL 0 < gR 0)
    (htop : gR H - gL H ≤ H) (hfloor : ∀ x ∈ Icc (gL 0) (gR 0), (x : ℂ) ∈ P)
    (hwL : ∀ y ∈ Icc 0 H, (gL y : ℂ) + y * I ∈ P) (hwR : ∀ y ∈ Icc 0 H, (gR y : ℂ) + y * I ∈ P) :
    ∃ S ∈ Ioc 0 H, gR S = gL S + S ∧ (∀ h ∈ Icc 0 H, min h (gR h - gL h) ≤ S) ∧
      IsSquare (gL S) ↑(gL S + S) (↑(gL S + S) + S * I) (gL S + S * I) ∧
      (gL S : ℂ) ∈ P ∧ (↑(gL S + S) : ℂ) ∈ P ∧ ↑(gL S + S) + S * I ∈ P ∧ gL S + S * I ∈ P := by
  have h0I : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
  -- The width minus the height is continuous, positive at `0` and `≤ 0` at `H`.
  obtain ⟨S, hS, hSeq⟩ := intermediate_value_Icc' hH ((hcR.sub hcL).sub continuousOn_id)
    (show (0 : ℝ) ∈ Icc (gR H - gL H - H) (gR 0 - gL 0 - 0) from
      ⟨by linarith, by linarith⟩)
  simp only [Pi.sub_apply, id] at hSeq
  have hS0 : 0 < S := lt_of_le_of_ne hS.1 fun h => by subst h; linarith
  have hR : gR S = gL S + S := by linarith
  have hL0 := hmL h0I hS hS.1
  have hR0 := hmR h0I hS hS.1
  refine ⟨S, ⟨hS0, hS.2⟩, hR, fun h hh => ?_, isSquare_axis_floor hS0.ne',
    hfloor _ ⟨hL0, by linarith⟩, by exact_mod_cast hfloor _ ⟨by linarith, by linarith⟩,
    by rw [← hR]; exact hwR S hS, hwL S hS⟩
  -- Below `min(h, w(h))` the width is at least `w(h)`, so it is larger than the height.
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have := hmL hS hh hlt.1.le
  have := hmR hS hh hlt.1.le
  linarith

end InscribedSquare
