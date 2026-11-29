import InscribedSquare.Definitions.NeckWidth
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Upper bounds for the neck width: the diameter guard

The neck width is an infimum, so each neck pair gives an upper bound for it. This file gives the
bound and two ways to use it.

- `neckWidth_le_of_isNeckPair`: each neck pair `(s, t)` has `neckWidth α φ ≤ ‖φ s - φ t‖`.
- `isNeckPair_of_guard`: Proposition 2.2 (3) of the paper (the diameter guard), in
  parameter form. If the point `φ s` is far from the two points `φ c` and `φ d`, and `φ c` and
  `φ d` are on different arcs between `φ s` and `φ t`, then `(s, t)` is a neck pair. The lemma does
  not need that `φ c` and `φ d` are the ends of a diameter.
- `neckWidth_le_side`: if two adjacent vertices of a square are a neck pair, then the side of the
  square is at least the neck width.
- `neckWidth_le_quarter_diam`: Proposition 2.2 (4) of the paper. The neck width
  for the ratio `1/4` is at most a quarter of the diameter. The proof walks from one end of a
  diameter to the first point at the distance `D/4`.
-/

open Complex Metric Set

namespace InscribedSquare

/-- **Each neck pair bounds the neck width.** The neck width is the infimum of `‖φ s - φ t‖` over
the neck pairs, and each of these numbers is at least 0. -/
lemma neckWidth_le_of_isNeckPair {α : ℝ} {φ : ℝ → ℂ} {s t : ℝ} (h : IsNeckPair α φ s t) :
    neckWidth α φ ≤ ‖φ s - φ t‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, -, rfl⟩; exact norm_nonneg _⟩ ⟨s, t, h, rfl⟩

/-- **Lemma D, the diameter guard, in parameter form.** Let `φ` have period 1, let
`c ≤ s ≤ d ≤ t ≤ c + 1` with `s < t < s + 1`, and let `φ s` have a distance at least
`α * diam (range φ)` from `φ c` and from `φ d`. Then `(s, t)` is a neck pair: the arc `[s, t]`
contains `d`, and the arc `[t, s + 1]` contains `c + 1`, where `φ (c + 1) = φ c`.

In the README, `φ c` and `φ d` are the ends of a diameter and `α = 1/4`. The proof does not use the
diameter. If `φ s` is on the other arc (`d ≤ s ≤ c + 1 ≤ t`), use the lemma with `d` and `c + 1`. -/
lemma isNeckPair_of_guard {α : ℝ} {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {c d s t : ℝ}
    (hst : s < t) (hts : t < s + 1) (hcs : c ≤ s) (hsd : s ≤ d) (hdt : d ≤ t) (htc : t ≤ c + 1)
    (hc : α * diam (range φ) ≤ ‖φ c - φ s‖) (hd : α * diam (range φ) ≤ ‖φ d - φ s‖) :
    IsNeckPair α φ s t :=
  ⟨hst, hts, ⟨d, ⟨hsd, hdt⟩, hd⟩, ⟨c + 1, ⟨htc, by linarith⟩, by rwa [hp c]⟩⟩

/-- **A square with a neck pair as a side is at least as large as the neck width.** If two
adjacent vertices `z + w = φ s` and `z + I w = φ t` of a square are a neck pair, then the side
`√2 ‖w‖` of the square is at least `neckWidth α φ`. The other pairs of adjacent vertices follow
with `I w`, `-w` or `-I w` in place of `w`. -/
theorem neckWidth_le_side {α : ℝ} {φ : ℝ → ℂ} {s t : ℝ} {z w : ℂ} (h : IsNeckPair α φ s t)
    (hs : φ s = z + w) (ht : φ t = z + I * w) : neckWidth α φ ≤ √2 * ‖w‖ := by
  have h2 : ‖(1 : ℂ) - I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  calc neckWidth α φ ≤ ‖φ s - φ t‖ := neckWidth_le_of_isNeckPair h
    _ = √2 * ‖w‖ := by rw [hs, ht, show z + w - (z + I * w) = (1 - I) * w by ring, norm_mul, h2]

/-- A continuous map `φ` with period 1 has a diameter pair: parameters `s ≤ t ≤ s + 1` such that
the distance of `φ s` and `φ t` is at least the diameter of the curve. -/
lemma exists_diam_le_norm {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    ∃ s t, s ≤ t ∧ t ≤ s + 1 ∧ diam (range φ) ≤ ‖φ t - φ s‖ := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_isMaxOn ⟨(0, 0), by simp⟩
    (f := fun p : ℝ × ℝ => ‖φ p.2 - φ p.1‖) (by fun_prop)
  have hD : diam (range φ) ≤ ‖φ b - φ a‖ := by
    rw [← hp.image_Icc one_pos 0, zero_add]
    refine diam_le_of_forall_dist_le (norm_nonneg _) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    exact hmax (mk_mem_prod hy hx)
  rcases le_total a b with h | h
  · exact ⟨a, b, h, by linarith [ha.1, hb.2], hD⟩
  · exact ⟨b, a, h, by linarith [hb.1, ha.2], by rwa [norm_sub_rev]⟩

/-- **Lemma R (b): the neck width is at most a quarter of the diameter.** Let `φ` be continuous
with period 1, and let `φ s` and `φ t` be the ends of a diameter `D`. On the arc from `s` to `t`,
the first point at the distance `D/4` from `φ s` is on both closed arcs between itself and `φ s`.
So it makes a neck pair with `s`. -/
theorem neckWidth_le_quarter_diam {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    neckWidth (1 / 4) φ ≤ diam (range φ) / 4 := by
  obtain ⟨s, t, hst, hts, hD⟩ := exists_diam_le_norm hc hp
  have hD0 : 0 ≤ diam (range φ) := diam_nonneg
  rcases hD0.eq_or_lt with h0 | h0
  · -- A curve with the diameter 0: each pair is a neck pair, and each distance is 0.
    have hB : Bornology.IsBounded (range φ) := by
      rw [← hp.image_Icc one_pos 0]
      exact (isCompact_Icc.image hc).isBounded
    have hneck : IsNeckPair (1 / 4) φ s (s + 1 / 2) :=
      ⟨by linarith, by linarith, ⟨s, ⟨le_rfl, by linarith⟩, by rw [← h0]; simp⟩,
        ⟨s + 1 / 2, ⟨le_rfl, by linarith⟩, by rw [← h0]; simp⟩⟩
    have := dist_le_diam_of_mem hB (mem_range_self s) (mem_range_self (s + 1 / 2))
    rw [dist_eq_norm] at this
    linarith [neckWidth_le_of_isNeckPair hneck]
  · have hg : Continuous fun u => ‖φ u - φ s‖ := by fun_prop
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hst hg.continuousOn
      (show diam (range φ) / 4 ∈ Icc ‖φ s - φ s‖ ‖φ t - φ s‖ by
        rw [sub_self, norm_zero]; constructor <;> linarith)
    simp only at hgu
    have hus : u ≠ s := by rintro rfl; simp at hgu; linarith
    have hu1 : u ≠ s + 1 := by rintro rfl; rw [hp s, sub_self, norm_zero] at hgu; linarith
    have hneck : IsNeckPair (1 / 4) φ s u :=
      ⟨lt_of_le_of_ne hu.1 hus.symm, lt_of_le_of_ne (hu.2.trans hts) hu1,
        ⟨u, ⟨hu.1, le_rfl⟩, by rw [hgu]; linarith⟩,
        ⟨u, ⟨le_rfl, hu.2.trans hts⟩, by rw [hgu]; linarith⟩⟩
    have := neckWidth_le_of_isNeckPair hneck
    rw [norm_sub_rev, hgu] at this
    exact this

end InscribedSquare
