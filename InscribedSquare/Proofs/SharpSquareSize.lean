import InscribedSquare.Definitions.SquareCount
import InscribedSquare.Proofs.SupportLine

/-!
# A sharp lower bound for squares in the frontier of a convex set

Let `K` be a closed convex set that contains the open disk with center `c` and radius `ρ`. Let a
square with center `z` and vector `w ≠ 0` have its four vertices in the frontier of `K`. Then
`ρ ≤ ‖w‖`. The circle of radius `ρ` shows that the bound is sharp.

The proof has two steps.

1. Let `n` be a support normal at the vertex `z + u`. The two neighbors `z ± i u` are in `K`, so
   `n` is within 45 degrees of `u`. Thus `K` has no point `q` with
   `⟪q - z - u, u⟫ > |⟪q - z, i u⟫|`. This is the open quarter plane beyond the vertex.
2. Suppose that `‖w‖ < ρ`. Choose the vector `u` among `w`, `i w`, `-w` and `-i w` with
   `⟪c - z, u⟫ ≥ |⟪c - z, i u⟫|`. Choose `r > 1` with `r ‖u‖ < ρ`. Then the point `c + r u` is in
   the disk and beyond the vertex `z + u`. This contradicts step 1.

The bound improves the bound `ρ / 2 ≤ ‖w‖` of `le_norm_of_square_subset_frontier`.
-/

open Complex ComplexConjugate Metric Set

namespace InscribedSquare

/-- Let `K` contain the open disk with center `c` and radius `ρ`, and let `n` be a unit support
normal of `K` at `z + u`, with `0 < ‖u‖ < ρ`. If the two neighbors `z ± i u` are in `K`, then
`c - z` is not in the closed quarter sector around `u`: `⟪c - z, u⟫ < |⟪c - z, i u⟫|`. -/
theorem lt_abs_of_isSupportNormal_of_lt {K : Set ℂ} {c z u n : ℂ} {ρ : ℝ}
    (hball : ball c ρ ⊆ K) (hn1 : ‖n‖ = 1) (hn : IsSupportNormal K (z + u) n) (hu0 : u ≠ 0)
    (hu : ‖u‖ < ρ) (h₁ : z + I * u ∈ K) (h₂ : z - I * u ∈ K) :
    ((c - z) * conj u).re < |((c - z) * conj (I * u)).re| := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨r, hr1, hr⟩ := exists_between ((one_lt_div hpos).2 hu)
  have hy : c + (r : ℂ) * u ∈ K := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact (lt_div_iff₀ hpos).1 hr)
  have e₀ := hn _ hy
  have e₁ := hn _ h₁
  have e₂ := hn _ h₂
  rw [show c + (r : ℂ) * u - (z + u) = (c - z) + ((r - 1 : ℝ) : ℂ) * u by push_cast; ring,
    add_mul, add_re, mul_assoc, re_ofReal_mul] at e₀
  rw [show z + I * u - (z + u) = I * u - u by ring, sub_mul, sub_re] at e₁
  rw [show z - I * u - (z + u) = -(I * u + u) by ring, neg_mul, neg_re, add_mul, add_re] at e₂
  have hid : normSq u * ((c - z) * conj n).re = ((c - z) * conj u).re * (u * conj n).re +
      ((c - z) * conj (I * u)).re * (I * u * conj n).re := by
    simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im, normSq_apply]; ring
  have hsq : normSq u = (u * conj n).re ^ 2 + (I * u * conj n).re ^ 2 := by
    have h := congrArg (· ^ 2) hn1
    simp only [one_pow, ← normSq_eq_norm_sq, normSq_apply] at h
    simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im, normSq_apply]
    linear_combination -(u.re * u.re + u.im * u.im) * h
  have hB : |(I * u * conj n).re| ≤ (u * conj n).re := abs_le.2 ⟨by linarith, by linarith⟩
  have hN := normSq_pos.2 hu0
  have hA : 0 < (u * conj n).re := by
    rcases (abs_nonneg _).trans hB |>.lt_or_eq with h | h
    · exact h
    · have : (I * u * conj n).re = 0 := abs_eq_zero.1 (le_antisymm (h ▸ hB) (abs_nonneg _))
      rw [← h, this] at hsq
      linarith
  by_contra hcon
  rw [not_lt] at hcon
  have h3 := mul_nonpos_of_nonneg_of_nonpos hN.le e₀
  rw [mul_add, hid] at h3
  have h4 := neg_abs_le (((c - z) * conj (I * u)).re * (I * u * conj n).re)
  rw [abs_mul] at h4
  linarith [mul_le_mul hcon hB (abs_nonneg _) ((abs_nonneg _).trans hcon),
    mul_pos hN (mul_pos (sub_pos.2 hr1) hA)]

/-- **Sharp size bound.** Let `K` be a closed convex set that contains the open disk with center
`c` and radius `ρ`. If a square with center `z` and vector `w ≠ 0` has its four vertices in the
frontier of `K`, then `ρ ≤ ‖w‖`. The circle of radius `ρ` shows that the bound is sharp. -/
theorem le_norm_of_square_subset_frontier_sharp {K : Set ℂ} (hK : Convex ℝ K)
    (hcl : IsClosed K) {c : ℂ} {ρ : ℝ} (hball : Metric.ball c ρ ⊆ K) {z w : ℂ} (hw : w ≠ 0)
    (h₀ : z + w ∈ frontier K) (h₁ : z + I * w ∈ frontier K) (h₂ : z - w ∈ frontier K)
    (h₃ : z - I * w ∈ frontier K) : ρ ≤ ‖w‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hi : (interior K).Nonempty :=
    ⟨c, isOpen_ball.subset_interior_iff.mpr hball (mem_ball_self (by linarith [norm_nonneg w]))⟩
  have key : ∀ u, ‖u‖ = ‖w‖ → z + u ∈ frontier K → z + I * u ∈ frontier K →
      z - I * u ∈ frontier K → ((c - z) * conj u).re < |((c - z) * conj (I * u)).re| :=
    fun u hu hf h₁ h₂ => by
      obtain ⟨n, hn1, hn⟩ := exists_unit_supportNormal hK hi hf
      exact lt_abs_of_isSupportNormal_of_lt hball hn1 hn
        (norm_ne_zero_iff.1 (hu ▸ norm_ne_zero_iff.2 hw)) (hu ▸ hlt)
        (hcl.frontier_subset h₁) (hcl.frontier_subset h₂)
  have e : ∀ a : ℂ, I * (I * a) = -a := fun a => by rw [← mul_assoc, I_mul_I, neg_one_mul]
  have k₀ := key w rfl h₀ h₁ h₃
  have k₁ := key (I * w) (by simp) h₁ (by simpa [e, sub_eq_add_neg] using h₂)
    (by simpa [e] using h₀)
  have k₂ := key (-w) (norm_neg w) (by simpa [sub_eq_add_neg] using h₂)
    (by simpa [sub_eq_add_neg] using h₃) (by simpa using h₁)
  have k₃ := key (-(I * w)) (by simp) (by simpa [sub_eq_add_neg] using h₃) (by simpa [e] using h₀)
    (by simpa [e, sub_eq_add_neg] using h₂)
  simp only [e, mul_neg, neg_neg, map_neg, neg_re, abs_neg] at k₁ k₂ k₃
  linarith [abs_lt.2 ⟨by linarith, k₀⟩, abs_lt.2 ⟨by linarith, k₁⟩]

/-- The frontier of a closed convex set that contains a disk of radius `ρ` has no inscribed
square with a half-diagonal less than `ρ`. -/
theorem inscribedSquaresUpTo_frontier_eq_empty_sharp {K : Set ℂ} (hK : Convex ℝ K)
    (hcl : IsClosed K) {c : ℂ} {ρ : ℝ} (hball : Metric.ball c ρ ⊆ K) {δ : ℝ} (hδ : δ < ρ) :
    inscribedSquaresUpTo (frontier K) δ = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro Q ⟨z, w, hw, hwr, rfl, hQ⟩
  have := le_norm_of_square_subset_frontier_sharp (z := z) hK hcl hball hw (hQ (by simp))
    (hQ (by simp)) (hQ (by simp)) (hQ (by simp))
  linarith

end InscribedSquare
