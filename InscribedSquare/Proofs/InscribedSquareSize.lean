import InscribedSquare.Definitions.Polygons
import InscribedSquare.Proofs.SupportLine

/-!
# Squares in the frontier of a convex set are not small

Let `K` be a closed convex set that contains the open disk with center `c` and radius `ρ`. Let a
square with center `z` and vector `w ≠ 0` have its four vertices in the frontier of `K`. Then
`ρ / 2 ≤ ‖w‖`.

The proof uses support normals. Each frontier point of `K` has a unit support normal. At the
vertex `z + w`, the two neighbors `z ± I w` are in `K`. Thus the support normal there is within 45
degrees of the direction of `w`. If the square is small, then the center `c` of the disk is on the
inner side of the support line, so `c - z` is not in the quarter sector around `w`. The same is
true at the other vertices, with the directions `I w`, `-w` and `-I w`. But the four quarter
sectors cover the plane.

The approximation step of the theorem of Emch uses this bound. It shows that the squares in the
approximating sets do not shrink to a point.
-/

open Complex ComplexConjugate Metric Set

namespace InscribedSquare

/-- Let `K` contain the open disk with center `c` and radius `ρ`, and let `n` be a unit support
normal of `K` at `z + u`, with `0 < ‖u‖ < ρ / 2`. If the two neighbors `z ± i u` are in `K`, then
`c - z` is not in the closed quarter sector around `u`: `⟪c - z, u⟫ < |⟪c - z, i u⟫|`. -/
theorem lt_abs_of_isSupportNormal {K : Set ℂ} {c z u n : ℂ} {ρ : ℝ} (hball : ball c ρ ⊆ K)
    (hn1 : ‖n‖ = 1) (hn : IsSupportNormal K (z + u) n) (hu0 : u ≠ 0) (hu : ‖u‖ < ρ / 2)
    (h₁ : z + I * u ∈ K) (h₂ : z - I * u ∈ K) :
    ((c - z) * conj u).re < |((c - z) * conj (I * u)).re| := by
  have hy : c + ((ρ / 2 : ℝ) : ℂ) * n ∈ K := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, hn1,
      mul_one, abs_of_pos (by linarith [norm_nonneg u])]
    linarith [norm_nonneg u])
  have e₀ := hn _ hy
  have e₁ := hn _ h₁
  have e₂ := hn _ h₂
  rw [show c + ((ρ / 2 : ℝ) : ℂ) * n - (z + u) = (c - z) - u + ((ρ / 2 : ℝ) : ℂ) * n by ring,
    add_mul, add_re, sub_mul, sub_re, mul_assoc, mul_conj, normSq_eq_norm_sq, hn1, one_pow,
    ofReal_one, mul_one, ofReal_re] at e₀
  rw [show z + I * u - (z + u) = I * u - u by ring, sub_mul, sub_re] at e₁
  rw [show z - I * u - (z + u) = -(I * u + u) by ring, neg_mul, neg_re, add_mul, add_re] at e₂
  have hA : (u * conj n).re ≤ ‖u‖ :=
    (re_le_norm _).trans (by rw [norm_mul, norm_conj, hn1, mul_one])
  have hid : normSq u * ((c - z) * conj n).re = ((c - z) * conj u).re * (u * conj n).re +
      ((c - z) * conj (I * u)).re * (I * u * conj n).re := by
    simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im, normSq_apply]; ring
  have hB : |(I * u * conj n).re| ≤ (u * conj n).re := abs_le.2 ⟨by linarith, by linarith⟩
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_le_mul hcon hB (abs_nonneg _) ((abs_nonneg _).trans hcon),
    neg_abs_le (((c - z) * conj (I * u)).re * (I * u * conj n).re),
    abs_mul ((c - z) * conj (I * u)).re (I * u * conj n).re, normSq_pos.2 hu0]

/-- Let `K` be a closed convex set that contains the open disk with center `c` and radius `ρ`.
If a square with center `z` and vector `w ≠ 0` has its four vertices in the frontier of `K`,
then `ρ / 2 ≤ ‖w‖`. -/
theorem le_norm_of_square_subset_frontier {K : Set ℂ} (hK : Convex ℝ K) (hcl : IsClosed K)
    {c : ℂ} {ρ : ℝ} (hball : ball c ρ ⊆ K) {z w : ℂ} (hw : w ≠ 0)
    (h₀ : z + w ∈ frontier K) (h₁ : z + I * w ∈ frontier K) (h₂ : z - w ∈ frontier K)
    (h₃ : z - I * w ∈ frontier K) : ρ / 2 ≤ ‖w‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hi : (interior K).Nonempty :=
    ⟨c, isOpen_ball.subset_interior_iff.mpr hball (mem_ball_self (by linarith [norm_nonneg w]))⟩
  have key : ∀ u, ‖u‖ = ‖w‖ → z + u ∈ frontier K → z + I * u ∈ frontier K →
      z - I * u ∈ frontier K → ((c - z) * conj u).re < |((c - z) * conj (I * u)).re| :=
    fun u hu hf h₁ h₂ => by
      obtain ⟨n, hn1, hn⟩ := exists_unit_supportNormal hK hi hf
      exact lt_abs_of_isSupportNormal hball hn1 hn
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

end InscribedSquare
