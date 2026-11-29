import InscribedSquare.Proofs.ConvexSquareNeck
import InscribedSquare.Proofs.NeckReduction

/-!
# The neck width of a convex curve and the radius of a disk inside it

Let `K` be a convex set, and let `φ` parametrize a Jordan curve in `K`. Then `K` contains a disk of
radius `ρ` with `neckWidth (1/4) φ ≤ (2 + 2 √5) ρ` (`exists_ball_neckWidth_le`). The plan was in an earlier
version of the paper.

1. Let `a b` be a diameter of the curve, with `a = φ s₀` and `b = φ t₀`. The intermediate value
   theorem gives a point `x = φ s` on the arc from `a` to `b`, and a point `y = φ t` on the other
   arc, on the perpendicular bisector of `a b`. The point `x` has a distance of at least half the
   diameter from `a` and from `b`, so `(s, t)` is a neck pair.
2. Let `v` be the one of `x` and `y` that is farther from the midpoint `m` of `a b`. The triangle
   `a b v` is in `K`. Let `c = (√5 - 1) / 4`. The triangle contains the disk with center
   `m + c (v - m)` and radius `c ‖v - m‖` (`ball_subset_of_triangle`). This disk touches the side
   `a b`, and it is in the triangle because the height of `v` is at most `‖b - a‖`. Its radius is
   at least `‖x - y‖ / (2 + 2 √5)`.

The theorem `neck_bound_of_convex` is the neck bound for convex curves with the constant
`1 / (2 + 2 √5)`. Its first proof used the disk, the sharp size bound
`le_norm_of_square_subset_frontier_sharp` and the theorem of Emch. Now it is a corollary of the
stronger theorem `exists_square_neckWidth_le_of_convex` in `ConvexSquareNeck.lean`, with the
constant `1 / √2`.
-/

open Complex ComplexConjugate Metric Set

namespace InscribedSquare

/-- Let `a` and `b` be in a convex set `K`, and let `v = m + i τ (b - a)` be in `K`, where `m` is
the midpoint of `a b` and `|τ| ≤ 1`. Let `c = (√5 - 1) / 4 = 1 / (1 + √5)`. Then the triangle
`a b v` in `K` contains the disk with center `m + i c τ (b - a)` and radius `c |τ| ‖b - a‖`. This
disk touches the side `a b`. For `|τ| = 1` it is the incircle of the triangle. -/
lemma ball_subset_of_triangle {K : Set ℂ} (hK : Convex ℝ K) {a b : ℂ} {τ : ℝ} (ha : a ∈ K)
    (hb : b ∈ K) (hv : (a + b) / 2 + I * τ * (b - a) ∈ K) (hτ : |τ| ≤ 1) :
    ball ((a + b) / 2 + I * ((√5 - 1) / 4 * τ : ℝ) * (b - a)) ((√5 - 1) / 4 * |τ| * ‖b - a‖)
      ⊆ K := by
  intro q hq
  rw [mem_ball, dist_eq_norm] at hq
  set c := (√5 - 1) / 4
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5a : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5b : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hE : b - a ≠ 0 := fun h => by simp [h] at hq; linarith [norm_nonneg (q - (a + b) / 2)]
  set ζ := (q - (a + b) / 2) / (b - a)
  have hq' : q = (a + b) / 2 + ζ * (b - a) := by simp [ζ, div_mul_cancel₀ _ hE]
  have hd : ‖ζ - I * (c * τ : ℝ)‖ < c * |τ| := by
    rw [hq', show (a + b) / 2 + ζ * (b - a) - ((a + b) / 2 + I * (c * τ : ℝ) * (b - a)) =
      (ζ - I * (c * τ : ℝ)) * (b - a) by ring, norm_mul] at hq
    exact (mul_lt_mul_iff_left₀ (norm_pos_iff.2 hE)).1 (by linarith)
  have hd2 := pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, normSq_apply] at hd2
  simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im] at hd2
  rw [mul_pow, sq_abs] at hd2
  ring_nf at hd2
  -- The weight of `v` is `B = ζ.im / τ`. Then `ζ.re ^ 2 < τ ^ 2 B (2 c - B)`.
  have hτ0 : τ ≠ 0 := by rintro rfl; nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im]
  set B := ζ.im / τ
  have hB : ζ.im = B * τ := (div_mul_cancel₀ _ hτ0).symm
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [abs_nonneg τ, sq_abs τ]
  have hτ2' : 0 < τ ^ 2 := by positivity
  rw [hB] at hd2
  have hP : ζ.re ^ 2 < τ ^ 2 * (B * (2 * c - B)) := by nlinarith
  have hP0 : 0 < B * (2 * c - B) := by nlinarith [sq_nonneg ζ.re]
  have hc : 0 < c := by simp only [c]; linarith
  have hB0 : 0 < B := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (by linarith : (0 : ℝ) ≤ 2 * c - B)]
  have hB1 : B < 1 := by
    have := (pos_iff_pos_of_mul_pos hP0).1 hB0
    simp only [c] at this; linarith
  have hX : 4 * ζ.re ^ 2 < (1 - B) ^ 2 := by
    have : (1 - B) ^ 2 - 4 * (B * (2 * c - B)) = (√5 * B - 1) ^ 2 := by
      simp only [c]; linear_combination (-B ^ 2) * h5
    nlinarith [sq_nonneg (√5 * B - 1)]
  have hr1 : 0 ≤ (1 - B) / 2 - ζ.re := by nlinarith
  have hr2 : 0 ≤ (1 - B) / 2 + ζ.re := by nlinarith
  have hmem := hK.sum_mem (t := Finset.univ) (w := ![(1 - B) / 2 - ζ.re, (1 - B) / 2 + ζ.re, B])
    (z := ![a, b, (a + b) / 2 + I * τ * (b - a)])
    (fun i _ => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three])
    (fun i _ => by fin_cases i <;> simp [ha, hb, hv])
  convert hmem using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.real_smul]
  rw [hq']
  have hB' : (ζ.im : ℂ) = B * τ := by exact_mod_cast hB
  push_cast
  linear_combination (b - a) * (re_add_im ζ).symm + I * (b - a) * hB'

/-- A vector `V` that is orthogonal to `E ≠ 0` is a real multiple of `i E`. -/
private lemma exists_eq_I_mul {V E : ℂ} (hE : E ≠ 0) (h : (V * conj E).re = 0) :
    ∃ τ : ℝ, V = I * τ * E := by
  have hN : E.re ^ 2 + E.im ^ 2 ≠ 0 := by
    simpa [normSq_apply, ← sq] using (normSq_pos.2 hE).ne'
  refine ⟨(V.im * E.re - V.re * E.im) / (E.re ^ 2 + E.im ^ 2), ?_⟩
  simp only [mul_re, conj_re, conj_im] at h
  apply Complex.ext <;> simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im] <;>
    field_simp
  · linear_combination E.re * h
  · linear_combination E.im * h

/-- **A disk that is large compared with the neck width.** Let `φ` parametrize a Jordan
curve in a convex set `K`. Then `K` contains a disk of radius `ρ` with
`neckWidth (1/4) φ ≤ (2 + 2 √5) ρ`. The disk is in the triangle of a diameter `a b` and a point
of the curve on the perpendicular bisector of `a b`. -/
theorem exists_ball_neckWidth_le {K : Set ℂ} (hK : Convex ℝ K) {φ : ℝ → ℂ}
    (hφ : IsJordanParam φ) (hφK : range φ ⊆ K) :
    ∃ c ρ, ball c ρ ⊆ K ∧ neckWidth (1 / 4) φ ≤ (2 + 2 * √5) * ρ := by
  obtain ⟨hc, hp, hinj⟩ := hφ
  have hB : Bornology.IsBounded (range φ) := by
    rw [← hp.image_Icc one_pos 0]
    exact (isCompact_Icc.image hc).isBounded
  -- A diameter `a b` with `a = φ s₀`, `b = φ t₀` and `s₀ ≤ t₀ ≤ s₀ + 1`.
  obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_isMaxOn ⟨(0, 0), by simp⟩
    (f := fun p : ℝ × ℝ => ‖φ p.2 - φ p.1‖) (by fun_prop)
  set s₀ := min a₁ b₁
  set t₀ := max a₁ b₁
  set D := diam (range φ)
  have hE : ‖φ t₀ - φ s₀‖ = ‖φ b₁ - φ a₁‖ := by
    rcases le_total a₁ b₁ with h | h <;> simp [s₀, t₀, h, norm_sub_rev]
  have hD : D ≤ ‖φ t₀ - φ s₀‖ := by
    rw [hE, show D = diam (φ '' Icc 0 1) by simp only [D]; rw [← hp.image_Icc one_pos 0, zero_add]]
    refine diam_le_of_forall_dist_le (norm_nonneg _) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    exact hmax (mk_mem_prod hy hx)
  have hst : s₀ ≤ t₀ := min_le_max
  have ht1 : t₀ ≤ s₀ + 1 := by
    have := ha₁.1; have := hb₁.1; have := ha₁.2; have := hb₁.2
    simp only [s₀, t₀]; rcases le_total a₁ b₁ with h | h <;> simp [h] <;> linarith
  set a := φ s₀
  set b := φ t₀
  set m := (a + b) / 2
  set E := b - a
  have hE0 : E ≠ 0 := by
    have hne : φ 0 ≠ φ (1 / 2) := fun h => by
      have := hinj (by norm_num : (0 : ℝ) ∈ Ico 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1) h
      norm_num at this
    have := (dist_pos.2 hne).trans_le (dist_le_diam_of_mem hB (mem_range_self _)
      (mem_range_self _))
    exact norm_pos_iff.1 (this.trans_le hD)
  have hN : 0 < normSq E := normSq_pos.2 hE0
  -- The function `g` is zero on the perpendicular bisector of `a b`.
  set g : ℝ → ℝ := fun u => ((φ u - m) * conj E).re
  have hg : Continuous g := by fun_prop
  have hga : g s₀ = -(normSq E / 2) := by
    show ((a - m) * conj E).re = _
    simp only [show a - m = -(E / 2) by simp only [m, E]; ring, neg_mul, neg_re,
      div_mul_eq_mul_div, mul_conj, div_ofNat_re, ofReal_re]
  have hgb : g t₀ = normSq E / 2 := by
    show ((b - m) * conj E).re = _
    simp only [show b - m = E / 2 by simp only [m, E]; ring, div_mul_eq_mul_div, mul_conj,
      div_ofNat_re, ofReal_re]
  have hga' : g (s₀ + 1) = g s₀ := by simp only [g, hp s₀]
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hst hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g s₀) (g t₀) by constructor <;> linarith)
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' ht1 hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g (s₀ + 1)) (g t₀) by constructor <;> linarith)
  have hs₀ : s ≠ s₀ := by rintro rfl; linarith
  have ht₀ : s ≠ t₀ := by rintro rfl; linarith
  have ht₁ : t ≠ t₀ := by rintro rfl; linarith
  have ht₂ : t ≠ s₀ + 1 := by rintro rfl; linarith
  -- The points of the curve on the bisector.
  have side : ∀ u, g u = 0 → ∃ τ : ℝ, φ u = m + I * τ * E ∧ D / 4 ≤ ‖a - φ u‖ ∧
      D / 4 ≤ ‖b - φ u‖ ∧ |τ| ≤ 1 := by
    intro u hu
    obtain ⟨τ, hτ⟩ := exists_eq_I_mul hE0 hu
    have hxa : a - φ u = -((1 / 2 + I * τ) * E) := by
      rw [eq_add_of_sub_eq hτ]; simp only [m, E]; ring
    have hxb : b - φ u = (1 / 2 - I * τ) * E := by
      rw [eq_add_of_sub_eq hτ]; simp only [m, E]; ring
    have h1 := abs_re_le_norm (1 / 2 + I * τ)
    have h2 := abs_im_le_norm (1 / 2 + I * τ)
    have h3 := abs_re_le_norm (1 / 2 - I * τ)
    simp at h1 h2 h3
    have hD0 : 0 ≤ D := diam_nonneg
    have hle : ‖a - φ u‖ ≤ D := by
      rw [← dist_eq_norm]; exact dist_le_diam_of_mem hB (mem_range_self _) (mem_range_self _)
    rw [hxa, norm_neg, norm_mul] at hle ⊢
    rw [hxb, norm_mul]
    refine ⟨τ, eq_add_of_sub_eq hτ |>.trans (add_comm _ _), ?_, ?_, ?_⟩
    · nlinarith [norm_nonneg E]
    · nlinarith [norm_nonneg E]
    · have := norm_pos_iff.2 hE0
      nlinarith
  obtain ⟨τx, hx, hxa, hxb, hτx⟩ := side s hgs
  obtain ⟨τy, hy, -, -, hτy⟩ := side t hgt
  -- `(s, t)` is a neck pair.
  have hneck : IsNeckPair (1 / 4) φ s t := by
    refine ⟨by linarith [hs.2, ht.1, lt_of_le_of_ne hs.2 ht₀], ?_, ⟨t₀, ⟨hs.2, ht.1⟩, ?_⟩,
      ⟨s₀ + 1, ⟨ht.2, by linarith [hs.1]⟩, ?_⟩⟩
    · linarith [lt_of_le_of_ne ht.2 ht₂, lt_of_le_of_ne hs.1 hs₀.symm]
    · rw [norm_sub_rev] at hxb ⊢; linarith
    · rw [hp s₀]; linarith
  have hν : neckWidth (1 / 4) φ ≤ ‖φ s - φ t‖ :=
    csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨s, t, hneck, rfl⟩
  have hxy : ‖φ s - φ t‖ ≤ (|τx| + |τy|) * ‖E‖ := by
    rw [hx, hy, show m + I * τx * E - (m + I * τy * E) = I * ((τx - τy : ℝ) : ℂ) * E by
      push_cast; ring, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (norm_nonneg _)
  have ha : a ∈ K := hφK (mem_range_self _)
  have hb : b ∈ K := hφK (mem_range_self _)
  have hk : (2 + 2 * √5) * ((√5 - 1) / 4) = 2 := by
    linear_combination (1 / 2 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rcases le_total |τx| |τy| with h | h
  · refine ⟨_, _, ball_subset_of_triangle hK ha hb (hy ▸ hφK (mem_range_self t)) hτy, ?_⟩
    rw [mul_assoc, ← mul_assoc (2 + 2 * √5), hk]
    nlinarith [norm_nonneg E]
  · refine ⟨_, _, ball_subset_of_triangle hK ha hb (hx ▸ hφK (mem_range_self s)) hτx, ?_⟩
    rw [mul_assoc, ← mul_assoc (2 + 2 * √5), hk]
    nlinarith [norm_nonneg E]

/-- **The neck bound for convex curves.** Let `K` be a compact convex set with a nonempty
interior, and let `φ` parametrize the frontier of `K`. Then the frontier has an inscribed square
with `‖w‖ ≥ neckWidth (1/4) φ / (2 + 2 √5)`. This is the conjecture `neck_bound` for convex
curves, with the constant `1 / (2 + 2 √5) ≈ 0.1545`. It is a corollary of
`exists_square_neckWidth_le_of_convex`, which gives the larger constant `1 / √2`. -/
theorem neck_bound_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hc : IsCompact K)
    (hi : (interior K).Nonempty) {φ : ℝ → ℂ} (hφ : IsJordanParam φ) (hr : range φ = frontier K) :
    ∃ z w : ℂ, neckWidth (1 / 4) φ / (2 + 2 * √5) ≤ ‖w‖ ∧ z + w ∈ range φ ∧ z + I * w ∈ range φ ∧
      z - w ∈ range φ ∧ z - I * w ∈ range φ := by
  obtain ⟨z, w, -, hw, h₀, h₁, h₂, h₃⟩ :=
    exists_square_neckWidth_le_of_convex hK hc hi hφ.1 hφ.2.1 hr
  refine ⟨z, w, le_trans ?_ hw, h₀, h₁, h₂, h₃⟩
  have hν : 0 ≤ neckWidth (1 / 4) φ :=
    Real.sInf_nonneg (by rintro _ ⟨_, _, -, rfl⟩; exact norm_nonneg _)
  have h2 : √2 ≤ 2 + 2 * √5 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sqrt_nonneg 5]⟩
  exact div_le_div_of_nonneg_left hν (by positivity) h2

end InscribedSquare
