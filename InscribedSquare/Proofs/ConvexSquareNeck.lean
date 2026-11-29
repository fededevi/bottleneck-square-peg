import InscribedSquare.Proofs.ConvexSquare
import InscribedSquare.Proofs.NeckGuard
import InscribedSquare.Proofs.SupportLine

/-!
# Each inscribed square of a convex curve is at least as wide as the narrowest neck

Let `K` be a compact convex set with interior points, and let `φ` parametrize the frontier of `K`.
Let `ν = neckWidth (1/4) φ`. This file proves Theorem 4.1 of the paper
(`paper/paper.tex`): each inscribed rectangle has its longer side at least
`ν`, so each inscribed square has its side at least `ν`. The constant is sharp: a long thin box has
squares with side exactly `ν`.

- `not_beyond_corner`: Lemma 1 of the review. A convex set has no point beyond a right corner
  whose vertex is on the frontier. So the convex set is in the union of an inscribed rectangle and
  the four half-strips on its sides.
- `neckWidth_le_longSide_of_convex`: the longer side of each inscribed rectangle is at least `ν`.
- `neckWidth_le_side_of_square_of_convex`: the side `√2 ‖w‖` of each inscribed square is at least
  `ν`.
- `exists_square_neckWidth_le_of_convex`: with the theorem of Emch, there is an inscribed square
  with `‖w‖ ≥ ν / √2`. This is the neck bound conjecture for convex curves with the constant
  `1 / √2`.
- `neckWidth_le_width`: Lemma W of the review. The neck width is at most the width of a convex set
  that contains the curve, in each direction.

The proof for a rectangle with a diagonal of at most half the diameter `D` is in section 1.3 of the
review. A point `p` of a diameter pair is beyond one side of the rectangle. The convex set is in the
half-strip on that side, and `p` is higher than `D/4` above that side. A horizontal line at the
height `D/4` under the highest point of the curve cuts the curve in two points. These two points
are in the half-strip, so their distance is at most the length of the side, and they are a neck
pair. If the diagonal is longer than `D/2`, the bound `ν ≤ D/4` (`neckWidth_le_quarter_diam`)
gives the result. The proof does not use the injectivity of `φ`.
-/

open Complex ComplexConjugate Metric Set

namespace InscribedSquare

/-- **The corner lemma.** Let `n ≠ 0` be a support normal of `K` at `a`. Let `b` and `c` be points
of `K`, different from `a`, such that the angle `b a c` is a right angle. Then no point `z` of `K`
is beyond the corner: if `z` is on the far side of `a` from `c`, then `z` is not on the far side of
`a` from `b`. -/
theorem not_beyond_corner {K : Set ℂ} {a b c n z : ℂ} (hn : n ≠ 0) (ha : IsSupportNormal K a n)
    (hb : b ∈ K) (hc : c ∈ K) (hz : z ∈ K) (hab : b ≠ a) (hac : c ≠ a)
    (horth : ((b - a) * conj (c - a)).re = 0) (hbeyond : 0 < ((z - a) * conj (a - c)).re) :
    0 ≤ ((z - a) * conj (b - a)).re := by
  by_contra hneg
  push Not at hneg
  have h1 := ha b hb
  have h2 := ha c hc
  have h3 := ha z hz
  rw [show a - c = -(c - a) by ring, map_neg, mul_neg, neg_re, neg_pos] at hbeyond
  have hB := normSq_pos.2 (sub_ne_zero.2 hab)
  have hC := normSq_pos.2 (sub_ne_zero.2 hac)
  generalize b - a = B at *
  generalize c - a = C at *
  generalize z - a = Z at *
  -- The coordinates of a vector in the orthogonal basis `B`, `C`.
  have key : ∀ V : ℂ, normSq B * normSq C * (V * conj n).re =
      (V * conj B).re * normSq C * (B * conj n).re +
        (V * conj C).re * normSq B * (C * conj n).re := by
    intro V
    simp only [mul_re, conj_re, conj_im, normSq_apply] at horth ⊢
    linear_combination (n.re * (V.re * (B.im * C.im - B.re * C.re) - V.im * (B.re * C.im +
      B.im * C.re)) + n.im * (V.im * (B.re * C.re - B.im * C.im) - V.re * (B.re * C.im +
      B.im * C.re))) * horth
  have hZ := key Z
  have hBC := mul_pos hB hC
  have e1 : 0 ≤ (Z * conj B).re * normSq C * (B * conj n).re :=
    mul_nonneg_of_nonpos_of_nonpos (by nlinarith) h1
  have e2 : 0 ≤ (Z * conj C).re * normSq B * (C * conj n).re :=
    mul_nonneg_of_nonpos_of_nonpos (by nlinarith) h2
  have e3 : normSq B * normSq C * (Z * conj n).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hBC.le h3
  have hb0 : (B * conj n).re = 0 := by
    by_contra h
    have : (Z * conj B).re * normSq C * (B * conj n).re ≠ 0 :=
      mul_ne_zero (mul_ne_zero hneg.ne hC.ne') h
    exact this (by linarith)
  have hc0 : (C * conj n).re = 0 := by
    by_contra h
    have : (Z * conj C).re * normSq B * (C * conj n).re ≠ 0 :=
      mul_ne_zero (mul_ne_zero hbeyond.ne hB.ne') h
    exact this (by linarith)
  have hn' := key n
  rw [hb0, hc0, mul_conj, ofReal_re] at hn'
  simp only [mul_zero, add_zero, mul_eq_zero, hB.ne', hC.ne', false_or] at hn'
  exact hn (normSq_eq_zero.1 hn')

/-- **The cut of a curve above a half-strip.** Let `ψ` be a closed curve. If the points of `ψ`
above the real axis have their real part in `[0, s]`, and `ψ` has a point at a height more than
`r`, a point at a height at most 0, and two points at a distance at least `4 r`, then `ψ` has a
guarded pair `σ, τ` with `‖ψ σ - ψ τ‖ ≤ s`. The pair is on the horizontal line at the height `r`
under the highest point. -/
private lemma exists_guard_of_halfStrip {ψ : ℝ → ℂ} (hc : Continuous ψ)
    (hp : Function.Periodic ψ 1) {r s : ℝ} (hr : 0 < r) (hs : s ≤ 2 * r)
    (hstrip : ∀ t, 0 < (ψ t).im → 0 ≤ (ψ t).re ∧ (ψ t).re ≤ s)
    {a₀ p₀ q₀ : ℝ} (ha : (ψ a₀).im ≤ 0) (hpr : r < (ψ p₀).im) (hpq : 4 * r ≤ ‖ψ p₀ - ψ q₀‖) :
    ∃ c d σ τ, σ < τ ∧ τ < σ + 1 ∧ c ≤ σ ∧ σ ≤ d ∧ d ≤ τ ∧ τ ≤ c + 1 ∧
      r ≤ ‖ψ c - ψ σ‖ ∧ r ≤ ‖ψ d - ψ σ‖ ∧ ‖ψ σ - ψ τ‖ ≤ s := by
  -- The highest point `ψ β₀` of the curve, at the height `M`.
  obtain ⟨β₀, -, hβ₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMaxOn
    ⟨0, by simp⟩ (f := fun t => (ψ t).im) (by fun_prop)
  set M := (ψ β₀).im
  have hM : ∀ t, (ψ t).im ≤ M := fun t => by
    obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [hyt]
    exact hβ₀ (Ico_subset_Icc_self hy)
  have hpM := hM p₀
  set h := M - r
  have him : ∀ x y, |(ψ x).im - (ψ y).im| ≤ ‖ψ x - ψ y‖ := fun x y => by
    simpa using abs_im_le_norm (ψ x - ψ y)
  have hdist : ∀ x y, 0 < (ψ x).im → 0 < (ψ y).im →
      ‖ψ x - ψ y‖ ≤ s + |(ψ x).im - (ψ y).im| := by
    intro x y hx hy
    obtain ⟨hx1, hx2⟩ := hstrip x hx
    obtain ⟨hy1, hy2⟩ := hstrip y hy
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im]
    have : |(ψ x).re - (ψ y).re| ≤ s := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    linarith
  -- A point `ψ α` under the line, far from each point of the curve on the line.
  obtain ⟨α, hαh, hαfar⟩ : ∃ α, (ψ α).im < h ∧ ∀ σ, (ψ σ).im = h → r ≤ ‖ψ α - ψ σ‖ := by
    rcases le_or_gt (2 * r) M with hM2 | hM2
    · refine ⟨a₀, by linarith, fun σ hσ => ?_⟩
      have := him a₀ σ
      rw [hσ, abs_sub_comm, abs_of_nonneg (by linarith)] at this
      linarith
    · have hq : (ψ q₀).im < h := by
        by_contra hq
        push Not at hq
        have h1 := hdist p₀ q₀ (by linarith) (by linarith)
        have h2 : |(ψ p₀).im - (ψ q₀).im| ≤ r :=
          abs_sub_le_iff.2 ⟨by linarith, by linarith [hM q₀]⟩
        linarith
      refine ⟨q₀, hq, fun σ hσ => ?_⟩
      have h1 := hdist p₀ σ (by linarith) (by linarith)
      rw [hσ, abs_of_nonneg (by linarith)] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (ψ p₀) (ψ σ) (ψ q₀)
      rw [norm_sub_rev (ψ σ)] at h2
      linarith
  -- The parameters `α ≤ β ≤ α + 1` of the low point and of the highest point.
  obtain ⟨β, hβ, hββ₀⟩ := hp.exists_mem_Ico one_pos β₀ α
  have hβM : (ψ β).im = M := by rw [← hββ₀]
  have hgc : Continuous fun t => (ψ t).im := by fun_prop
  obtain ⟨σ, hσ, hσh⟩ := intermediate_value_Icc hβ.1 hgc.continuousOn
    (show h ∈ Icc (ψ α).im (ψ β).im by constructor <;> linarith)
  obtain ⟨τ, hτ, hτh⟩ := intermediate_value_Icc' hβ.2.le hgc.continuousOn
    (show h ∈ Icc (ψ (α + 1)).im (ψ β).im by rw [hp α]; constructor <;> linarith)
  simp only at hσh hτh
  have hσα : σ ≠ α := by rintro rfl; linarith
  have hσβ : σ ≠ β := by rintro rfl; linarith
  have hτβ : τ ≠ β := by rintro rfl; linarith
  have hτα : τ ≠ α + 1 := by rintro rfl; rw [hp α] at hτh; linarith
  have hσ' := lt_of_le_of_ne hσ.1 hσα.symm
  have hσ'' := lt_of_le_of_ne hσ.2 hσβ
  have hτ' := lt_of_le_of_ne hτ.1 hτβ.symm
  have hτ'' := lt_of_le_of_ne hτ.2 hτα
  refine ⟨α, β, σ, τ, by linarith, by linarith, hσ.1, hσ.2, hτ.1, hτ.2, hαfar σ hσh, ?_, ?_⟩
  · have := him β σ
    rw [hβM, hσh, abs_of_nonneg (by linarith)] at this
    linarith
  · have := hdist σ τ (by linarith) (by linarith)
    rw [hσh, hτh, sub_self, abs_zero, add_zero] at this
    exact this

/-- **One side of a rectangle that a far point faces.** Let `o ± e ± f` be a rectangle with its
vertices on the frontier of `K`, with `f = i τ e` and `τ > 0`, and with a diagonal of at most half
the diameter `D`. Let `p, q` be a diameter pair with `‖p - o‖ ≥ D/2`, and let `p` be beyond the
side `o ± e + f`. Then the neck width is at most the length `2 ‖e‖` of that side. -/
private lemma neckWidth_le_side_of_beyond {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hr : range φ = frontier K) {o e f : ℂ} {τ : ℝ} (he : e ≠ 0) (hτ : 0 < τ)
    (hf : f = I * τ * e) (h₁ : o + e + f ∈ range φ) (h₂ : o - e + f ∈ range φ)
    (h₃ : o - e - f ∈ range φ) (h₄ : o + e - f ∈ range φ)
    (hd : 4 * (‖e‖ ^ 2 + ‖f‖ ^ 2) ≤ (diam (range φ) / 2) ^ 2) {p q : ℂ} (hpC : p ∈ range φ)
    (hqC : q ∈ range φ) (hpq : diam (range φ) ≤ ‖p - q‖) (hpo : diam (range φ) / 2 ≤ ‖p - o‖)
    (hbeyond : ‖f‖ ^ 2 < ((p - o) * conj f).re) :
    neckWidth (1 / 4) φ ≤ 2 * ‖e‖ := by
  set D := diam (range φ)
  set E := ‖e‖
  have hE : 0 < E := norm_pos_iff.2 he
  have hF : ‖f‖ = τ * E := by
    rw [hf, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have hD0 : 0 ≤ D := diam_nonneg
  have hD : 4 * E ≤ D := by nlinarith [sq_nonneg (τ * E)]
  have hKfr : frontier K ⊆ K := hKc.isClosed.frontier_subset
  have hφK : ∀ t, φ t ∈ K := fun t => hKfr (hr ▸ mem_range_self t)
  -- The frame with origin `a = o - e + f`: the coordinates of `z` are `(z - a) * conj e`.
  set a := o - e + f
  have hNe : e * conj e = ((E ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hfre : ∀ z : ℂ, (z * conj f).re = τ * (z * conj e).im := fun z => by
    rw [hf]; simp [mul_re, mul_im]; ring
  have hef : (e * conj f).re = 0 := by rw [hfre, hNe, ofReal_im, mul_zero]
  have hf0 : f ≠ 0 := by
    rw [hf]; exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hτ.ne')) he
  -- The half-strip: a point of `K` above the side `a b` is between the lines of the other sides.
  have hE2 : E ^ 2 = e.re * e.re + e.im * e.im := by rw [← normSq_apply, normSq_eq_norm_sq]
  have hb : o + e + f ∈ K := hKfr (hr ▸ h₁)
  have ha : a ∈ K := hKfr (hr ▸ h₂)
  obtain ⟨n, hn1, hn⟩ := exists_unit_supportNormal hK hi (hr ▸ h₂)
  obtain ⟨m, hm1, hm⟩ := exists_unit_supportNormal hK hi (hr ▸ h₁)
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn1
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm1
  subst hf
  have hba : o + e + I * τ * e ≠ a := by
    simp only [a]; intro h; apply he; linear_combination h / 2
  have hca : o - e - I * τ * e ≠ a := by
    simp only [a]; intro h; apply hf0; linear_combination -h / 2
  have hab : a ≠ o + e + I * τ * e := hba.symm
  have hcb : o + e - I * τ * e ≠ o + e + I * τ * e := by
    intro h; apply hf0; linear_combination -h / 2
  -- The coordinates `X z = ((z - a) * conj e).re` and `Y z = ((z - a) * conj e).im`.
  have hstrip : ∀ z ∈ K, 0 < ((z - a) * conj e).im →
      0 ≤ ((z - a) * conj e).re ∧ ((z - a) * conj e).re ≤ 2 * E ^ 2 := by
    intro z hz hzY
    constructor
    · have := not_beyond_corner hn0 hn hb (hKfr (hr ▸ h₃)) hz hba hca
        (by simp only [a, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
              I_re, I_im, ofReal_re, ofReal_im]; ring)
        (by have : ((z - a) * conj (a - (o - e - I * τ * e))).re =
                2 * τ * ((z - a) * conj e).im := by
              simp only [a, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
                I_re, I_im, ofReal_re, ofReal_im]; ring
            rw [this]; positivity)
      have h' : ((z - a) * conj (o + e + I * τ * e - a)).re = 2 * ((z - a) * conj e).re := by
        simp only [a, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
          I_re, I_im, ofReal_re, ofReal_im]; ring
      linarith
    · have := not_beyond_corner hm0 hm ha (hKfr (hr ▸ h₄)) hz hab hcb
        (by simp only [a, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
              I_re, I_im, ofReal_re, ofReal_im]; ring)
        (by have : ((z - (o + e + I * τ * e)) * conj (o + e + I * τ * e -
                (o + e - I * τ * e))).re = 2 * τ * ((z - a) * conj e).im := by
              simp only [a, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
                I_re, I_im, ofReal_re, ofReal_im]; ring
            rw [this]; positivity)
      have h' : ((z - (o + e + I * τ * e)) * conj (a - (o + e + I * τ * e))).re =
          4 * E ^ 2 - 2 * ((z - a) * conj e).re := by
        rw [hE2]
        simp only [a, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
          I_re, I_im, ofReal_re, ofReal_im]; ring
      linarith
  -- The curve in the frame.
  set ψ : ℝ → ℂ := fun t => (φ t - a) * conj e
  have hψn : ∀ x y, ‖ψ x - ψ y‖ = ‖φ x - φ y‖ * E := fun x y => by
    simp only [ψ, ← sub_mul, sub_sub_sub_cancel_right, norm_mul, Complex.norm_conj, E]
  obtain ⟨a₀, ha₀⟩ := h₂
  have hDp : 0 < D := by linarith
  obtain ⟨p₀, rfl⟩ := hpC
  obtain ⟨q₀, rfl⟩ := hqC
  -- The point `p` is higher than `D / 4` in the frame, measured in the unit `E`.
  have hpY : E * D / 4 < (ψ p₀).im := by
    have hY : 0 < (ψ p₀).im := by
      have h' : ((I * τ * e - e) * conj (I * τ * e)).re = (τ * E) ^ 2 := by
        rw [mul_pow, hE2]
        simp only [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, I_re, I_im, ofReal_re,
          ofReal_im]
        ring
      have : ((φ p₀ - o) * conj (I * τ * e)).re = τ * (ψ p₀).im + (τ * E) ^ 2 := by
        rw [show φ p₀ - o = (φ p₀ - a) + (I * τ * e - e) by simp only [a]; ring, add_mul,
          add_re, hfre (φ p₀ - a), h']
      rw [hF, this] at hbeyond
      nlinarith
    obtain ⟨hx0, hx1⟩ := hstrip _ (hφK p₀) hY
    have hpo' : (φ p₀ - o) * conj e = ψ p₀ - (E ^ 2 : ℝ) + I * (τ * E ^ 2 : ℝ) := by
      simp only [ψ, a]
      rw [show (φ p₀ - o) * conj e = (φ p₀ - (o - e + I * τ * e)) * conj e - e * conj e +
        I * τ * (e * conj e) by ring, hNe]
      push_cast; ring
    have hn2 : (‖φ p₀ - o‖ * E) ^ 2 =
        ((ψ p₀).re - E ^ 2) ^ 2 + ((ψ p₀).im + τ * E ^ 2) ^ 2 := by
      rw [show ‖φ p₀ - o‖ * E = ‖(φ p₀ - o) * conj e‖ by rw [norm_mul, Complex.norm_conj],
        hpo', ← normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re,
        ofReal_im]
      ring
    rw [hF] at hd
    have h1 : (E * D / 2) ^ 2 ≤ (‖φ p₀ - o‖ * E) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hpo hE.le
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((ψ p₀).re - E ^ 2) ^ 2 ≤ (E ^ 2) ^ 2 := by nlinarith
    have h3 : E ^ 2 * (E ^ 2 + (τ * E) ^ 2) ≤ (E * D / 4) ^ 2 := by nlinarith
    by_contra hcon
    push Not at hcon
    have hR : 0 < E * D / 4 := by positivity
    have h4 : ((ψ p₀).im + τ * E ^ 2) ^ 2 ≤ (E * D / 4 + τ * E ^ 2) ^ 2 :=
      pow_le_pow_left₀ (add_pos hY (by positivity)).le (by linarith) 2
    have h5 : E * D / 4 ≤ τ * E ^ 2 := by nlinarith
    nlinarith [pow_pos hE 4]
  have hED : E * (4 * E) ≤ E * D := mul_le_mul_of_nonneg_left hD hE.le
  have hpq' : D * E ≤ ‖φ p₀ - φ q₀‖ * E := mul_le_mul_of_nonneg_right hpq hE.le
  obtain ⟨c, d, σ, ρ, hσρ, hρσ, hcσ, hσd, hdρ, hρc, hc', hd', hside⟩ :=
    exists_guard_of_halfStrip (ψ := ψ) (by fun_prop) (fun t => by simp only [ψ, hp t])
      (r := E * D / 4) (s := 2 * E ^ 2) (by positivity) (by linarith)
      (fun t ht => hstrip _ (hφK t) ht) (a₀ := a₀) (p₀ := p₀) (q₀ := q₀)
      (by simp only [ψ, ha₀, sub_self, zero_mul, zero_im, le_refl]) hpY
      (by rw [hψn]; linarith)
  rw [hψn] at hc' hd' hside
  have hfar : ∀ x y, E * D / 4 ≤ ‖φ x - φ y‖ * E → 1 / 4 * D ≤ ‖φ x - φ y‖ := fun x y h =>
    le_of_mul_le_mul_right (by linarith) hE
  have hneck : IsNeckPair (1 / 4) φ σ ρ :=
    isNeckPair_of_guard hp hσρ hρσ hcσ hσd hdρ hρc (hfar _ _ hc') (hfar _ _ hd')
  have h1 := neckWidth_le_of_isNeckPair hneck
  have h2 : ‖φ σ - φ ρ‖ ≤ 2 * E := le_of_mul_le_mul_right (by linarith) hE
  linarith

/-- **The longer side of an inscribed rectangle, for one orientation.** This is the theorem
`neckWidth_le_longSide_of_convex` for a rectangle `o ± e ± f` with `f = i τ e` and `τ > 0`. -/
private lemma neckWidth_le_longSide_of_oriented {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hr : range φ = frontier K) {o e f : ℂ} {τ : ℝ} (he : e ≠ 0) (hτ : 0 < τ)
    (hf : f = I * τ * e) (h₁ : o + e + f ∈ range φ) (h₂ : o - e + f ∈ range φ)
    (h₃ : o - e - f ∈ range φ) (h₄ : o + e - f ∈ range φ) :
    neckWidth (1 / 4) φ ≤ 2 * max ‖e‖ ‖f‖ := by
  set D := diam (range φ)
  have hD0 : 0 ≤ D := diam_nonneg
  have hme : ‖e‖ ≤ max ‖e‖ ‖f‖ := le_max_left _ _
  have hmf : ‖f‖ ≤ max ‖e‖ ‖f‖ := le_max_right _ _
  have hE : 0 < ‖e‖ := norm_pos_iff.2 he
  have hF : ‖f‖ = τ * ‖e‖ := by
    rw [hf, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  by_cases hd : 4 * (‖e‖ ^ 2 + ‖f‖ ^ 2) ≤ (D / 2) ^ 2
  swap
  · -- A long diagonal: the bound `ν ≤ D / 4` is enough.
    push Not at hd
    have hq := neckWidth_le_quarter_diam hc hp
    have he2 := pow_le_pow_left₀ (norm_nonneg e) hme 2
    have hf2 := pow_le_pow_left₀ (norm_nonneg f) hmf 2
    have hm0 : 0 ≤ max ‖e‖ ‖f‖ := hE.le.trans hme
    have : D ≤ 8 * max ‖e‖ ‖f‖ := by
      by_contra h
      push Not at h
      nlinarith [mul_lt_mul'' h h (by positivity) (by positivity)]
    linarith
  -- A short diagonal: a point of a diameter pair is beyond one side.
  have hD : 4 * ‖e‖ ≤ D := by nlinarith [sq_nonneg ‖f‖]
  have hfre : ∀ z : ℂ, (z * conj f).re = τ * (z * conj e).im := fun z => by
    rw [hf]; simp [mul_re, mul_im]; ring
  have hτ' : 0 < 1 / τ := by positivity
  have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ.ne'
  have hf0 : f ≠ 0 := norm_pos_iff.1 (by rw [hF]; positivity)
  have key : ∀ p q, p ∈ range φ → q ∈ range φ → D ≤ ‖p - q‖ → D / 2 ≤ ‖p - o‖ →
      neckWidth (1 / 4) φ ≤ 2 * max ‖e‖ ‖f‖ := by
    intro p q hpC hqC hpq hpo
    by_cases b1 : ‖f‖ ^ 2 < ((p - o) * conj f).re
    · exact (neckWidth_le_side_of_beyond hK hKc hi hc hp hr he hτ hf h₁ h₂ h₃ h₄ hd hpC hqC
        hpq hpo b1).trans (by linarith)
    by_cases b2 : ‖e‖ ^ 2 < ((p - o) * conj e).re
    · refine (neckWidth_le_side_of_beyond (o := o) (e := -f) (f := e) (τ := 1 / τ) hK hKc hi hc
        hp hr (neg_ne_zero.2 hf0) hτ' ?_ ?_ ?_ ?_ ?_ ?_ hpC hqC hpq hpo b2).trans ?_
      · rw [hf]; push_cast
        rw [show I * (1 / (τ : ℂ)) * -(I * τ * e) = -(I ^ 2) * (τ / τ) * e by ring,
          div_self hτc, I_sq]
        ring
      · rw [show o + -f + e = o + e - f by ring]; exact h₄
      · rw [show o - -f + e = o + e + f by ring]; exact h₁
      · rw [show o - -f - e = o - e + f by ring]; exact h₂
      · rw [show o + -f - e = o - e - f by ring]; exact h₃
      · rw [norm_neg]; linarith
      · rw [norm_neg]; linarith
    by_cases b3 : ‖-f‖ ^ 2 < ((p - o) * conj (-f)).re
    · refine (neckWidth_le_side_of_beyond (o := o) (e := -e) (f := -f) (τ := τ) hK hKc hi hc
        hp hr (neg_ne_zero.2 he) hτ (by rw [hf]; ring) ?_ ?_ ?_ ?_ ?_ hpC hqC hpq hpo
        b3).trans ?_
      · rw [show o + -e + -f = o - e - f by ring]; exact h₃
      · rw [show o - -e + -f = o + e - f by ring]; exact h₄
      · rw [show o - -e - -f = o + e + f by ring]; exact h₁
      · rw [show o + -e - -f = o - e + f by ring]; exact h₂
      · rw [norm_neg, norm_neg]; exact hd
      · rw [norm_neg]; linarith
    by_cases b4 : ‖-e‖ ^ 2 < ((p - o) * conj (-e)).re
    · refine (neckWidth_le_side_of_beyond (o := o) (e := f) (f := -e) (τ := 1 / τ) hK hKc hi hc
        hp hr hf0 hτ' ?_ ?_ ?_ ?_ ?_ ?_ hpC hqC hpq hpo b4).trans ?_
      · rw [hf]; push_cast
        rw [show I * (1 / (τ : ℂ)) * (I * τ * e) = I ^ 2 * (τ / τ) * e by ring,
          div_self hτc, I_sq]
        ring
      · rw [show o + f + -e = o - e + f by ring]; exact h₂
      · rw [show o - f + -e = o - e - f by ring]; exact h₃
      · rw [show o - f - -e = o + e - f by ring]; exact h₄
      · rw [show o + f - -e = o + e + f by ring]; exact h₁
      · rw [norm_neg]; linarith
      · linarith
    -- Else `p` is in the closed rectangle, so `‖p - o‖` is at most half the diagonal.
    exfalso
    push Not at b1 b2 b3 b4
    rw [map_neg, mul_neg, neg_re, norm_neg] at b3 b4
    rw [hfre] at b1 b3
    rw [hF] at b1 b3 hd
    set X := ((p - o) * conj e).re
    set Y := ((p - o) * conj e).im
    have hn : (‖p - o‖ * ‖e‖) ^ 2 = X ^ 2 + Y ^ 2 := by
      rw [show ‖p - o‖ * ‖e‖ = ‖(p - o) * conj e‖ by rw [norm_mul, Complex.norm_conj],
        ← normSq_eq_norm_sq, normSq_apply]
      ring
    have hX : X ^ 2 ≤ (‖e‖ ^ 2) ^ 2 := by nlinarith
    have hY : Y ^ 2 ≤ (τ * ‖e‖ ^ 2) ^ 2 := by
      have h1 : Y ≤ τ * ‖e‖ ^ 2 := by nlinarith
      have h2 : -(τ * ‖e‖ ^ 2) ≤ Y := by nlinarith
      nlinarith
    have hpo2 : (D / 2 * ‖e‖) ^ 2 ≤ (‖p - o‖ * ‖e‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hpo hE.le) 2
    have hDp : 0 < D := by linarith
    nlinarith [mul_pos (mul_pos hDp hDp) (pow_pos hE 2)]
  obtain ⟨s, t, -, -, hst⟩ := exists_diam_le_norm hc hp
  rcases le_or_gt (D / 2) ‖φ t - o‖ with h | h
  · exact key _ _ (mem_range_self t) (mem_range_self s) hst h
  · refine key _ _ (mem_range_self s) (mem_range_self t) (by rwa [norm_sub_rev]) ?_
    have := norm_sub_le_norm_sub_add_norm_sub (φ t) o (φ s)
    rw [norm_sub_rev o] at this
    linarith

/-- **Theorem C\*: the longer side of each inscribed rectangle of a convex curve is at least the
neck width.** Let `K` be a compact convex set with interior points, and let `φ` be a continuous
map with period 1 onto the frontier of `K`. Let `o ± e ± f` be a rectangle with its four vertices
on the curve, where `e ≠ 0`, `f ≠ 0` and `e ⊥ f`. Then `neckWidth (1/4) φ ≤ 2 max ‖e‖ ‖f‖`. The
two sides of the rectangle are `2 ‖e‖` and `2 ‖f‖`. -/
theorem neckWidth_le_longSide_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hr : range φ = frontier K) {o e f : ℂ} (he : e ≠ 0) (hf : f ≠ 0) (hef : (e * conj f).re = 0)
    (h₁ : o + e + f ∈ range φ) (h₂ : o - e + f ∈ range φ) (h₃ : o - e - f ∈ range φ)
    (h₄ : o + e - f ∈ range φ) :
    neckWidth (1 / 4) φ ≤ 2 * max ‖e‖ ‖f‖ := by
  -- The vector `f` is `i τ e` for a real `τ ≠ 0`.
  have hre : (f / e).re = 0 := by
    rw [div_re]
    simp only [mul_re, conj_re, conj_im] at hef
    rw [← add_div]
    exact div_eq_zero_iff.2 (Or.inl (by linarith))
  have hτf : f = I * ((f / e).im : ℝ) * e := by
    calc f = (f / e) * e := (div_mul_cancel₀ f he).symm
      _ = ((f / e).re + (f / e).im * I) * e := by rw [re_add_im]
      _ = I * ((f / e).im : ℝ) * e := by rw [hre]; push_cast; ring
  set τ := (f / e).im
  rcases lt_trichotomy τ 0 with hτ | hτ | hτ
  · have := neckWidth_le_longSide_of_oriented (o := o) (e := -e) (f := f) (τ := -τ) hK hKc hi hc
      hp hr (neg_ne_zero.2 he) (by linarith) (by rw [hτf]; push_cast; ring)
      (by rw [show o + -e + f = o - e + f by ring]; exact h₂)
      (by rw [show o - -e + f = o + e + f by ring]; exact h₁)
      (by rw [show o - -e - f = o + e - f by ring]; exact h₄)
      (by rw [show o + -e - f = o - e - f by ring]; exact h₃)
    rwa [norm_neg] at this
  · exact absurd (by rw [hτf, hτ]; simp) hf
  · exact neckWidth_le_longSide_of_oriented hK hKc hi hc hp hr he hτ hτf h₁ h₂ h₃ h₄

/-- **Theorem C\* for squares: each inscribed square of a convex curve is at least as wide as the
narrowest neck.** Let `K` be a compact convex set with interior points, and let `φ` be a
continuous map with period 1 onto the frontier of `K`. Each square `z ± w`, `z ± i w` with
`w ≠ 0` and its four vertices on the curve has its side `√2 ‖w‖` at least `neckWidth (1/4) φ`.
The bound is sharp: a long thin box has inscribed squares with side equal to the neck width. -/
theorem neckWidth_le_side_of_square_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hr : range φ = frontier K) {z w : ℂ} (hw : w ≠ 0) (h₀ : z + w ∈ range φ)
    (h₁ : z + I * w ∈ range φ) (h₂ : z - w ∈ range φ) (h₃ : z - I * w ∈ range φ) :
    neckWidth (1 / 4) φ ≤ √2 * ‖w‖ := by
  have hp2 : ‖(1 : ℂ) + I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hm2 : ‖(1 : ℂ) - I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hne : ‖(1 + I) * w / 2‖ = √2 * ‖w‖ / 2 := by
    rw [norm_div, norm_mul, hp2]; norm_num
  have hnf : ‖(1 - I) * w / 2‖ = √2 * ‖w‖ / 2 := by
    rw [norm_div, norm_mul, hm2]; norm_num
  have hw0 := norm_pos_iff.2 hw
  have he0 : (1 + I) * w / 2 ≠ 0 := norm_pos_iff.1 (by rw [hne]; positivity)
  have hf0 : (1 - I) * w / 2 ≠ 0 := norm_pos_iff.1 (by rw [hnf]; positivity)
  have hef : ((1 + I) * w / 2 * conj ((1 - I) * w / 2)).re = 0 := by
    simp only [mul_re, mul_im, div_re, div_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im,
      one_re, one_im, I_re, I_im]
    norm_num
    ring
  have := neckWidth_le_longSide_of_convex hK hKc hi hc hp hr (o := z) he0 hf0 hef
    (by rw [show z + (1 + I) * w / 2 + (1 - I) * w / 2 = z + w by ring]; exact h₀)
    (by rw [show z - (1 + I) * w / 2 + (1 - I) * w / 2 = z - I * w by ring]; exact h₃)
    (by rw [show z - (1 + I) * w / 2 - (1 - I) * w / 2 = z - w by ring]; exact h₂)
    (by rw [show z + (1 + I) * w / 2 - (1 - I) * w / 2 = z + I * w by ring]; exact h₁)
  rw [hne, hnf, max_self] at this
  linarith

/-- **The neck bound for convex curves with the constant `1/√2`.** Let `K` be a compact convex set
with interior points, and let `φ` be a continuous map with period 1 onto the frontier of `K`. Then
the curve has an inscribed square `z ± w`, `z ± i w` with `w ≠ 0` and
`‖w‖ ≥ neckWidth (1/4) φ / √2`. The theorem of Emch gives the square, and
`neckWidth_le_side_of_square_of_convex` gives the bound. -/
theorem exists_square_neckWidth_le_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hr : range φ = frontier K) :
    ∃ z w : ℂ, w ≠ 0 ∧ neckWidth (1 / 4) φ / √2 ≤ ‖w‖ ∧ z + w ∈ range φ ∧
      z + I * w ∈ range φ ∧ z - w ∈ range φ ∧ z - I * w ∈ range φ := by
  obtain ⟨-, -, -, -, ⟨z, w, hw, rfl, rfl, rfl, rfl⟩, h₀, h₁, h₂, h₃⟩ :=
    hasInscribedSquare_of_convex hK hKc hi
  rw [← hr] at h₀ h₁ h₂ h₃
  refine ⟨z, w, hw, ?_, h₀, h₁, h₂, h₃⟩
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact neckWidth_le_side_of_square_of_convex hK hKc hi hc hp hr hw h₀ h₁ h₂ h₃

/-- **Lemma W: the neck width is at most the width in each direction.** Let `φ` be a continuous
map with period 1 into a convex set `K`, and let `u` be a unit vector. If `K` is between the two
lines `⟪z, u⟫ = lo` and `⟪z, u⟫ = hi`, then `neckWidth (1/4) φ ≤ hi - lo`. The proof cuts the
curve with the line in the direction `u` through the midpoint of a diameter. -/
theorem neckWidth_le_width {K : Set ℂ} (hK : Convex ℝ K) {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) (hφK : range φ ⊆ K) {u : ℂ} (hu : ‖u‖ = 1) {lo hi : ℝ}
    (hlo : ∀ z ∈ K, lo ≤ (z * conj u).re) (hhi : ∀ z ∈ K, (z * conj u).re ≤ hi) :
    neckWidth (1 / 4) φ ≤ hi - lo := by
  set D := diam (range φ)
  rcases le_or_gt (D / 4) (hi - lo) with hw | hw
  · exact (neckWidth_le_quarter_diam hc hp).trans hw
  obtain ⟨s₀, t₀, hst, hts, hD⟩ := exists_diam_le_norm hc hp
  have hK₀ := hφK (mem_range_self s₀)
  have hK₁ := hφK (mem_range_self t₀)
  set m := (φ s₀ + φ t₀) / 2
  have hm : m ∈ K := by
    convert hK hK₀ hK₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) using 1
    simp only [m, Complex.real_smul]
    push_cast
    ring
  -- Two points of `K` on a line in the direction `u` have a distance at most `hi - lo`.
  have hline : ∀ x ∈ K, ∀ y ∈ K, ((x - y) * conj u).im = 0 → ‖x - y‖ ≤ hi - lo := by
    intro x hx y hy hxy
    rw [show ‖x - y‖ = ‖(x - y) * conj u‖ by rw [norm_mul, Complex.norm_conj, hu, mul_one],
      ← abs_re_eq_norm.2 hxy, sub_mul, sub_re]
    exact abs_sub_le_iff.2 ⟨by linarith [hhi x hx, hlo y hy], by linarith [hhi y hy, hlo x hx]⟩
  set g : ℝ → ℝ := fun t => ((φ t - m) * conj u).im
  have hg : Continuous g := by fun_prop
  have hgt : g t₀ = -g s₀ := by
    simp only [g, m]
    rw [← neg_im, ← neg_mul]
    ring_nf
  have hg1 : g (s₀ + 1) = g s₀ := by simp only [g, hp s₀]
  have hD0 : 0 ≤ D := diam_nonneg
  have hgs : g s₀ ≠ 0 := by
    intro h0
    have := hline _ hK₁ _ hK₀ (by
      rw [show φ t₀ - φ s₀ = (φ t₀ - m) - (φ s₀ - m) by ring, sub_mul, sub_im]
      change g t₀ - g s₀ = 0
      rw [hgt, h0]; ring)
    linarith
  have hgt0 : g t₀ ≠ 0 := by rw [hgt]; exact neg_ne_zero.2 hgs
  have h0 : ∀ a b, g b = -g a → (0 : ℝ) ∈ uIcc (g a) (g b) := fun a b h => by
    rw [h, mem_uIcc]
    rcases le_total (g a) 0 with h' | h'
    · exact Or.inl ⟨h', by linarith⟩
    · exact Or.inr ⟨by linarith, h'⟩
  obtain ⟨σ, hσ, hgσ⟩ := intermediate_value_uIcc hg.continuousOn (h0 s₀ t₀ hgt)
  obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_uIcc hg.continuousOn
    (h0 t₀ (s₀ + 1) (by rw [hg1, hgt, neg_neg]))
  rw [uIcc_of_le hst] at hσ
  rw [uIcc_of_le hts] at hτ
  have hσ₀ : σ ≠ s₀ := by rintro rfl; exact hgs hgσ
  have hσ₁ : σ ≠ t₀ := by rintro rfl; exact hgt0 hgσ
  have hτ₀ : τ ≠ t₀ := by rintro rfl; exact hgt0 hgτ
  have hτ₁ : τ ≠ s₀ + 1 := by rintro rfl; rw [hg1] at hgτ; exact hgs hgτ
  have hσK := hφK (mem_range_self σ)
  have hσm : ‖φ σ - m‖ ≤ hi - lo := hline _ hσK _ hm hgσ
  -- The ends of the diameter are far from `φ σ`.
  have hfar : ∀ x, ‖x - m‖ = ‖φ t₀ - φ s₀‖ / 2 → 1 / 4 * D ≤ ‖x - φ σ‖ := fun x hx => by
    have := norm_sub_le_norm_sub_add_norm_sub x (φ σ) m
    linarith
  have hσt := lt_of_le_of_ne hσ.2 hσ₁
  have h₀m : ‖φ s₀ - m‖ = ‖φ t₀ - φ s₀‖ / 2 := by
    rw [show φ s₀ - m = -((φ t₀ - φ s₀) / 2) by simp only [m]; ring, norm_neg, norm_div]
    norm_num
  have h₁m : ‖φ t₀ - m‖ = ‖φ t₀ - φ s₀‖ / 2 := by
    rw [show φ t₀ - m = (φ t₀ - φ s₀) / 2 by simp only [m]; ring, norm_div]
    norm_num
  have hneck : IsNeckPair (1 / 4) φ σ τ :=
    isNeckPair_of_guard hp (hσt.trans_le hτ.1)
      (by linarith [lt_of_le_of_ne hτ.2 hτ₁, lt_of_le_of_ne hσ.1 hσ₀.symm])
      hσ.1 hσ.2 hτ.1 hτ.2
      (hfar _ h₀m) (hfar _ h₁m)
  refine (neckWidth_le_of_isNeckPair hneck).trans (hline _ hσK _ (hφK (mem_range_self τ)) ?_)
  rw [show φ σ - φ τ = (φ σ - m) - (φ τ - m) by ring, sub_mul, sub_im]
  change g σ - g τ = 0
  rw [hgσ, hgτ, sub_self]

end InscribedSquare
