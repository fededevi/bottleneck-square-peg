import InscribedSquare.Definitions.Polygons

/-!
# No square on two lines that cross at an angle other than a right angle

Let `L₁` and `L₂` be two lines through a point `p`, with the directions `d₁` and `d₂`. If the
lines are not parallel and not perpendicular, then the four vertices of a square are never all on
`L₁ ∪ L₂`.

The proof uses the quadratic form `Q(x) = ℓ₁(x) ℓ₂(x)`, where `ℓⱼ(x)` is the cross product of `x`
and `dⱼ`. The form is zero on `L₁ ∪ L₂ - p`. Let `u = z - p`. The four values
`Q(u ± w) = Q(u ± i w) = 0` give `ℓ₁(u) = ℓ₂(u) = 0`, because `ℓ₁` and `ℓ₂` are independent. Then
`Q(w) = Q(i w) = 0`. So each of `w` and `i w` is on one of the two lines. They are not on the same
line, because `w ≠ 0`. They are not on different lines, because the lines are not perpendicular.
-/

open Complex ComplexConjugate Set

namespace InscribedSquare

/-- The algebraic core, in real coordinates. Here `u = (s, t)`, `w = (x, y)`, `d₁ = (a, b)` and
`d₂ = (c, e)`, and `ℓ₁(q) = q₂ a - q₁ b`, `ℓ₂(q) = q₂ c - q₁ e`. -/
private lemma two_lines_aux {s t x y a b c e : ℝ} (hw : x ^ 2 + y ^ 2 ≠ 0)
    (hpar : b * c - a * e ≠ 0) (hperp : a * c + b * e ≠ 0)
    (h0 : ((t + y) * a - (s + x) * b) * ((t + y) * c - (s + x) * e) = 0)
    (h1 : ((t + x) * a - (s - y) * b) * ((t + x) * c - (s - y) * e) = 0)
    (h2 : ((t - y) * a - (s - x) * b) * ((t - y) * c - (s - x) * e) = 0)
    (h3 : ((t - x) * a - (s + y) * b) * ((t - x) * c - (s + y) * e) = 0) : False := by
  have hdet : (x ^ 2 + y ^ 2) * (b * c - a * e) ≠ 0 := mul_ne_zero hw hpar
  -- The values of `ℓ₁` and `ℓ₂` at `u` are zero.
  have hα : (t * a - s * b) * ((x ^ 2 + y ^ 2) * (b * c - a * e)) = 0 := by
    linear_combination
      (1 / 2 * (x * a + y * b)) * (h0 - h2) - (1 / 2 * (y * a - x * b)) * (h1 - h3)
  have hβ : (t * c - s * e) * ((x ^ 2 + y ^ 2) * (b * c - a * e)) = 0 := by
    linear_combination
      (-1 / 2 * (x * c + y * e)) * (h0 - h2) + (1 / 2 * (y * c - x * e)) * (h1 - h3)
  have hα0 := (mul_eq_zero.1 hα).resolve_right hdet
  have hβ0 := (mul_eq_zero.1 hβ).resolve_right hdet
  -- Then `Q(w) = Q(i w) = 0`.
  have hQw : (y * a - x * b) * (y * c - x * e) = 0 := by
    linear_combination (1 / 2) * (h0 + h2) - (t * c - s * e) * hα0
  have hQiw : (x * a + y * b) * (x * c + y * e) = 0 := by
    linear_combination (1 / 2) * (h1 + h3) - (t * c - s * e) * hα0
  have hd₁ : a ^ 2 + b ^ 2 ≠ 0 := fun h => hpar (by
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb])
  have hd₂ : c ^ 2 + e ^ 2 ≠ 0 := fun h => hpar (by
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg e]
    have he : e = 0 := by nlinarith [sq_nonneg c, sq_nonneg e]
    simp [hc, he])
  rcases mul_eq_zero.1 hQw with h | h <;> rcases mul_eq_zero.1 hQiw with h' | h'
  · exact mul_ne_zero hw hd₁ (by linear_combination (y * a - x * b) * h + (x * a + y * b) * h')
  · exact mul_ne_zero hw hperp (by linear_combination (y * c - x * e) * h + (x * a + y * b) * h')
  · exact mul_ne_zero hw hperp (by linear_combination (y * a - x * b) * h + (x * c + y * e) * h')
  · exact mul_ne_zero hw hd₂ (by linear_combination (y * c - x * e) * h + (x * c + y * e) * h')

/-- A point on the line through `p` with the direction `d` has `((q - p) * conj d).im = 0`. -/
private lemma im_eq_zero_of_mem_line {p d q : ℂ} (h : q ∈ range fun t : ℝ => p + t * d) :
    ((q - p) * conj d).im = 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [add_sub_cancel_left, mul_assoc, mul_conj, ← ofReal_mul, ofReal_im]

/-- **No square on two lines at an angle other than a right angle.** Let `L₁` and `L₂` be the
lines through `p` with the directions `d₁` and `d₂`. The lines are not parallel,
`(d₁ * conj d₂).im ≠ 0`, and not perpendicular, `(d₁ * conj d₂).re ≠ 0`. Then no square with
`w ≠ 0` has its four vertices `z + w`, `z + i w`, `z - w` and `z - i w` in `L₁ ∪ L₂`. -/
theorem not_square_subset_two_lines {p d₁ d₂ z w : ℂ} (hw : w ≠ 0)
    (hpar : (d₁ * conj d₂).im ≠ 0) (hperp : (d₁ * conj d₂).re ≠ 0) :
    ¬ ({z + w, z + I * w, z - w, z - I * w} : Set ℂ) ⊆
      (range fun t : ℝ => p + t * d₁) ∪ range fun t : ℝ => p + t * d₂ := by
  intro h
  have key : ∀ q ∈ ({z + w, z + I * w, z - w, z - I * w} : Set ℂ),
      ((q - p) * conj d₁).im * ((q - p) * conj d₂).im = 0 := fun q hq => by
    rcases h hq with h' | h'
    · rw [im_eq_zero_of_mem_line h', zero_mul]
    · rw [im_eq_zero_of_mem_line h', mul_zero]
  have h0 := key (z + w) (by simp)
  have h1 := key (z + I * w) (by simp)
  have h2 := key (z - w) (by simp)
  have h3 := key (z - I * w) (by simp)
  have hw' : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    simpa [normSq_apply, sq] using (normSq_pos.2 hw).ne'
  simp only [mul_im, mul_re, add_re, add_im, sub_re, sub_im, conj_re, conj_im, I_re, I_im]
    at h0 h1 h2 h3 hpar hperp
  exact two_lines_aux (s := z.re - p.re) (t := z.im - p.im) (x := w.re) (y := w.im)
    (a := d₁.re) (b := d₁.im) (c := d₂.re) (e := d₂.im) hw'
    (fun h' => hpar (by linear_combination h')) (fun h' => hperp (by linear_combination h'))
    (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
    (by linear_combination h3)

end InscribedSquare
