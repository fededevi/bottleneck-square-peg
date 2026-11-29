import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Strict

/-!
# Two rhombi with parallel diagonals in a strictly convex set are equal

This file proves theorem V of Emch (1913). Let `K` be a closed and strictly convex set in the
plane. Two rhombi have their diagonals parallel to the same two perpendicular directions, and
the 8 vertices are on the frontier of `K`. Then the two rhombi are equal.

The proof uses real coordinates. In these coordinates the first rhombus has the vertices
`(±1, 0)` and `(0, ±1)`. The second rhombus has the center `(a, b)` and the half diagonals
`p` and `q`.

The main tool is a chord lemma. Two frontier points on a line are the ends of a chord. A segment
between two different points of `K` that crosses the line crosses it strictly inside the chord.
The 4 diagonals of the two rhombi give 4 chords.

The case analysis:

- If `a = 0` or `b = 0`, then the vertices on one line are the same, and the rhombi are equal.
- Else, two reflections give `0 < a` and `0 < b`. Two segments always cross a chord:
  this gives `a + p < b + 1` and `b + q < a + 1`.
- If `a < 1`, one more segment gives `b - q < a - 1`. If `b < 1`, it gives `a - p < b - 1`.
  Each case with `a < 1` or `b < 1` contradicts the inequalities above.
- If `1 ≤ a` and `1 ≤ b`, then `1 < a` and `q < b`, and two more segments give `p < q`. The
  exchange of the two coordinates gives `q < p`.
-/

open Complex

namespace InscribedSquare

/-- A convex set `S` in real coordinates, and a part `F` of `S`. No point of `F` is inside an
open segment between two different points of `S`. -/
private structure StrictPair (S F : ℝ → ℝ → Prop) : Prop where
  sub : ∀ {x y : ℝ}, F x y → S x y
  conv : ∀ {x₁ y₁ x₂ y₂ t : ℝ}, S x₁ y₁ → S x₂ y₂ → 0 ≤ t → t ≤ 1 →
    S ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂)
  strict : ∀ {x₁ y₁ x₂ y₂ t : ℝ}, S x₁ y₁ → S x₂ y₂ → (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → 0 < t → t < 1 →
    ¬ F ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂)

namespace StrictPair

variable {S F : ℝ → ℝ → Prop}

/-- The strict property, with the point of the open segment given by equations. -/
private lemma strict' (h : StrictPair S F) {x₁ y₁ x₂ y₂ t x y : ℝ} (h₁ : S x₁ y₁)
    (h₂ : S x₂ y₂) (hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hx : x = (1 - t) * x₁ + t * x₂) (hy : y = (1 - t) * y₁ + t * y₂) (hF : F x y) : False := by
  subst hx hy
  exact h.strict h₁ h₂ hne ht₀ ht₁ hF

/-- A scale of the two coordinates by numbers that are not zero keeps the property. -/
private lemma scale (h : StrictPair S F) {α δ : ℝ} (hα : α ≠ 0) (hδ : δ ≠ 0) :
    StrictPair (fun x y => S (α * x) (δ * y)) (fun x y => F (α * x) (δ * y)) where
  sub hF := h.sub hF
  conv h₁ h₂ ht₀ ht₁ := by convert h.conv h₁ h₂ ht₀ ht₁ using 2 <;> ring
  strict h₁ h₂ hne ht₀ ht₁ hF := by
    refine h.strict' h₁ h₂ ?_ ht₀ ht₁ (by ring) (by ring) hF
    rcases hne with hne | hne
    · exact Or.inl fun e => hne (mul_left_cancel₀ hα e)
    · exact Or.inr fun e => hne (mul_left_cancel₀ hδ e)

/-- An exchange of the two coordinates keeps the property. -/
private lemma swap (h : StrictPair S F) : StrictPair (fun x y => S y x) (fun x y => F y x) where
  sub hF := h.sub hF
  conv h₁ h₂ ht₀ ht₁ := h.conv h₁ h₂ ht₀ ht₁
  strict h₁ h₂ hne ht₀ ht₁ := h.strict h₁ h₂ hne.symm ht₀ ht₁

/-- No point of `F` on the line `y = c` is strictly between two points `a < b` of `S` on
the line. -/
private lemma not_between (h : StrictPair S F) {c a b x : ℝ} (ha : S a c) (hb : S b c)
    (hax : a < x) (hxb : x < b) : ¬ F x c := fun hF => by
  have hd : b - a ≠ 0 := by linarith
  exact h.strict' ha hb (Or.inl (by linarith)) (t := (x - a) / (b - a))
    (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
    (by field_simp; ring) (by ring) hF

/-- A point of `S` on the line `y = c` is in the closed chord between two points of `F`. -/
private lemma le_of_line (h : StrictPair S F) {c x₁ x₂ x : ℝ} (hlt : x₁ < x₂) (h₁ : F x₁ c)
    (h₂ : F x₂ c) (hx : S x c) : x₁ ≤ x ∧ x ≤ x₂ :=
  ⟨le_of_not_gt fun hc => h.not_between hx (h.sub h₂) hc hlt h₁,
    le_of_not_gt fun hc => h.not_between (h.sub h₁) hx hlt hc h₂⟩

/-- A point of `F` on the line `y = c` is one of the two ends of the chord. -/
private lemma eq_of_line (h : StrictPair S F) {c x₁ x₂ x : ℝ} (hlt : x₁ < x₂) (h₁ : F x₁ c)
    (h₂ : F x₂ c) (hx : F x c) : x = x₁ ∨ x = x₂ := by
  obtain ⟨hl, hr⟩ := h.le_of_line hlt h₁ h₂ (h.sub hx)
  rcases hl.eq_or_lt with e | hl
  · exact Or.inl e.symm
  rcases hr.eq_or_lt with e | hr
  · exact Or.inr e
  exact (h.not_between (h.sub h₁) (h.sub h₂) hl hr hx).elim

/-- The chord lemma. A segment between two points of `S` on the two sides of the line `y = c`
crosses the line strictly inside the chord. The inequalities have no division. -/
private lemma lt_of_cross (h : StrictPair S F) {c x₁ x₂ u₁ v₁ u₂ v₂ : ℝ} (hlt : x₁ < x₂)
    (h₁ : F x₁ c) (h₂ : F x₂ c) (hX : S u₁ v₁) (hV : S u₂ v₂) (hv₁ : v₁ < c) (hv₂ : c < v₂) :
    x₁ * (v₂ - v₁) < u₁ * (v₂ - c) + u₂ * (c - v₁) ∧
      u₁ * (v₂ - c) + u₂ * (c - v₁) < x₂ * (v₂ - v₁) := by
  have hd : 0 < v₂ - v₁ := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (c - v₁) / (v₂ - v₁) := ⟨_, rfl⟩
  have ht₀ : 0 < t := ht ▸ div_pos (by linarith) hd
  have ht₁ : t < 1 := ht ▸ (div_lt_one hd).2 (by linarith)
  have hy : c = (1 - t) * v₁ + t * v₂ := by rw [ht]; field_simp; ring
  have key : ((1 - t) * u₁ + t * u₂) * (v₂ - v₁) = u₁ * (v₂ - c) + u₂ * (c - v₁) := by
    rw [ht]; field_simp; ring
  have hW : S ((1 - t) * u₁ + t * u₂) c := hy ▸ h.conv hX hV ht₀.le ht₁.le
  obtain ⟨hl, hr⟩ := h.le_of_line hlt h₁ h₂ hW
  have hne : u₁ ≠ u₂ ∨ v₁ ≠ v₂ := Or.inr (ne_of_lt (by linarith))
  rcases hl.eq_or_lt with e | hl
  · exact (h.strict' hX hV hne ht₀ ht₁ e hy h₁).elim
  rcases hr.eq_or_lt with e | hr
  · exact (h.strict' hX hV hne ht₀ ht₁ e.symm hy h₂).elim
  rw [← key]
  exact ⟨mul_lt_mul_of_pos_right hl hd, mul_lt_mul_of_pos_right hr hd⟩

/-- Two points of `F` at `m - r` and `m + r` on the chord from `-1` to `1` are the two ends
of the chord. -/
private lemma center_eq (h : StrictPair S F) {c m r : ℝ} (hA₁ : F (-1) c) (hA₂ : F 1 c)
    (hr : 0 < r) (h₁ : F (m - r) c) (h₂ : F (m + r) c) : m = 0 ∧ r = 1 := by
  rcases h.eq_of_line (by norm_num) hA₁ hA₂ h₁ with e₁ | e₁ <;>
    rcases h.eq_of_line (by norm_num) hA₁ hA₂ h₂ with e₂ | e₂ <;>
    constructor <;> linarith

/-- Half of the main case. The first rhombus has the vertices `(±1, 0)` and `(0, ±1)`. The
second rhombus has the center `(a, b)` with `0 < a` and `0 < b`. An exchange of the two coordinates
gives the other half. -/
private lemma half (h : StrictPair S F) {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hA₁ : F (-1) 0) (hA₂ : F 1 0) (hB₁ : F 0 (-1)) (hB₂ : F 0 1)
    (hC₁ : F (a - p) b) (hC₂ : F (a + p) b) (hD₁ : F a (b - q)) (hD₂ : F a (b + q)) :
    a + p < b + 1 ∧ (a < 1 → b - q < a - 1) ∧ (1 ≤ a → 1 ≤ b → p < q) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hqq : b - q < b + q := by linarith
  -- The segment from `(-1, 0)` to `(a, b + q)` crosses the chord on `x = 0`.
  have e₄ : b + q < a + 1 := by
    have := (h.swap.lt_of_cross h11 hB₁ hB₂ (h.sub hA₁) (h.sub hD₂) (by norm_num) ha).2
    linarith
  -- The segment from `(0, -1)` to `(a + p, b)` crosses the chord on `y = 0`, and the segment
  -- from `(0, -1)` to `(1, 0)` crosses the chord on `x = a`.
  refine ⟨by linarith [(h.lt_of_cross h11 hA₁ hA₂ (h.sub hB₁) (h.sub hC₂) (by norm_num) hb).2],
    fun ha1 => by linarith [(h.swap.lt_of_cross hqq hD₁ hD₂ (h.sub hB₁) (h.sub hA₂) ha ha1).1],
    fun ha1 hb1 => ?_⟩
  have ha1' : 1 < a := ha1.lt_of_ne fun e => by
    subst e
    rcases h.swap.eq_of_line hqq hD₁ hD₂ hA₂ with e' | e' <;> linarith
  have hbq : q < b := by
    rcases lt_trichotomy b q with e | e | e
    · have := (h.lt_of_cross h11 hA₁ hA₂ (h.sub hD₁) (h.sub hD₂) (by linarith) (by linarith)).2
      nlinarith
    · subst e
      rw [sub_self] at hD₁
      rcases h.eq_of_line h11 hA₁ hA₂ hD₁ with e' | e' <;> linarith
    · exact e
  -- The segments from `(0, -1)` to `(a, b - q)` and from `(1, 0)` to `(a + p, b)`.
  have e₁ := (h.lt_of_cross h11 hA₁ hA₂ (h.sub hB₁) (h.sub hD₁) (by norm_num) (by linarith)).2
  have e₇ := (h.swap.lt_of_cross hqq hD₁ hD₂ (h.sub hA₂) (h.sub hC₂) ha1' (by linarith)).1
  exact lt_of_mul_lt_mul_right (by nlinarith : p * (a - 1) < q * (a - 1)) (by linarith)

/-- The main case. The first rhombus has the vertices `(±1, 0)` and `(0, ±1)`. The second
rhombus has the center `(a, b)` with `0 < a` and `0 < b`. Then the 8 vertices are not all
in `F`. -/
private lemma false_of_pos (h : StrictPair S F) {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hA₁ : F (-1) 0) (hA₂ : F 1 0) (hB₁ : F 0 (-1)) (hB₂ : F 0 1)
    (hC₁ : F (a - p) b) (hC₂ : F (a + p) b) (hD₁ : F a (b - q)) (hD₂ : F a (b + q)) :
    False := by
  obtain ⟨e₁, e₂, e₃⟩ := h.half ha hb hp hq hA₁ hA₂ hB₁ hB₂ hC₁ hC₂ hD₁ hD₂
  obtain ⟨f₁, f₂, f₃⟩ := h.swap.half hb ha hq hp hB₁ hB₂ hA₁ hA₂ hD₁ hD₂ hC₁ hC₂
  rcases lt_or_ge a 1 with ha1 | ha1 <;> rcases lt_or_ge b 1 with hb1 | hb1
  · linarith [e₂ ha1, f₂ hb1]
  · linarith [e₂ ha1]
  · linarith [f₂ hb1]
  · linarith [e₃ ha1 hb1, f₃ hb1 ha1]

/-- The uniqueness in normal coordinates. The first rhombus has the vertices `(±1, 0)` and
`(0, ±1)`. -/
private lemma eq_of_unit (h : StrictPair S F) {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hA₁ : F (-1) 0) (hA₂ : F 1 0) (hB₁ : F 0 (-1)) (hB₂ : F 0 1)
    (hC₁ : F (a - p) b) (hC₂ : F (a + p) b) (hD₁ : F a (b - q)) (hD₂ : F a (b + q)) :
    a = 0 ∧ b = 0 ∧ p = 1 ∧ q = 1 := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨rfl, hq1⟩ := h.swap.center_eq (c := 0) hB₁ hB₂ hq hD₁ hD₂
    obtain ⟨-, hp1⟩ := h.center_eq hA₁ hA₂ hp hC₁ hC₂
    exact ⟨rfl, rfl, hp1, hq1⟩
  by_cases hb : b = 0
  · subst hb
    obtain ⟨rfl, hp1⟩ := h.center_eq hA₁ hA₂ hp hC₁ hC₂
    exact absurd rfl ha
  -- Two reflections give `0 < a` and `0 < b`.
  exfalso
  obtain ⟨α, hα, ha'⟩ : ∃ α : ℝ, (α = 1 ∨ α = -1) ∧ 0 < α * a := by
    rcases Ne.lt_or_gt ha with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  obtain ⟨δ, hδ, hb'⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ 0 < δ * b := by
    rcases Ne.lt_or_gt hb with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  have hα0 : α ≠ 0 := by rcases hα with rfl | rfl <;> norm_num
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  rcases hα with rfl | rfl <;> rcases hδ with rfl | rfl <;>
  · refine false_of_pos (h.scale hα0 hδ0) ha' hb' hp hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      ring_nf at * <;> assumption

end StrictPair

/-- The real coordinates `(x, y)` of the point `m + (x + y i) u` give a `StrictPair` for a
closed and strictly convex set and its frontier. -/
private lemma strictPair_of_strictConvex {K : Set ℂ} (hK : StrictConvex ℝ K) (hKc : IsClosed K)
    (m u : ℂ) (hu : u ≠ 0) :
    StrictPair (fun x y => m + ((x : ℂ) + (y : ℂ) * I) * u ∈ K)
      (fun x y => m + ((x : ℂ) + (y : ℂ) * I) * u ∈ frontier K) where
  sub hF := hKc.frontier_subset hF
  conv {x₁ y₁ x₂ y₂ t} h₁ h₂ ht₀ ht₁ := by
    convert hK.convex h₁ h₂ (sub_nonneg.2 ht₁) ht₀ (by ring) using 1
    simp only [Complex.real_smul]; push_cast; ring
  strict {x₁ y₁ x₂ y₂ t} h₁ h₂ hne ht₀ ht₁ hF := by
    have hne' : m + ((x₁ : ℂ) + (y₁ : ℂ) * I) * u ≠ m + ((x₂ : ℂ) + (y₂ : ℂ) * I) * u := by
      intro e
      have e' := mul_right_cancel₀ hu (add_left_cancel e)
      rcases hne with hne | hne
      exacts [hne (by simpa using congrArg re e'), hne (by simpa using congrArg im e')]
    refine disjoint_interior_frontier.le_bot ⟨hK h₁ h₂ hne' (sub_pos.2 ht₁) ht₀ (by ring), ?_⟩
    convert hF using 1
    simp only [Complex.real_smul]; push_cast; ring

/-- Theorem V of Emch (1913). Let `K` be a closed and strictly convex set in the plane, and let
`u ≠ 0` be a direction. Two rhombi have their diagonals parallel to `u` and to `I u`, and their
8 vertices are on the frontier of `K`. Then the two rhombi have the same center and the same
diagonals. -/
theorem rhombus_eq_of_strictConvex {K : Set ℂ} (hK : StrictConvex ℝ K) (hKc : IsClosed K)
    (u : ℂ) (hu : u ≠ 0) {m₁ m₂ : ℂ} {s₁ t₁ s₂ t₂ : ℝ}
    (hs₁ : 0 < s₁) (ht₁ : 0 < t₁) (hs₂ : 0 < s₂) (ht₂ : 0 < t₂)
    (h₁ : m₁ + s₁ * u ∈ frontier K) (h₂ : m₁ - s₁ * u ∈ frontier K)
    (h₃ : m₁ + t₁ * (I * u) ∈ frontier K) (h₄ : m₁ - t₁ * (I * u) ∈ frontier K)
    (h₅ : m₂ + s₂ * u ∈ frontier K) (h₆ : m₂ - s₂ * u ∈ frontier K)
    (h₇ : m₂ + t₂ * (I * u) ∈ frontier K) (h₈ : m₂ - t₂ * (I * u) ∈ frontier K) :
    m₁ = m₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h := (strictPair_of_strictConvex hK hKc m₁ u hu).scale hs₁.ne' ht₁.ne'
  set w := (m₂ - m₁) / u
  have hm : m₂ = m₁ + ((w.re : ℂ) + (w.im : ℂ) * I) * u := by
    rw [Complex.re_add_im, div_mul_cancel₀ _ hu]
    ring
  have hs₀ : (s₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs₁.ne'
  have ht₀ : (t₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 ht₁.ne'
  obtain ⟨ha, hb, hs, ht⟩ := h.eq_of_unit (a := w.re / s₁) (b := w.im / t₁) (p := s₂ / s₁)
    (q := t₂ / t₁) (div_pos hs₂ hs₁) (div_pos ht₂ ht₁)
    (by convert h₂ using 2; push_cast; ring) (by convert h₁ using 2; push_cast; ring)
    (by convert h₄ using 2; push_cast; ring) (by convert h₃ using 2; push_cast; ring)
    (by convert h₆ using 1; rw [hm]; push_cast; field_simp; ring)
    (by convert h₅ using 1; rw [hm]; push_cast; field_simp; ring)
    (by convert h₈ using 1; rw [hm]; push_cast; field_simp; ring)
    (by convert h₇ using 1; rw [hm]; push_cast; field_simp; ring)
  rw [div_eq_zero_iff, or_iff_left hs₁.ne'] at ha
  rw [div_eq_zero_iff, or_iff_left ht₁.ne'] at hb
  rw [div_eq_one_iff_eq hs₁.ne'] at hs
  rw [div_eq_one_iff_eq ht₁.ne'] at ht
  exact ⟨by rw [hm, ha, hb]; simp, hs.symm, ht.symm⟩

end InscribedSquare
