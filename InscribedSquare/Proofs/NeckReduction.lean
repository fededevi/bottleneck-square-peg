import InscribedSquare.Definitions.NeckWidth
import InscribedSquare.Proofs.ToeplitzReduction

/-!
# The neck bound implies the square peg conjecture

The neck width of a Jordan curve does not collapse under small changes of the parametrization:

- `neckPair_norm_lower_bound`: for a Jordan curve `φ` and `α > 0` there are `η > 0` and `d > 0`
  such that each map `γ` with period 1 and `‖γ t - φ t‖ ≤ η` for each `t` has only neck pairs at
  a distance at least `d`. The map `γ` need not be continuous.
- `neckWidth_pos`: the neck width of a Jordan curve is positive for `0 < α ≤ 1`.
- `toeplitz_of_neck_bound`: if each smooth Jordan curve has an inscribed square with
  `‖w‖ ≥ c * neckWidth (1/4) γ`, then each Jordan curve has an inscribed square.

This is proved by hand in `NOTE.md`.
-/

open Complex Metric Set

namespace InscribedSquare

/-- A continuous map with period 1 has a compact image. -/
private lemma isCompact_range_of_periodic {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) : IsCompact (range φ) := by
  rw [← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image hc

/-- A map with period 1 has the same value at `x` and at `x - k` for an integer `k`. -/
private lemma periodic_sub_int {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) (x : ℝ) (k : ℤ) :
    φ (x - k) = φ x := by
  simpa using hp.sub_int_mul_eq (x := x) k

/-- A continuous map with period 1 has a neck pair for `α ≤ 1`: the pair of a diameter. -/
lemma exists_isNeckPair {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {α : ℝ}
    (h1 : α ≤ 1) : ∃ s t, IsNeckPair α φ s t := by
  obtain ⟨⟨a, b⟩, -, hmax⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_isMaxOn ⟨(0, 0), by simp⟩
    (f := fun p : ℝ × ℝ => dist (φ p.2) (φ p.1)) (by fun_prop)
  have hD : diam (range φ) ≤ ‖φ b - φ a‖ := by
    rw [← hp.image_Icc one_pos 0, zero_add]
    refine diam_le_of_forall_dist_le (norm_nonneg _) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← dist_eq_norm]
    exact hmax (mk_mem_prod hy hx)
  have hαD : α * diam (range φ) ≤ ‖φ b - φ a‖ := by
    nlinarith [diam_nonneg (s := range φ)]
  have hb : φ (a + Int.fract (b - a)) = φ b := by
    rw [← Int.self_sub_floor, show a + (b - a - ⌊b - a⌋) = b - ⌊b - a⌋ by ring,
      periodic_sub_int hp]
  have hf := Int.fract_lt_one (b - a)
  rcases (Int.fract_nonneg (b - a)).eq_or_lt with h | h
  · have hz : α * diam (range φ) ≤ 0 := by
      rw [← h, add_zero] at hb
      simpa [hb] using hαD
    exact ⟨0, 1 / 2, by norm_num, by norm_num, ⟨0, by norm_num, hz.trans (norm_nonneg _)⟩,
      ⟨1 / 2, by norm_num, hz.trans (norm_nonneg _)⟩⟩
  · refine ⟨a, a + Int.fract (b - a), by linarith, by linarith,
      ⟨_, right_mem_Icc.2 (by linarith), ?_⟩, ⟨_, left_mem_Icc.2 (by linarith), ?_⟩⟩ <;>
    rwa [hb]

/-- A lower bound for each neck pair of a continuous map with period 1 is a lower bound for its
neck width. -/
lemma le_neckWidth {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {α d : ℝ}
    (h1 : α ≤ 1) (hd : ∀ s t, IsNeckPair α φ s t → d ≤ ‖φ s - φ t‖) : d ≤ neckWidth α φ := by
  obtain ⟨s, t, h⟩ := exists_isNeckPair hc hp h1
  exact le_csInf ⟨_, s, t, h, rfl⟩ (by rintro _ ⟨s, t, h, rfl⟩; exact hd s t h)

/-- **Neck pairs do not collapse near a Jordan curve.** Let `φ` parametrize a Jordan curve and let
`α > 0`. There are `η > 0` and `d > 0` with this property: if `γ` has period 1 and
`‖γ t - φ t‖ ≤ η` for each `t`, then each neck pair `(s, t)` of `γ` has `‖γ s - γ t‖ ≥ d`.

The proof has three cases. If `t - s` is small, the arc `[s, t]` is short, so its image stays
near `γ s` and cannot reach the distance `α * diam`. If `s + 1 - t` is small, the same is true for
the arc `[t, s + 1]`. In the other case, `φ s` and `φ t` are far apart because `φ` is injective,
and a compactness argument gives a uniform bound. -/
theorem neckPair_norm_lower_bound {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {α : ℝ} (hα : 0 < α) :
    ∃ η > 0, ∃ d > 0, ∀ γ : ℝ → ℂ, Function.Periodic γ 1 → (∀ t, ‖γ t - φ t‖ ≤ η) →
      ∀ s t, IsNeckPair α γ s t → d ≤ ‖γ s - γ t‖ := by
  obtain ⟨hc, hp, hinj⟩ := hφ
  have hK := isCompact_range_of_periodic hc hp
  have hfr : ∀ x, φ (Int.fract x) = φ x := fun x => by
    rw [← Int.self_sub_floor, periodic_sub_int hp]
  -- The diameter `D` of the curve is positive.
  set D := diam (range φ)
  have hD : 0 < D := by
    have hne : φ 0 ≠ φ (1 / 2) := fun h => by
      have := hinj (by norm_num : (0 : ℝ) ∈ Ico 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1) h
      norm_num at this
    exact (dist_pos.2 hne).trans_le
      (dist_le_diam_of_mem hK.isBounded (mem_range_self _) (mem_range_self _))
  -- Uniform continuity on `[0, 2]`.
  obtain ⟨ε₀, hε₀, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hc.continuousOn)
    (α * D / 2) (by positivity)
  set ε := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hεε : ε ≤ ε₀ := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  -- A positive lower bound `ρ` for `‖φ a - φ b‖` when `b - a` is far from the integers.
  set K := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) ∩ {p : ℝ × ℝ | p.1 + ε ≤ p.2 ∧ p.2 ≤ p.1 + 1 - ε}
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le (continuous_fst.add continuous_const) continuous_snd).inter
      (isClosed_le continuous_snd ((continuous_fst.add continuous_const).sub continuous_const)))
  obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn ⟨(0, 1 / 2), by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp <;> linarith⟩
    (f := fun p : ℝ × ℝ => ‖φ p.1 - φ p.2‖) (by fun_prop)
  set ρ := ‖φ p₀.1 - φ p₀.2‖
  have hρ : 0 < ρ := by
    obtain ⟨-, h1, h2⟩ := hp₀
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    rw [← hfr, ← hfr p₀.2] at h
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h)
    have h3 : (z : ℝ) < 0 := by linarith
    have h4 : (-1 : ℝ) < z := by linarith
    have h5 : z < 0 := by exact_mod_cast h3
    have h6 : -1 < z := by exact_mod_cast h4
    omega
  refine ⟨min (ρ / 4) (α * D / (8 * (1 + α))), by positivity, ρ / 2, by positivity, ?_⟩
  intro γ hγp hγ s t ⟨hst1, hst2, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
  set η := min (ρ / 4) (α * D / (8 * (1 + α)))
  have hη1 : η ≤ ρ / 4 := min_le_left _ _
  have hη2 : η * (8 * (1 + α)) ≤ α * D := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hη0 : 0 ≤ η := by positivity
  have tri : ∀ x y, ‖φ x - φ y‖ ≤ ‖γ x - γ y‖ + 2 * η := fun x y => by
    calc ‖φ x - φ y‖ = ‖(γ x - γ y) - (γ x - φ x) + (γ y - φ y)‖ := by congr 1; ring
      _ ≤ _ := by
        linarith [hγ x, hγ y, norm_add_le (γ x - γ y - (γ x - φ x)) (γ y - φ y),
          norm_sub_le (γ x - γ y) (γ x - φ x)]
  have tri' : ∀ x y, ‖γ x - γ y‖ ≤ ‖φ x - φ y‖ + 2 * η := fun x y => by
    calc ‖γ x - γ y‖ = ‖(φ x - φ y) + (γ x - φ x) - (γ y - φ y)‖ := by congr 1; ring
      _ ≤ _ := by
        linarith [hγ x, hγ y, norm_sub_le (φ x - φ y + (γ x - φ x)) (γ y - φ y),
          norm_add_le (φ x - φ y) (γ x - φ x)]
  -- The diameter of `γ` is near `D`.
  have hDγ : D ≤ diam (range γ) + 2 * η := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
    have hB : Bornology.IsBounded (range γ) := isBounded_iff_forall_norm_le.2 ⟨C + η, by
      rintro _ ⟨x, rfl⟩
      linarith [norm_le_insert' (γ x) (φ x), hγ x, hC _ (mem_range_self x)]⟩
    refine diam_le_of_forall_dist_le (by linarith [diam_nonneg (s := range γ)]) ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [dist_eq_norm]
    linarith [tri x y, dist_le_diam_of_mem hB (mem_range_self x) (mem_range_self y),
      dist_eq_norm (γ x) (γ y)]
  -- A short arc stays near its first point, so it cannot carry a far point.
  have short : ∀ a b, a ∈ Icc s (s + 1) → b ∈ Icc s (s + 1) → |a - b| < ε →
      ¬ α * diam (range γ) ≤ ‖γ a - γ b‖ := by
    intro a b ha hb hab hfar
    have hs0 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
    have hs1 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
    have h1 : ‖φ (a - ⌊s⌋) - φ (b - ⌊s⌋)‖ < α * D / 2 := by
      rw [← dist_eq_norm]
      refine huc _ ⟨by linarith [ha.1], by linarith [ha.2]⟩ _
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ ?_
      rw [Real.dist_eq, show a - ⌊s⌋ - (b - ⌊s⌋) = a - b by ring]
      linarith
    rw [periodic_sub_int hp, periodic_sub_int hp] at h1
    have h2 : α * D ≤ α * diam (range γ) + 2 * α * η := by nlinarith
    linarith [tri' a b, mul_pos hα hD]
  by_contra hlt
  push Not at hlt
  rcases lt_or_ge (t - s) ε with h1 | h1
  · refine short u s ⟨hu.1, by linarith [hu.2]⟩ ⟨le_rfl, by linarith⟩ ?_ hu'
    rw [abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2]
  rcases lt_or_ge (1 - ε) (t - s) with h2 | h2
  · refine short v (s + 1) ⟨by linarith [hv.1], hv.2⟩ ⟨by linarith, le_rfl⟩ ?_ ?_
    · rw [abs_of_nonpos (by linarith [hv.2])]
      linarith [hv.1]
    · rwa [hγp s]
  -- Far parameters: `(s - ⌊s⌋, t - ⌊s⌋)` is in `K`.
  have hs0 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hs1 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have hmem : (s - ⌊s⌋, t - ⌊s⌋) ∈ K :=
    ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      show s - ⌊s⌋ + ε ≤ t - ⌊s⌋ by linarith, show t - ⌊s⌋ ≤ s - ⌊s⌋ + 1 - ε by linarith⟩
  have h3 := hmin hmem
  simp only [mem_ofPred_eq, periodic_sub_int hp] at h3
  linarith [tri s t]

/-- **The neck width of a Jordan curve is positive** for `0 < α ≤ 1`. So the bound of the
conjecture `neck_bound` is not trivial: it asks for a square with `w ≠ 0`. -/
theorem neckWidth_pos {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    0 < neckWidth α φ := by
  obtain ⟨η, hη, d, hd, h⟩ := neckPair_norm_lower_bound hφ hα
  exact hd.trans_le (le_neckWidth hφ.1 hφ.2.1 h1
    (h φ hφ.2.1 (fun t => by simpa using hη.le)))

/-- **The neck bound implies the square peg conjecture.** Assume two things.

- Each Jordan curve `S` has a parametrization `φ` with smooth Jordan curves as close as needed as
  parametrized curves. This is a classical fact (conformal maps and the theorem of
  Carathéodory, see the paper). Mathlib does not have it, so it is a hypothesis.
- There is `c > 0` such that each smooth Jordan curve `γ` has an inscribed square with
  `‖w‖ ≥ c * neckWidth (1/4) γ` (the conjecture `neck_bound`).

Then each Jordan curve has an inscribed square. The proof uses `neckPair_norm_lower_bound`: the
neck width of the smooth curves near `φ` has a positive lower bound. -/
theorem toeplitz_of_neck_bound
    (happrox : ∀ S : Set ℂ, IsJordanCurve S → ∃ φ : ℝ → ℂ, IsJordanParam φ ∧
      Set.range φ = S ∧ ∀ η > 0, ∃ γ : ℝ → ℂ, IsSmoothJordanParam γ ∧ ∀ t, ‖γ t - φ t‖ ≤ η)
    (hneck : ∃ c > 0, ∀ γ : ℝ → ℂ, IsSmoothJordanParam γ →
      ∃ z w : ℂ, c * neckWidth (1 / 4) γ ≤ ‖w‖ ∧ z + w ∈ Set.range γ ∧
        z + I * w ∈ Set.range γ ∧ z - w ∈ Set.range γ ∧ z - I * w ∈ Set.range γ)
    {S : Set ℂ} (hS : IsJordanCurve S) : HasInscribedSquare S := by
  obtain ⟨c, hc, hsq⟩ := hneck
  refine toeplitz_of_stable_squares happrox (fun φ hφ => ?_) hS
  obtain ⟨η, hη, d, hd, h⟩ := neckPair_norm_lower_bound hφ (α := 1 / 4) (by norm_num)
  refine ⟨c * d, by positivity, η, hη, fun γ hγ hclose => ?_⟩
  obtain ⟨z, w, hw, hv⟩ := hsq γ hγ
  have hν := le_neckWidth hγ.1.continuous hγ.2.1 (by norm_num) (h γ hγ.2.1 hclose)
  exact ⟨z, w, (mul_le_mul_of_nonneg_left hν hc.le).trans hw, hv⟩

end InscribedSquare
