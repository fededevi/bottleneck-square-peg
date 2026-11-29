import InscribedSquare.Definitions.JordanCurve
import InscribedSquare.Definitions.Polygons
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The square peg problem is a problem about shrinking squares

The known proofs of special cases find squares on nice curves near the given curve, and then take
a limit. The limit of squares is a square of the given curve, unless the squares shrink to a
point. This file proves that this is the only difficulty:

- `hasInscribedSquare_of_tendsto`: if sets `T n` come close to a compact set `S`, and each `T n` has
  an inscribed square with `‖w‖ ≥ δ` for one fixed `δ > 0`, then `S` has an inscribed square.
- `toeplitz_of_no_shrinking`: if each Jordan curve has smooth Jordan curves as near as necessary,
  with inscribed squares of a size that does not go to zero, then each Jordan curve has an
  inscribed square.

The theorem of Schnirelmann gives a square on each smooth Jordan curve, and each Jordan curve is a
limit of smooth Jordan curves. What is missing is only the lower bound `δ` on the size.
-/

open Complex Filter Metric Topology

namespace InscribedSquare

/-- Two points `z + w` and `z - w` near a set in the ball of radius `R` give bounds for `z` and
`w`. -/
private lemma norm_le_of_near {S : Set ℂ} {R e : ℝ} (hR : S ⊆ closedBall 0 R) (hne : S.Nonempty)
    {z w : ℂ} (h₁ : infDist (z + w) S ≤ e) (h₂ : infDist (z - w) S ≤ e) :
    ‖z‖ ≤ R + e + 1 ∧ ‖w‖ ≤ R + e + 1 := by
  obtain ⟨y₁, hy₁, d₁⟩ := (infDist_lt_iff hne).1 (show infDist (z + w) S < e + 1 by linarith)
  obtain ⟨y₂, hy₂, d₂⟩ := (infDist_lt_iff hne).1 (show infDist (z - w) S < e + 1 by linarith)
  have n₁ : ‖y₁‖ ≤ R := by simpa using hR hy₁
  have n₂ : ‖y₂‖ ≤ R := by simpa using hR hy₂
  rw [dist_eq_norm] at d₁ d₂
  have a₁ : ‖z + w‖ ≤ R + e + 1 := by
    have := norm_le_insert' (z + w) y₁; linarith [norm_sub_rev (z + w) y₁]
  have a₂ : ‖z - w‖ ≤ R + e + 1 := by
    have := norm_le_insert' (z - w) y₂; linarith [norm_sub_rev (z - w) y₂]
  constructor
  · have h : (2 : ℝ) * ‖z‖ ≤ ‖z + w‖ + ‖z - w‖ := by
      have := norm_add_le (z + w) (z - w)
      rw [show z + w + (z - w) = 2 * z by ring, norm_mul] at this
      simpa using this
    linarith
  · have h : (2 : ℝ) * ‖w‖ ≤ ‖z + w‖ + ‖z - w‖ := by
      have := norm_sub_le (z + w) (z - w)
      rw [show z + w - (z - w) = 2 * w by ring, norm_mul] at this
      simpa using this
    linarith

/-- **Squares that do not shrink give a square in the limit.** Let `S` be compact and not empty,
and let each point of `T n` have a distance at most `η n` to `S`, with `η n → 0`. If each `T n`
has an inscribed square with `‖w‖ ≥ δ`, for one fixed `δ > 0`, then `S` has an inscribed
square. -/
theorem hasInscribedSquare_of_tendsto {S : Set ℂ} (hS : IsCompact S) (hne : S.Nonempty)
    {T : ℕ → Set ℂ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hT : ∀ n, ∀ x ∈ T n, infDist x S ≤ η n) {δ : ℝ} (hδ : 0 < δ)
    (hsq : ∀ n, ∃ z w : ℂ, δ ≤ ‖w‖ ∧ z + w ∈ T n ∧ z + I * w ∈ T n ∧ z - w ∈ T n ∧
      z - I * w ∈ T n) :
    HasInscribedSquare S := by
  choose z w hw hv using hsq
  obtain ⟨E, hE⟩ : ∃ E, ∀ n, η n ≤ E := by
    obtain ⟨E, hE⟩ := hη.bddAbove_range
    exact ⟨E, fun n => hE ⟨n, rfl⟩⟩
  obtain ⟨R, hR⟩ : ∃ R, S ⊆ closedBall 0 R := hS.isBounded.subset_closedBall 0
  have hb : ∀ n, (z n, w n) ∈ closedBall (0 : ℂ × ℂ) (R + E + 1) := by
    intro n
    obtain ⟨a, -, c, -⟩ := hv n
    have := norm_le_of_near hR hne ((hT n _ a).trans (hE n)) ((hT n _ c).trans (hE n))
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le this.1 this.2
  obtain ⟨⟨z₀, w₀⟩, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ × ℂ) (R + E + 1)).tendsto_subseq hb
  have hz : Tendsto (fun n => z (φ n)) atTop (𝓝 z₀) := (continuous_fst.tendsto _).comp hlim
  have hw' : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) := (continuous_snd.tendsto _).comp hlim
  have hηφ : Tendsto (fun n => η (φ n)) atTop (𝓝 0) := hη.comp hφ.tendsto_atTop
  -- A limit of points of `T (φ n)` is a point of `S`.
  have mem : ∀ (f : ℂ → ℂ → ℂ), Continuous (fun p : ℂ × ℂ => f p.1 p.2) →
      (∀ n, f (z n) (w n) ∈ T n) → f z₀ w₀ ∈ S := by
    intro f hf hfT
    have h1 : Tendsto (fun n => infDist (f (z (φ n)) (w (φ n))) S) atTop
        (𝓝 (infDist (f z₀ w₀) S)) :=
      ((continuous_infDist_pt S).tendsto _).comp ((hf.tendsto _).comp hlim)
    have h0 : infDist (f z₀ w₀) S ≤ 0 :=
      le_of_tendsto_of_tendsto' h1 hηφ (fun n => hT _ _ (hfT (φ n)))
    have : infDist (f z₀ w₀) S = 0 := le_antisymm h0 infDist_nonneg
    rw [← hS.isClosed.closure_eq]
    exact (mem_closure_iff_infDist_zero hne).2 this
  have hw₀ : δ ≤ ‖w₀‖ :=
    ge_of_tendsto ((continuous_norm.tendsto _).comp hw') (Eventually.of_forall fun n => hw _)
  refine ⟨z₀ + w₀, z₀ + I * w₀, z₀ - w₀, z₀ - I * w₀,
    ⟨z₀, w₀, fun h => by simp [h] at hw₀; linarith, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact mem (fun a b => a + b) (by fun_prop) (fun n => (hv n).1)
  · exact mem (fun a b => a + I * b) (by fun_prop) (fun n => (hv n).2.1)
  · exact mem (fun a b => a - b) (by fun_prop) (fun n => (hv n).2.2.1)
  · exact mem (fun a b => a - I * b) (by fun_prop) (fun n => (hv n).2.2.2)

/-- A Jordan curve is compact and not empty. -/
private lemma IsJordanCurve.isCompact_nonempty {S : Set ℂ} (hS : IsJordanCurve S) :
    IsCompact S ∧ S.Nonempty := by
  obtain ⟨e⟩ := hS
  have : CompactSpace S := e.symm.compactSpace
  exact ⟨isCompact_iff_compactSpace.2 this, ⟨_, (e.symm 1).2⟩⟩

/-- A smooth Jordan curve is compact and not empty. -/
private lemma IsSmoothJordanCurve.isCompact_nonempty {T : Set ℂ} (hT : IsSmoothJordanCurve T) :
    IsCompact T ∧ T.Nonempty := by
  obtain ⟨γ, hγ, hp, -, -, rfl⟩ := hT
  refine ⟨?_, Set.range_nonempty γ⟩
  rw [← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image hγ.continuous

/-- **The square peg conjecture follows from a bound on the size of squares.** Assume that for
each Jordan curve `S` there is `δ > 0` such that, for each `η > 0`, some smooth Jordan curve at
Hausdorff distance at most `η` from `S` has an inscribed square with `‖w‖ ≥ δ`. Then each Jordan
curve has an inscribed square.

The theorem of Schnirelmann gives an inscribed square on each smooth Jordan curve. The open part
is the lower bound `δ`, which does not depend on the distance. -/
theorem toeplitz_of_no_shrinking
    (h : ∀ S : Set ℂ, IsJordanCurve S → ∃ δ > 0, ∀ η > 0, ∃ T : Set ℂ,
      IsSmoothJordanCurve T ∧ hausdorffDist T S ≤ η ∧
      ∃ z w : ℂ, δ ≤ ‖w‖ ∧ z + w ∈ T ∧ z + I * w ∈ T ∧ z - w ∈ T ∧ z - I * w ∈ T)
    {S : Set ℂ} (hS : IsJordanCurve S) : HasInscribedSquare S := by
  obtain ⟨hSc, hSne⟩ := hS.isCompact_nonempty
  obtain ⟨δ, hδ, hT⟩ := h S hS
  choose T hsm hd hsq using fun n : ℕ => hT (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine hasInscribedSquare_of_tendsto hSc hSne tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n x hx => ?_) hδ hsq
  obtain ⟨hTc, hTne⟩ := (hsm n).isCompact_nonempty
  exact (infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded hTne
    hSne hTc.isBounded hSc.isBounded)).trans (hd n)

/-- **The square peg conjecture follows from stable squares.** Assume two things.

- Each Jordan curve `S` has a parametrization `φ` with smooth Jordan curves as close as needed
  as parametrized curves: `‖γ t - φ t‖ ≤ η` for each `t`. This is a classical fact (conformal
  maps and the theorem of Carathéodory, see the paper). Mathlib does not have it.
- For each parametrization `φ` of a Jordan curve there are `δ > 0` and `η > 0` such that each
  smooth Jordan curve with `‖γ t - φ t‖ ≤ η` for each `t` has an inscribed square with
  `‖w‖ ≥ δ`. In this repository, `toeplitz_of_neck_bound` gets this from the conjecture
  `neck_bound`.

Then each Jordan curve has an inscribed square. The closeness of parametrized curves is
necessary: curves that are only close in the Hausdorff distance can go around `S` zero times
(the boundary of a thin spiral band near a circle), and then they can have only small squares. -/
theorem toeplitz_of_stable_squares
    (happrox : ∀ S : Set ℂ, IsJordanCurve S → ∃ φ : ℝ → ℂ, IsJordanParam φ ∧
      Set.range φ = S ∧ ∀ η > 0, ∃ γ : ℝ → ℂ, IsSmoothJordanParam γ ∧ ∀ t, ‖γ t - φ t‖ ≤ η)
    (hstable : ∀ φ : ℝ → ℂ, IsJordanParam φ → ∃ δ > 0, ∃ η > 0, ∀ γ : ℝ → ℂ,
      IsSmoothJordanParam γ → (∀ t, ‖γ t - φ t‖ ≤ η) →
      ∃ z w : ℂ, δ ≤ ‖w‖ ∧ z + w ∈ Set.range γ ∧ z + I * w ∈ Set.range γ ∧
        z - w ∈ Set.range γ ∧ z - I * w ∈ Set.range γ)
    {S : Set ℂ} (hS : IsJordanCurve S) : HasInscribedSquare S := by
  obtain ⟨hSc, hSne⟩ := hS.isCompact_nonempty
  obtain ⟨φ, hφ, hrange, happ⟩ := happrox S hS
  obtain ⟨δ, hδ, η₀, hη₀, h⟩ := hstable φ hφ
  have hpos : ∀ n : ℕ, 0 < min (1 / ((n : ℝ) + 1)) η₀ := fun n =>
    lt_min Nat.one_div_pos_of_nat hη₀
  choose γ hγ hclose using fun n : ℕ => happ _ (hpos n)
  refine hasInscribedSquare_of_tendsto hSc hSne (T := fun n => Set.range (γ n))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n x hx => ?_) hδ
    (fun n => h (γ n) (hγ n) (fun t => (hclose n t).trans (min_le_right _ _)))
  obtain ⟨t, rfl⟩ := hx
  have hmem : φ t ∈ S := hrange ▸ Set.mem_range_self t
  calc infDist (γ n t) S ≤ dist (γ n t) (φ t) := infDist_le_dist_of_mem hmem
    _ = ‖γ n t - φ t‖ := dist_eq_norm _ _
    _ ≤ min (1 / ((n : ℝ) + 1)) η₀ := hclose n t
    _ ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _

end InscribedSquare
