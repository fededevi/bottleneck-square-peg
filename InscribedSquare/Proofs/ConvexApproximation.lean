import InscribedSquare.Proofs.InscribedSquareSize
import InscribedSquare.Proofs.StrictConvexApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From smooth strictly convex sets to all convex sets

This file is stage 2 of the proof of the theorem of Emch. Stage 1 gives an inscribed square for
each compact strictly convex set with a nonempty interior and no corners. Here this result is a
hypothesis. The theorem `hasInscribedSquare_of_convex_of_smooth` extends it to each compact convex
set with a nonempty interior.

The proof has four steps.

1. For each `n`, the file `StrictConvexApproximation.lean` gives a set `S n ⊇ K` of stage 1. Each
   point of `S n` is at distance at most `1 / (n + 1)` from `K`.
2. Stage 1 gives a square with center `z n` and vector `w n` in the frontier of `S n`. All these
   squares are in a bounded set, so a subsequence converges to a center `z` and a vector `w`.
3. The file `InscribedSquareSize.lean` gives `ρ / 2 ≤ ‖w n‖`, where `K` contains a disk of
   radius `ρ`. Thus `w ≠ 0`: the limit square is not a point.
4. A limit of points in the frontiers of the sets `S n` is in the frontier of `K`.
-/

open Complex Metric Set Filter Topology

namespace InscribedSquare

/-- Let `K` be a closed set, and let the closed sets `S n` contain `K`, with each point of `S n`
at distance at most `r n` from `K` and `r n → 0`. If `p n ∈ frontier (S n)` and `p n → q`, then
`q ∈ frontier K`. -/
theorem mem_frontier_of_tendsto {K : Set ℂ} (hc : IsClosed K) (hne : K.Nonempty)
    {S : ℕ → Set ℂ} (hKS : ∀ n, K ⊆ S n) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hS : ∀ n, ∀ x ∈ S n, infDist x K ≤ r n) (hSc : ∀ n, IsClosed (S n)) {p : ℕ → ℂ} {q : ℂ}
    (hp : Tendsto p atTop (𝓝 q)) (hpS : ∀ n, p n ∈ frontier (S n)) : q ∈ frontier K := by
  have h0 : infDist q K ≤ 0 := ge_of_tendsto'
    (by simpa using hr.add ((tendsto_const_nhds (x := q)).dist hp)) fun n =>
      infDist_le_infDist_add_dist.trans (by gcongr; exact hS n _ ((hSc n).frontier_subset (hpS n)))
  have hq : q ∈ K := (hc.mem_iff_infDist_zero hne).2 (le_antisymm h0 infDist_nonneg)
  refine ⟨subset_closure hq, fun hqi => ?_⟩
  obtain ⟨n, hn⟩ := (hp.eventually (isOpen_interior.mem_nhds hqi)).exists
  exact (hpS n).2 (interior_mono (hKS n) hn)

/-- If each point of `S` has norm at most `B`, and a square with center `z` and vector `w` has
the vertices `z + w` and `z - w` in `S`, then `(z, w)` has norm at most `B`. -/
theorem norm_center_vector_le {S : Set ℂ} {B : ℝ} (hB : ∀ x ∈ S, ‖x‖ ≤ B) {z w : ℂ}
    (h₀ : z + w ∈ S) (h₂ : z - w ∈ S) : ‖(z, w)‖ ≤ B := by
  have k₁ := norm_add_le (z + w) (z - w)
  have k₂ := norm_sub_le (z + w) (z - w)
  rw [show z + w + (z - w) = 2 * z by ring, norm_mul] at k₁
  rw [show z + w - (z - w) = 2 * w by ring, norm_mul] at k₂
  norm_num at k₁ k₂
  rw [norm_prod_le_iff]
  constructor <;> linarith [hB _ h₀, hB _ h₂]

/-- **Stage 2 of the theorem of Emch.** Assume that each compact strictly convex set with a
nonempty interior and no corners has an inscribed square in its frontier. Then the frontier of
each compact convex set with a nonempty interior has an inscribed square. -/
theorem hasInscribedSquare_of_convex_of_smooth
    (h1 : ∀ K' : Set ℂ, IsCompact K' → StrictConvex ℝ K' → (interior K').Nonempty →
      HasUniqueSupportNormals K' → HasInscribedSquare (frontier K'))
    {K : Set ℂ} (hK : Convex ℝ K) (hc : IsCompact K) (hi : (interior K).Nonempty) :
    HasInscribedSquare (frontier K) := by
  have hne : K.Nonempty := hi.mono interior_subset
  obtain ⟨c, hci⟩ := hi
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hci
  have hballK : ball c ρ ⊆ K := hball.trans interior_subset
  obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall 0
  have happ : ∀ n : ℕ, ∃ K' : Set ℂ, IsCompact K' ∧ StrictConvex ℝ K' ∧
      HasUniqueSupportNormals K' ∧ K ⊆ K' ∧ ∀ x ∈ K', infDist x K ≤ 1 / ((n : ℝ) + 1) :=
    fun n => exists_smooth_strictConvex_approximation hK hc hne (by positivity)
  choose S hSc hSs hSu hKS hSd using happ
  have hsq : ∀ n, ∃ zw : ℂ × ℂ, zw.2 ≠ 0 ∧ zw.1 + zw.2 ∈ frontier (S n) ∧
      zw.1 + I * zw.2 ∈ frontier (S n) ∧ zw.1 - zw.2 ∈ frontier (S n) ∧
      zw.1 - I * zw.2 ∈ frontier (S n) := by
    intro n
    obtain ⟨_, _, _, _, ⟨z, w, hw, rfl, rfl, rfl, rfl⟩, ha, hb, hc, hd⟩ :=
      h1 (S n) (hSc n) (hSs n) ⟨c, interior_mono (hKS n) hci⟩ (hSu n)
    exact ⟨(z, w), hw, ha, hb, hc, hd⟩
  choose zw hw h₀ h₁ h₂ h₃ using hsq
  have hbound : ∀ n, ∀ x ∈ S n, ‖x‖ ≤ M + 1 := fun n x hx => by
    obtain ⟨y, hy, hxy⟩ := hc.exists_infDist_eq_dist hne x
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    linarith [norm_sub_norm_le x y, mem_closedBall_zero_iff.mp (hM hy), hSd n x hx,
      dist_eq_norm x y]
  have hzw : ∀ n, zw n ∈ closedBall (0 : ℂ × ℂ) (M + 1) := fun n =>
    mem_closedBall_zero_iff.mpr (norm_center_vector_le (hbound n)
      ((hSc n).isClosed.frontier_subset (h₀ n)) ((hSc n).isClosed.frontier_subset (h₂ n)))
  obtain ⟨⟨z, w⟩, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hzw
  have hz : Tendsto (fun k => (zw (φ k)).1) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hlim
  have hw' : Tendsto (fun k => (zw (φ k)).2) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hlim
  have hw0 : w ≠ 0 := by
    have hge : ρ / 2 ≤ ‖w‖ := ge_of_tendsto' ((continuous_norm.tendsto _).comp hw') fun k =>
      le_norm_of_square_subset_frontier (hSs (φ k)).convex (hSc (φ k)).isClosed
        (hballK.trans (hKS (φ k))) (hw (φ k)) (h₀ (φ k)) (h₁ (φ k)) (h₂ (φ k)) (h₃ (φ k))
    intro h
    rw [h, norm_zero] at hge
    linarith
  have hr : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have key : ∀ {p : ℕ → ℂ} {q : ℂ}, Tendsto p atTop (𝓝 q) →
      (∀ k, p k ∈ frontier (S (φ k))) → q ∈ frontier K := fun hp hpS =>
    mem_frontier_of_tendsto hc.isClosed hne (fun k => hKS (φ k)) hr (fun k => hSd (φ k))
      (fun k => (hSc (φ k)).isClosed) hp hpS
  exact ⟨z + w, z + I * w, z - w, z - I * w, ⟨z, w, hw0, rfl, rfl, rfl, rfl⟩,
    key (hz.add hw') fun k => h₀ (φ k), key (hz.add (hw'.const_mul I)) fun k => h₁ (φ k),
    key (hz.sub hw') fun k => h₂ (φ k), key (hz.sub (hw'.const_mul I)) fun k => h₃ (φ k)⟩

end InscribedSquare
