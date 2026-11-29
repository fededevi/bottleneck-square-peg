import InscribedSquare.Definitions.SupportNormal
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Each frontier point of a convex set has a support line

Let `K` be a convex set in the plane with a nonempty interior. Each point of the frontier of `K`
has a unit support normal. The proof uses the theorem of Hahn and Banach. Both stages of the proof
of the theorem of Emch use this fact.
-/

open Complex ComplexConjugate

namespace InscribedSquare

/-- **Supporting line.** A convex set with a nonempty interior has a unit support normal at each
point of its frontier. -/
theorem exists_unit_supportNormal {K : Set ℂ} (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    {p : ℂ} (hp : p ∈ frontier K) : ∃ n : ℂ, ‖n‖ = 1 ∧ IsSupportNormal K p n := by
  obtain ⟨f, c, hf0, hfK, hfp⟩ := geometric_hahn_banach_of_nonempty_interior hK
    (convex_singleton p) (Set.disjoint_singleton_right.2 hp.2) hi (Set.singleton_nonempty p)
  set n : ℂ := ⟨f 1, f I⟩
  have hf : ∀ z : ℂ, f z = (z * conj n).re := fun z => by
    rw [show f z = f (z.re • (1 : ℂ) + z.im • I) by congr 1; apply Complex.ext <;> simp,
      map_add, map_smul, map_smul]
    simp [n, mul_re]
  have hn : n ≠ 0 := fun h => hf0 (by ext z; simp [hf z, h])
  refine ⟨(‖n‖⁻¹ : ℝ) * n, by simp [hn], fun y hy => ?_⟩
  rw [map_mul, conj_ofReal, mul_left_comm, re_ofReal_mul, ← hf, map_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hfK y hy, hfp p rfl])

end InscribedSquare
