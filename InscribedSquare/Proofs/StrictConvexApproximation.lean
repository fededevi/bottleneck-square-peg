import InscribedSquare.Definitions.SupportNormal
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Approximation of a compact convex set by smooth strictly convex sets

Let `K` be a compact convex set in the plane, and let `r > 0`. This file makes a compact set
`K' ⊇ K` that is strictly convex and has no corners, with each point of `K'` at distance at most
`r` from `K`.

The construction has two steps.

1. The set `A` is the intersection of all closed disks of a large radius `R` that contain `K`.
   It is strictly convex, because each disk of radius `R` that contains two points `x ≠ y` also
   contains a fixed disk around each point strictly between `x` and `y`. A point `z` far from `K`
   is not in `A`: a disk of radius `R` that touches the support line between `z` and `K` contains
   `K` and not `z`.
2. The set `K'` is the sum of `A` and a closed disk of radius `ε`. Each frontier point `p` of `K'`
   is `a + e` with `a ∈ A` and `‖e‖ = ε`. The disk with center `a` and radius `ε` is in `K'`, so
   the only unit support normal at `p` is `e / ε`.

The approximation step of the theorem of Emch uses these sets.
-/

open Complex ComplexConjugate Metric Set
open scoped Pointwise

namespace InscribedSquare

/-- The square of the distance from `c` to a convex combination of `x` and `y`. -/
theorem norm_sub_combo_sq {a b : ℝ} (hab : a + b = 1) (x y c : ℂ) :
    ‖c - (a • x + b • y)‖ ^ 2 = a * ‖c - x‖ ^ 2 + b * ‖c - y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  obtain rfl : b = 1 - a := by linarith
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, add_re, sub_im, add_im, real_smul,
    mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- The intersection of all closed disks of a large radius that contain `K` is a compact
strictly convex set. It contains `K`, and each of its points is at distance at most `r` from
`K`. -/
theorem exists_strictConvex_superset {K : Set ℂ} (hK : Convex ℝ K) (hc : IsCompact K)
    (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ A : Set ℂ, IsCompact A ∧ StrictConvex ℝ A ∧ K ⊆ A ∧ ∀ x ∈ A, infDist x K ≤ r := by
  obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := hne
  have hM0 : 0 ≤ M := (norm_nonneg k).trans (mem_closedBall_zero_iff.mp (hM hk))
  set R := (4 * M ^ 2 + r ^ 2) / (2 * r) + M + r with hR_def
  have hRr : 2 * R * r = 4 * M ^ 2 + r ^ 2 + 2 * r * (M + r) := by
    rw [hR_def]; field_simp; ring
  have hMR : M + r ≤ R := by linarith [show 0 ≤ (4 * M ^ 2 + r ^ 2) / (2 * r) by positivity]
  set A := ⋂ c ∈ {c : ℂ | K ⊆ closedBall c R}, closedBall c R
  have hmem : ∀ x, x ∈ A ↔ ∀ c, K ⊆ closedBall c R → ‖c - x‖ ≤ R := fun x => by
    simp [A, dist_eq_norm, norm_sub_rev]
  refine ⟨A, (isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_biInter fun _ _ => isClosed_closedBall) fun x hx => ?_, ?_,
    fun x hx => (hmem x).2 fun c hcK => by simpa [dist_eq_norm, norm_sub_rev] using hcK hx, ?_⟩
  · simpa [dist_eq_norm] using
      (hmem x).1 hx 0 (hM.trans (closedBall_subset_closedBall (by linarith)))
  · -- Each disk of radius `R` around `K` contains the disk of radius `δ` around `a x + b y`.
    intro x hx y hy hxy a b ha hb hab
    have hxy' := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    set δ := a * b * ‖x - y‖ ^ 2 / (2 * R)
    have hδ : 0 < δ := by positivity
    have hδR : 2 * R * δ = a * b * ‖x - y‖ ^ 2 := by
      simp only [δ]; field_simp [show R ≠ 0 by linarith]
    refine isOpen_ball.subset_interior_iff.2 (fun q hq => (hmem q).2 fun c hcK => ?_)
      (mem_ball_self hδ)
    have h2 := norm_sub_combo_sq hab x y c
    have hx' := pow_le_pow_left₀ (norm_nonneg _) ((hmem x).1 hx c hcK) 2
    have hy' := pow_le_pow_left₀ (norm_nonneg _) ((hmem y).1 hy c hcK) 2
    have h2' : ‖c - (a • x + b • y)‖ ^ 2 ≤ R ^ 2 - 2 * R * δ := by
      rw [h2, hδR, ← one_mul (R ^ 2), ← hab]
      nlinarith [mul_le_mul_of_nonneg_left hx' ha.le, mul_le_mul_of_nonneg_left hy' hb.le]
    have hRδ : δ ≤ R := by nlinarith [sq_nonneg ‖c - (a • x + b • y)‖]
    have h3 : ‖c - (a • x + b • y)‖ ≤ R - δ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 (by nlinarith)
    have hq' : ‖a • x + b • y - q‖ < δ := by rw [norm_sub_rev]; exact mem_ball_iff_norm.1 hq
    linarith [norm_sub_le_norm_sub_add_norm_sub c (a • x + b • y) q]
  · -- A point `z` far from `K` is outside a disk of radius `R` that touches the support line.
    intro z hz
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, hpd⟩ := hc.exists_infDist_eq_dist ⟨k, hk⟩ z
    set d := ‖z - p‖ with hd
    have hdr : r < d := by rw [hd, ← dist_eq_norm, ← hpd]; exact hlt
    have hproj : ∀ y ∈ K, ((y - p) * conj (z - p)).re ≤ 0 := fun y hy => by
      have := (norm_eq_iInf_iff_real_inner_le_zero hK hp).1
        (by rw [← dist_eq_norm, ← hpd, infDist_eq_iInf]; simp only [dist_eq_norm]) y hy
      rwa [Complex.inner] at this
    set t := (R - r) / d
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have htd : t * d = R - r := by simp only [t]; field_simp [show d ≠ 0 by linarith]
    have hKc : K ⊆ closedBall (p - t * (z - p)) R := fun y hy => by
      rw [mem_closedBall_iff_norm]
      have hid : ‖y - (p - t * (z - p))‖ ^ 2 =
          ‖y - p‖ ^ 2 + 2 * t * ((y - p) * conj (z - p)).re + t ^ 2 * d ^ 2 := by
        simp only [hd, ← normSq_eq_norm_sq, normSq_apply, mul_re, mul_im,
          ofReal_re, ofReal_im, conj_re, conj_im, sub_re, sub_im]
        ring
      have hyp : ‖y - p‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
        linarith [mem_closedBall_zero_iff.mp (hM hy), mem_closedBall_zero_iff.mp (hM hp)])
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
      rw [hid, show t ^ 2 * d ^ 2 = (t * d) ^ 2 by ring, htd]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 (hproj y hy),
        pow_le_pow_left₀ (norm_nonneg _) hyp 2]
    have hzc := (hmem z).1 hz _ hKc
    rw [show p - t * (z - p) - z = ((-(1 + t) : ℝ) : ℂ) * (z - p) by push_cast; ring, norm_mul,
      norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hzc
    nlinarith

/-- Let `n` be a unit support normal of a set `S` at `a + e`. If `‖e‖ = ε` with `ε > 0`, and
`a + ε n ∈ S`, then `e = ε n`. -/
theorem eq_smul_of_isSupportNormal {S : Set ℂ} {a e n : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hn1 : ‖n‖ = 1) (he : ‖e‖ = ε) (hS : a + (ε : ℂ) * n ∈ S)
    (hn : IsSupportNormal S (a + e) n) : e = (ε : ℂ) * n := by
  have key := hn _ hS
  rw [show a + (ε : ℂ) * n - (a + e) = (ε : ℂ) * n - e by ring] at key
  have hn2 : n.re * n.re + n.im * n.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hn1]; norm_num
  have he2 : e.re * e.re + e.im * e.im = ε ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq, he]
  simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, conj_re, conj_im] at key
  refine (sub_eq_zero.1 (normSq_eq_zero.1 (le_antisymm ?_ (normSq_nonneg _)))).symm
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
  nlinarith

/-- The sum of a compact strictly convex set `A` and a closed disk of radius `ε > 0` is compact
and strictly convex, and it has no corners. -/
theorem add_closedBall_properties {A : Set ℂ} (hA : IsCompact A) (hsA : StrictConvex ℝ A)
    {ε : ℝ} (hε : 0 < ε) :
    IsCompact (A + closedBall 0 ε) ∧ StrictConvex ℝ (A + closedBall 0 ε) ∧
      HasUniqueSupportNormals (A + closedBall 0 ε) := by
  have hcomp : IsCompact (A + closedBall 0 ε) := hA.add (isCompact_closedBall 0 ε)
  refine ⟨hcomp, hsA.add (strictConvex_closedBall ℝ 0 ε), fun p hp n₁ n₂ hn₁ hn₂ hs₁ hs₂ => ?_⟩
  obtain ⟨a, ha, e, he, rfl⟩ := hcomp.isClosed.frontier_subset hp
  have heε : ‖e‖ = ε := le_antisymm (mem_closedBall_zero_iff.mp he) (not_lt.1 fun hlt =>
    hp.2 (subset_interior_add_right (add_mem_add ha
      (by rwa [interior_closedBall _ hε.ne', mem_ball_zero_iff]))))
  have hmem : ∀ n : ℂ, ‖n‖ = 1 → a + (ε : ℂ) * n ∈ A + closedBall 0 ε := fun n hn =>
    Set.add_mem_add ha (by simp [hn, abs_of_pos hε])
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr hε.ne')
    ((eq_smul_of_isSupportNormal hε hn₁ heε (hmem n₁ hn₁) hs₁).symm.trans
      (eq_smul_of_isSupportNormal hε hn₂ heε (hmem n₂ hn₂) hs₂))

/-- A compact convex set `K` has, for each `r > 0`, a compact superset `K'` that is strictly
convex and has no corners. Each point of `K'` is at distance at most `r` from `K`. -/
theorem exists_smooth_strictConvex_approximation {K : Set ℂ} (hK : Convex ℝ K)
    (hc : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ K' : Set ℂ, IsCompact K' ∧ StrictConvex ℝ K' ∧ HasUniqueSupportNormals K' ∧ K ⊆ K' ∧
      ∀ x ∈ K', infDist x K ≤ r := by
  obtain ⟨A, hA, hsA, hKA, hdA⟩ := exists_strictConvex_superset hK hc hne (half_pos hr)
  obtain ⟨h1, h2, h3⟩ := add_closedBall_properties hA hsA (half_pos hr)
  refine ⟨A + closedBall 0 (r / 2), h1, h2, h3, fun x hx => ?_, ?_⟩
  · have h := Set.add_mem_add (hKA hx) (mem_closedBall_self (x := (0 : ℂ)) (half_pos hr).le)
    rwa [add_zero] at h
  · rintro _ ⟨a, ha, e, he, rfl⟩
    calc infDist (a + e) K ≤ infDist a K + dist (a + e) a := infDist_le_infDist_add_dist
      _ ≤ r / 2 + r / 2 := by
        apply add_le_add (hdA a ha)
        rw [dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp he
      _ = r := by ring

end InscribedSquare
