import InscribedSquare.Definitions.Polygons
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# A square in a slab between two Lipschitz graphs

This is the slab lemma (the lemma in `NOTE.md`). The lower wall is the
graph of a `σA`-Lipschitz function `fA ≤ 0` with `fA 0 = 0`. The upper wall is the graph of a
`σB`-Lipschitz function `fB` with `fB 0 = ν`, which decreases on the left of `0` and increases on
the right of `0`. If `(1 + σA) (1 + σB) < 2`, then a square of side at least `ν` has two adjacent
vertices on each graph.

The proof follows the squares that stand on the lower graph. For each `x`, the side starts at
the point of the graph above `x` and ends at the point above `x + u`. The other two vertices come
from a turn by a right angle. A unique `u = u x` puts the fourth vertex on the upper graph, and
`u` is Lipschitz in `x`. The third vertex is below the upper graph for `x = 0` and above it where
`x + u x = 0`. The intermediate value theorem then gives the square.
-/

open Complex Set

namespace InscribedSquare

/-- A clamp to an interval does not make the distance of two points larger. -/
private theorem abs_clamp_sub_le (lo hi x y : ℝ) :
    |max lo (min x hi) - max lo (min y hi)| ≤ |x - y| := by
  rw [max_comm lo, max_comm lo]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa [abs_nonneg] using abs_min_sub_min_le_max x hi y hi

/-- A function with a Lipschitz bound is continuous. -/
private theorem continuous_of_abs_sub_le {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ K * |x - y|) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact (hf x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _))

/-- The square with the side vector `u + s i` from the vertex `p + a i`. -/
private theorem isSquare_side {p q r t a b c d u s : ℝ} (hu : u ≠ 0) (hq : q = p + u)
    (hb : b = a + s) (hr : r = p + u - s) (hc : c = a + s + u) (ht : t = p - s)
    (hd : d = a + u) : IsSquare (p + a * I) (q + b * I) (r + c * I) (t + d * I) := by
  subst hq hb hr hc ht hd
  refine ⟨p + a * I + (1 + I) * (u + s * I) / 2, -((1 + I) * (u + s * I)) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact hu (by linarith)
  all_goals apply Complex.ext <;> simp <;> ring

/-- The slab lemma for functions with a Lipschitz bound on all of `ℝ`. The conditions on the
signs and on the monotony are only on the windows. The result gives `x` and `u` such that the
square on the side from `x + fa x i` to `x + u + fa (x + u) i` has its other two vertices on the
graph of `fb`. -/
private theorem slab_core {fa fb : ℝ → ℝ} {σA σB ν T : ℝ} (hσA : 0 ≤ σA) (hσB : 0 ≤ σB)
    (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν : ν = (1 - σA - σB - σA * σB) * T) (hab : σA * σB < 1)
    (hA : ∀ x y, |fa x - fa y| ≤ σA * |x - y|) (hB : ∀ x y, |fb x - fb y| ≤ σB * |x - y|)
    (hA0 : fa 0 = 0) (hAle : ∀ x ∈ Icc (-T) T, fa x ≤ 0) (hB0 : fb 0 = ν)
    (hBl : AntitoneOn fb (Icc (-((1 + σA) * T)) 0))
    (hBr : MonotoneOn fb (Icc 0 ((1 + σA) * T))) :
    ∃ x ∈ Icc (-T) 0, ∃ u ∈ Icc 0 T, fa x + u = fb (x - (fa (x + u) - fa x)) ∧
      fa (x + u) + u = fb (x + u - (fa (x + u) - fa x)) := by
  have hfa := continuous_of_abs_sub_le hA
  have hfb := continuous_of_abs_sub_le hB
  have hσT := mul_nonneg hσA hT
  -- `F x u = 0` says that the fourth vertex is on the graph of `fb`.
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ, ∀ x u, F x u = fa x + u - fb (x - (fa (x + u) - fa x)) :=
    ⟨_, fun _ _ => rfl⟩
  have hFc : ∀ x, Continuous (F x) := fun x => by
    rw [show F x = _ from funext (hF x)]
    fun_prop
  -- `F x` increases at least at the rate `1 - σA σB`.
  have hmono : ∀ x u v, v ≤ u → (1 - σA * σB) * (u - v) ≤ F x u - F x v := fun x u v h => by
    have h1 := hA (x + v) (x + u)
    have h2 := hB (x - (fa (x + u) - fa x)) (x - (fa (x + v) - fa x))
    rw [show x + v - (x + u) = -(u - v) by ring, abs_neg, abs_of_nonneg (sub_nonneg.2 h)] at h1
    rw [show x - (fa (x + u) - fa x) - (x - (fa (x + v) - fa x)) = fa (x + v) - fa (x + u) by
      ring] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hσB
    rw [hF, hF]
    linarith [le_abs_self (fb (x - (fa (x + u) - fa x)) - fb (x - (fa (x + v) - fa x)))]
  have hmono' : ∀ x u v, (1 - σA * σB) * |u - v| ≤ |F x u - F x v| := fun x u v => by
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hmono x u v h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
      exact (hmono x v u h).trans (le_abs_self _)
  -- `F` is Lipschitz in `x`.
  have hlip : ∀ x y u, |F x u - F y u| ≤ (σA + σB + 2 * σA * σB) * |x - y| := fun x y u => by
    have h1 := hA x y
    have h2 := hA (x + u) (y + u)
    have h3 := hB (x - (fa (x + u) - fa x)) (y - (fa (y + u) - fa y))
    rw [show x + u - (y + u) = x - y by ring] at h2
    have h4 : |x - (fa (x + u) - fa x) - (y - (fa (y + u) - fa y))| ≤
        |x - y| + |fa (x + u) - fa (y + u)| + |fa x - fa y| := by
      calc _ = |(x - y - (fa (x + u) - fa (y + u))) + (fa x - fa y)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    have h5 := mul_le_mul_of_nonneg_left h4 hσB
    have h6 := mul_le_mul_of_nonneg_left h1 hσB
    have h7 := mul_le_mul_of_nonneg_left h2 hσB
    rw [hF, hF]
    calc _ = |(fa x - fa y) - (fb (x - (fa (x + u) - fa x)) - fb (y - (fa (y + u) - fa y)))| := by
          congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  -- For each `x ∈ [-T, 0]`, a root `u ∈ [0, T]` exists.
  have hex : ∀ x ∈ Icc (-T) 0, ∃ u ∈ Icc 0 T, F x u = 0 := fun x hx => by
    have hxT : x ∈ Icc (-T) T := ⟨hx.1, by linarith [hx.2]⟩
    have hbx : ν ≤ fb x := hB0 ▸ hBl ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith, le_rfl⟩ hx.2
    have hF0 : F x 0 = fa x - fb x := by rw [hF]; simp
    have hxa : |x| ≤ T := abs_le.2 ⟨hx.1, by linarith [hx.2]⟩
    have a1 := hA x 0
    have b1 := hB x 0
    rw [hA0, sub_zero, sub_zero] at a1
    rw [hB0, sub_zero] at b1
    have a2 := mul_le_mul_of_nonneg_left hxa hσA
    have b2 := mul_le_mul_of_nonneg_left hxa hσB
    have := hmono x T 0 hT
    obtain ⟨u, hu, h⟩ := intermediate_value_Icc hT (hFc x).continuousOn
      (show (0 : ℝ) ∈ Icc (F x 0) (F x T) from
        ⟨by linarith [hAle x hxT], by linarith [abs_le.1 a1, abs_le.1 b1]⟩)
    exact ⟨u, hu, h⟩
  -- A root for each `x`, with `x` clamped to `[-T, 0]`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ x, c x = max (-T) (min x 0) := ⟨_, fun _ => rfl⟩
  have hcm : ∀ x, c x ∈ Icc (-T) 0 := fun x =>
    hc x ▸ ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcx : ∀ x ∈ Icc (-T) 0, c x = x := fun x hx => by
    rw [hc, min_eq_left hx.2, max_eq_right hx.1]
  choose u hu hFu using fun x => hex _ (hcm x)
  -- The root depends continuously on `x`.
  have hK : 0 < 1 - σA * σB := by linarith
  have hM : 0 ≤ σA + σB + 2 * σA * σB := by positivity
  have hu_cont : Continuous u := by
    refine continuous_of_abs_sub_le (K := (σA + σB + 2 * σA * σB) / (1 - σA * σB))
      fun x y => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hK]
    have h1 := hmono' (c y) (u x) (u y)
    rw [hFu y, sub_zero] at h1
    have h2 := hlip (c y) (c x) (u x)
    rw [hFu x, sub_zero] at h2
    have h3 := abs_clamp_sub_le (-T) 0 y x
    rw [← hc, ← hc, abs_sub_comm y] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 hM]
  -- The third vertex is on or below the upper graph for `x = 0`.
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, ∀ x,
      H x = fa (x + u x) + u x - fb (x + u x - (fa (x + u x) - fa x)) := ⟨_, fun _ => rfl⟩
  have hHc : Continuous H := by
    rw [show H = _ from funext hH]
    fun_prop
  have h0 : (0 : ℝ) ∈ Icc (-T) 0 := ⟨by linarith, le_rfl⟩
  have hH0 : H 0 ≤ 0 := by
    have hU := hu 0
    have e1 := hFu 0
    rw [hcx 0 h0, hF, hA0, zero_add, sub_zero, zero_sub] at e1
    have hsU : fa (u 0) ≤ 0 := hAle _ ⟨by linarith [hU.1], hU.2⟩
    have a1 := hA (u 0) 0
    rw [hA0, sub_zero, sub_zero, abs_of_nonneg hU.1] at a1
    have a2 := mul_le_mul_of_nonneg_left hU.2 hσA
    have := hBr ⟨neg_nonneg.2 hsU, by linarith [abs_le.1 a1]⟩
      ⟨by linarith [hU.1], by linarith [abs_le.1 a1, hU.2]⟩
      (show -fa (u 0) ≤ u 0 - fa (u 0) by linarith [hU.1])
    rw [hH, hA0, zero_add, sub_zero]
    linarith
  -- The third vertex is on or above the upper graph where `x + u x = 0`.
  have hψ : Continuous fun x => x + u x := by fun_prop
  obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc (by linarith : -T ≤ 0) hψ.continuousOn
    (show (0 : ℝ) ∈ Icc (-T + u (-T)) (0 + u 0) from
      ⟨by linarith [(hu (-T)).2], by linarith [(hu 0).1]⟩)
  simp only at hψt
  have hHt : 0 ≤ H t := by
    have e2 := hFu t
    rw [hcx t ht, hF, hψt, hA0] at e2
    have hst : fa t ≤ 0 := hAle t ⟨ht.1, by linarith [ht.2]⟩
    have a1 := hA t 0
    rw [hA0, sub_zero, sub_zero] at a1
    have a2 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩ : |t| ≤ T) hσA
    have := hBl ⟨by linarith [abs_le.1 a1, ht.1], by linarith [ht.2]⟩
      ⟨by linarith [abs_le.1 a1], hst⟩ (show t - (0 - fa t) ≤ fa t by linarith [ht.2])
    rw [hH, hψt, hA0]
    simp only [zero_sub, neg_neg, zero_add] at this e2 ⊢
    linarith
  -- The intermediate value theorem gives the square.
  obtain ⟨x, hx, hHx⟩ := intermediate_value_Icc' ht.2 hHc.continuousOn
    (show (0 : ℝ) ∈ Icc (H 0) (H t) from ⟨hH0, hHt⟩)
  have hxm : x ∈ Icc (-T) 0 := ⟨ht.1.trans hx.1, hx.2⟩
  have e3 := hFu x
  rw [hcx x hxm, hF] at e3
  rw [hH] at hHx
  exact ⟨x, hxm, u x, hu x, by linarith, by linarith⟩

/-- **The slab lemma.** Let `σA, σB ≥ 0` with `(1 + σA) (1 + σB) < 2`, let `ν > 0`, and let
`T = ν / (2 - (1 + σA) (1 + σB))` and `L = (1 + σA) T`. Let `fA` be `σA`-Lipschitz on `[-T, T]`,
with `fA ≤ 0 = fA 0`. Let `fB` be `σB`-Lipschitz on `[-L, L]`, with `fB 0 = ν`, antitone on
`[-L, 0]` and monotone on `[0, L]`. Then there are two points `p + fA p i`, `q + fA q i` of the
graph of `fA` and two points `r + fB r i`, `t + fB t i` of the graph of `fB` that are the
vertices of a square in this cyclic order. Its side is at least `ν`. -/
theorem exists_square_slab {fA fB : ℝ → ℝ} {σA σB ν T : ℝ} (hσA : 0 ≤ σA) (hσB : 0 ≤ σB)
    (hσ : (1 + σA) * (1 + σB) < 2) (hν : 0 < ν) (hT : T = ν / (2 - (1 + σA) * (1 + σB)))
    (hA : ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, |fA x - fA y| ≤ σA * |x - y|)
    (hA0 : fA 0 = 0) (hAle : ∀ x ∈ Icc (-T) T, fA x ≤ 0)
    (hB : ∀ x ∈ Icc (-((1 + σA) * T)) ((1 + σA) * T),
      ∀ y ∈ Icc (-((1 + σA) * T)) ((1 + σA) * T), |fB x - fB y| ≤ σB * |x - y|)
    (hB0 : fB 0 = ν) (hBl : AntitoneOn fB (Icc (-((1 + σA) * T)) 0))
    (hBr : MonotoneOn fB (Icc 0 ((1 + σA) * T))) :
    ∃ p ∈ Icc (-T) T, ∃ q ∈ Icc (-T) T, ∃ r ∈ Icc (-((1 + σA) * T)) ((1 + σA) * T),
      ∃ t ∈ Icc (-((1 + σA) * T)) ((1 + σA) * T),
      IsSquare (p + fA p * I) (q + fA q * I) (r + fB r * I) (t + fB t * I) ∧
      ν ≤ dist (p + fA p * I : ℂ) (q + fA q * I) := by
  have hc : 0 < 2 - (1 + σA) * (1 + σB) := by linarith
  have hT0 : 0 < T := hT ▸ div_pos hν hc
  have hνT : ν = (1 - σA - σB - σA * σB) * T := by
    rw [hT]; field_simp; ring
  have hσT := mul_nonneg hσA hT0.le
  set L := (1 + σA) * T with hL
  have hL0 : 0 ≤ L := by positivity
  -- Extend `fA` and `fB` with constant values outside the windows.
  have hcl : ∀ {M x : ℝ}, x ∈ Icc (-M) M → max (-M) (min x M) = x := fun hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hclm : ∀ {M : ℝ} (x : ℝ), 0 ≤ M → max (-M) (min x M) ∈ Icc (-M) M := fun _ hM =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  obtain ⟨ga, hga⟩ : ∃ g : ℝ → ℝ, ∀ x, g x = fA (max (-T) (min x T)) := ⟨_, fun _ => rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ g : ℝ → ℝ, ∀ x, g x = fB (max (-L) (min x L)) := ⟨_, fun _ => rfl⟩
  have ea : ∀ x ∈ Icc (-T) T, ga x = fA x := fun x hx => by rw [hga, hcl hx]
  have eb : ∀ x ∈ Icc (-L) L, gb x = fB x := fun x hx => by rw [hgb, hcl hx]
  have hsl : Icc (-L) 0 ⊆ Icc (-L) L := Icc_subset_Icc_right hL0
  have hsr : Icc 0 L ⊆ Icc (-L) L := Icc_subset_Icc_left (by linarith)
  obtain ⟨x, hx, u, hu, h1, h2⟩ := slab_core (fa := ga) (fb := gb) hσA hσB hT0.le hν.le hνT
    (by nlinarith)
    (fun x y => by
      rw [hga, hga]
      exact (hA _ (hclm x hT0.le) _ (hclm y hT0.le)).trans
        (mul_le_mul_of_nonneg_left (abs_clamp_sub_le _ _ x y) hσA))
    (fun x y => by
      rw [hgb, hgb]
      exact (hB _ (hclm x hL0) _ (hclm y hL0)).trans
        (mul_le_mul_of_nonneg_left (abs_clamp_sub_le _ _ x y) hσB))
    (by rw [ea 0 ⟨by linarith, by linarith⟩, hA0])
    (fun x hx => by rw [ea x hx]; exact hAle x hx)
    (by rw [eb 0 ⟨by linarith, hL0⟩, hB0])
    (fun a ha b hb hab => by rw [eb a (hsl ha), eb b (hsl hb)]; exact hBl ha hb hab)
    (fun a ha b hb hab => by rw [eb a (hsr ha), eb b (hsr hb)]; exact hBr ha hb hab)
  -- All four vertices are in the windows.
  have hxT : x ∈ Icc (-T) T := ⟨hx.1, by linarith [hx.2]⟩
  have hxu : x + u ∈ Icc (-T) T := ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩
  rw [ea x hxT, ea (x + u) hxu] at h1 h2
  have hs := hA (x + u) hxu x hxT
  rw [add_sub_cancel_left, abs_of_nonneg hu.1] at hs
  have hs' := abs_le.1 (hs.trans (mul_le_mul_of_nonneg_left hu.2 hσA))
  have hr : x + u - (fA (x + u) - fA x) ∈ Icc (-L) L :=
    ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩
  have ht : x - (fA (x + u) - fA x) ∈ Icc (-L) L :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [eb _ ht] at h1
  rw [eb _ hr] at h2
  -- The side is at least `ν`.
  have hBν : ν ≤ fB (x - (fA (x + u) - fA x)) := by
    rcases le_total (x - (fA (x + u) - fA x)) 0 with h | h
    · exact hB0 ▸ hBl ⟨ht.1, h⟩ ⟨by linarith, le_rfl⟩ h
    · exact hB0 ▸ hBr ⟨le_rfl, hL0⟩ ⟨h, ht.2⟩ h
  have huν : ν ≤ u := by linarith [hAle x hxT]
  refine ⟨x, hxT, x + u, hxu, _, hr, _, ht,
    isSquare_side (u := u) (s := fA (x + u) - fA x) (by linarith) rfl (by ring) rfl
      (by linarith) rfl (by linarith), huν.trans ?_⟩
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp [abs_of_nonneg hu.1]

end InscribedSquare
