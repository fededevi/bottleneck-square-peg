import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import InscribedSquare.Definitions.Polygons
import InscribedSquare.Proofs.ConvexSlice
import InscribedSquare.Proofs.ContinuousChoice
import InscribedSquare.Proofs.IntermediateValue
import InscribedSquare.Proofs.RhombusUniqueness
import InscribedSquare.Proofs.SupportLine

/-!
# Squares in strictly convex sets with no corners

This file proves stage 1 of the theorem of Emch (1913). Let `K` be a compact and strictly convex
set in the plane with a nonempty interior. Each point of its frontier has exactly one unit support
normal. Then the frontier of `K` has an inscribed square.

The proof follows Emch. Let `u = e^{iθ}`. A rhombus
has a center `m` and the half diagonals `s` and `t`. Its vertices are `m ± s u` and `m ± t i u`.

- *Existence.* Turn `K` by `e^{-iθ}`. The medians of the horizontal and the vertical chords cross.
  The two chords through the crossing give a rhombus. The rhombus is not degenerate: if `s = 0`
  and `t = 0`, then two different unit vectors are support normals at the center.
- *No shrinking.* There is `δ > 0` with `s ≥ δ` for each rhombus with `s, t > 0`. The proof takes a
  sequence of rhombi with `s → 0` and a limit. If `t` does not go to `0`, then the limit center is
  the midpoint of two frontier points, which contradicts strict convexity. Else the four vertices
  tend to one point. The unit support normal is a continuous function on the frontier, so the
  normals at the four vertices tend to one unit normal `N` with `⟪N, u⟫ = 0` and `⟪N, i u⟫ = 0`.
  Thus `N = 0`, which is false.
- *Continuity.* The rhombus is unique (theorem V of Emch), so it depends continuously on `θ`.
- *Square.* The rhombus for `θ + π/2` is the rhombus for `θ` with `s` and `t` interchanged. The
  intermediate value theorem gives a `θ` with `s = t`, which is a square.
-/

open Complex ComplexConjugate Set Filter Topology

namespace InscribedSquare

/-- The four points `m ± s u` and `m ± t i u` are on the frontier of `K`. -/
private def IsRhombus (K : Set ℂ) (u m : ℂ) (s t : ℝ) : Prop :=
  m + s * u ∈ frontier K ∧ m - s * u ∈ frontier K ∧
    m + t * (I * u) ∈ frontier K ∧ m - t * (I * u) ∈ frontier K

/-- The rhombus with the direction `i u` has the half diagonals in the opposite order. -/
private theorem IsRhombus.rotate {K : Set ℂ} {u m : ℂ} {s t : ℝ} (h : IsRhombus K u m s t) :
    IsRhombus K (I * u) m t s := by
  have e₁ : m + s * (I * (I * u)) = m - s * u := by linear_combination (s * u) * I_mul_I
  have e₂ : m - s * (I * (I * u)) = m + s * u := by linear_combination (-(s * u)) * I_mul_I
  exact ⟨h.2.2.1, h.2.2.2, e₁ ▸ h.2.1, e₂ ▸ h.1⟩

/-! ### Elementary facts -/

/-- A point is not on the frontier of a closed strictly convex set if it is the midpoint of two
different frontier points. -/
private theorem not_mem_frontier_of_midpoint {K : Set ℂ} (hK : StrictConvex ℝ K)
    (hKc : IsClosed K) {m w : ℂ} (hw : w ≠ 0) (h₁ : m + w ∈ frontier K)
    (h₂ : m - w ∈ frontier K) : m ∉ frontier K := by
  intro hm
  have hne : m + w ≠ m - w := fun h => hw (by linear_combination h / 2)
  have h := hK (hKc.frontier_subset h₁) (hKc.frontier_subset h₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (m + w) + (1 / 2 : ℝ) • (m - w) = m by
    simp only [Complex.real_smul]; push_cast; ring] at h
  exact disjoint_interior_frontier.le_bot ⟨h, hm⟩

/-- The center of a rhombus in a closed convex set is a point of the set. -/
private theorem IsRhombus.center_mem {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsClosed K)
    {u m : ℂ} {s t : ℝ} (h : IsRhombus K u m s t) : m ∈ K := by
  have h' := hK (hKc.frontier_subset h.1) (hKc.frontier_subset h.2.1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h' using 1
  simp only [Complex.real_smul]; push_cast; ring

/-- A half diagonal of a rhombus in a compact set is at most the diameter of the set. -/
private theorem IsRhombus.le_diam {K : Set ℂ} (hc : IsCompact K) {u m : ℂ} {s t : ℝ}
    (hu : ‖u‖ = 1) (hs : 0 ≤ s) (h : IsRhombus K u m s t) : s ≤ Metric.diam K := by
  have hd := Metric.dist_le_diam_of_mem hc.isBounded (hc.isClosed.frontier_subset h.1)
    (hc.isClosed.frontier_subset h.2.1)
  rw [dist_eq_norm, show m + s * u - (m - s * u) = ((2 * s : ℝ) : ℂ) * u by push_cast; ring,
    norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hd
  linarith

/-! ### Support normals -/

/-- A support normal of the set `K` turned by `u⁻¹` gives a support normal of `K`. -/
private theorem isSupportNormal_of_preimage_mul {K : Set ℂ} {u p n : ℂ} (hu : ‖u‖ = 1)
    (h : IsSupportNormal ((· * u) ⁻¹' K) p n) : IsSupportNormal K (p * u) (n * u) := by
  intro y hy
  have huu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hy' : y * conj u ∈ (· * u) ⁻¹' K := by
    show y * conj u * u ∈ K
    rwa [mul_assoc, mul_comm (conj u), huu, mul_one]
  have e : (y - p * u) * conj (n * u) = (y * conj u - p) * conj n := by
    rw [map_mul]; linear_combination (-p * conj n) * huu
  rw [e]
  exact h _ hy'

/-- The function `k ↦ ⟪f k, g k⟫` has the limit `⟪a, b⟫`. -/
private theorem tendsto_re_mul_conj {f g : ℕ → ℂ} {a b : ℂ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun k => (f k * conj (g k)).re) atTop (𝓝 (a * conj b).re) :=
  (Complex.continuous_re.tendsto _).comp (hf.mul ((Complex.continuous_conj.tendsto _).comp hg))

/-- **The support normal moves continuously.** For a convex set with a nonempty interior and no
corners, the unit support normal is a continuous function on the frontier. -/
private theorem exists_continuous_supportNormal {K : Set ℂ} (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) (hs : HasUniqueSupportNormals K) :
    ∃ N : frontier K → ℂ, Continuous N ∧ ∀ p, ‖N p‖ = 1 ∧ IsSupportNormal K p (N p) := by
  choose N hN1 hN using fun p : frontier K => exists_unit_supportNormal hK hi p.2
  refine ⟨N, continuous_of_unique_of_isClosed (isCompact_sphere (0 : ℂ) 1)
    (P := fun p n => IsSupportNormal K p.1 n) ?_ (fun p => by simp [hN1 p]) hN
    (fun p n hn hP => hs p.1 p.2 _ _ (by simpa using hn) (hN1 p) hP (hN p)),
    fun p => ⟨hN1 p, hN p⟩⟩
  simp only [IsSupportNormal, ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

/-- If `n` is a support normal at `p` and `p - r w` is in `K` with `r > 0`, then `⟪w, n⟫ ≥ 0`. -/
private theorem IsSupportNormal.re_mul_conj_nonneg {K : Set ℂ} {p n w : ℂ} {r : ℝ}
    (h : IsSupportNormal K p n) (hq : p - r * w ∈ K) (hr : 0 < r) : 0 ≤ (w * conj n).re := by
  have h' := h _ hq
  have e : (p - r * w - p) * conj n = ((-r : ℝ) : ℂ) * (w * conj n) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul] at h'
  nlinarith

/-! ### Existence of a rhombus -/

/-- The reflection in the diagonal as a homeomorphism. -/
private def swapHomeomorph : ℂ ≃ₜ ℂ where
  toEquiv := swapAxes_involutive.toPerm _
  continuous_toFun := continuous_swapAxes
  continuous_invFun := continuous_swapAxes

private theorem swapAxes_coords (a b : ℝ) : swapAxes ((a : ℂ) + b * I) = (b : ℂ) + a * I := by
  apply Complex.ext <;> simp [swapAxes]

/-- The facts on one horizontal chord of a compact strictly convex set. If the chord is one
point, then the height is the lowest or the highest height of the set. -/
private theorem chord_facts {S : Set ℂ} (hS : IsCompact S) (hSc : StrictConvex ℝ S)
    (hne : S.Nonempty) {y : ℝ} (hy : y ∈ Icc (sInf (im '' S)) (sSup (im '' S))) :
    (sliceLeft S y : ℂ) + y * I ∈ frontier S ∧ (sliceRight S y : ℂ) + y * I ∈ frontier S ∧
      sliceLeft S y ≤ sliceRight S y ∧
      (sliceLeft S y = sliceRight S y →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ S, σ * (z.im - y) ≤ 0) := by
  refine ⟨sliceLeft_mem_frontier hS hSc.convex hne hy,
    sliceRight_mem_frontier hS hSc.convex hne hy,
    sliceLeft_le_sliceRight hS hSc.convex hne hy, fun heq => ?_⟩
  have hT : IsCompact (im '' S) := hS.image continuous_im
  rcases eq_or_lt_of_le hy.2 with h | h
  · refine ⟨1, .inl rfl, fun z hz => ?_⟩
    linarith [h ▸ le_csSup hT.bddAbove (mem_image_of_mem _ hz)]
  · rcases eq_or_lt_of_le hy.1 with h' | h'
    · refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      linarith [h' ▸ csInf_le hT.bddBelow (mem_image_of_mem _ hz)]
    · exact absurd (sliceLeft_lt_sliceRight hS hSc hne ⟨h', h⟩) (by rw [heq]; exact lt_irrefl _)

/-- **Steps M and C.** For each unit vector `u`, the crossing of the two medians of `K` turned by
`u⁻¹` gives a rhombus with `s, t > 0`. If `s = 0` or `t = 0`, then strict convexity or the
uniqueness of the support normals gives a contradiction. -/
private theorem exists_rhombus {K : Set ℂ} (hc : IsCompact K) (hK : StrictConvex ℝ K)
    (hi : (interior K).Nonempty) (hs : HasUniqueSupportNormals K) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ m : ℂ, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ IsRhombus K u m s t := by
  have hne := hi.mono interior_subset
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let K' := (· * u) ⁻¹' K
  have hfr : frontier K' = (· * u) ⁻¹' frontier K :=
    ((Homeomorph.mulRight₀ u hu0).preimage_frontier K).symm
  have hc' : IsCompact K' := (Homeomorph.mulRight₀ u hu0).isCompact_preimage.2 hc
  have hK' : StrictConvex ℝ K' :=
    hK.is_linear_preimage (LinearMap.mulRight ℝ u).isLinear (continuous_mul_const u)
      (mul_left_injective₀ hu0)
  have hne' : K'.Nonempty :=
    ⟨hne.some * u⁻¹, show _ * u⁻¹ * u ∈ K by rw [inv_mul_cancel_right₀ hu0]; exact hne.some_mem⟩
  let K'' := swapAxes ⁻¹' K'
  have himg : swapAxes '' K' = K'' := image_swapAxes_eq_preimage K'
  have hc'' : IsCompact K'' := himg ▸ hc'.image continuous_swapAxes
  have hK'' : StrictConvex ℝ K'' := hK'.is_linear_preimage isLinearMap_swapAxes
    continuous_swapAxes swapAxes_involutive.injective
  have hne'' : K''.Nonempty := himg ▸ hne'.image _
  have hfr'' : frontier K'' = swapAxes ⁻¹' frontier K' :=
    (swapHomeomorph.preimage_frontier K').symm
  obtain ⟨x, hx, hcross⟩ := exists_sliceMid_cross hc' hK'.convex hne'
  rw [himg] at hcross
  have hx'' : x ∈ Icc (sInf (im '' K'')) (sSup (im '' K'')) := by
    rwa [← himg, im_image_swapAxes]
  have hy : sliceMid K'' x ∈ Icc (sInf (im '' K')) (sSup (im '' K')) := by
    have := mapsTo_sliceMid hc'' hK''.convex hne'' hx''
    rw [← himg, re_image_swapAxes] at this
    rwa [himg] at this
  set y := sliceMid K'' x with hy_def
  obtain ⟨hL, hR, hLR, hdeg⟩ := chord_facts hc' hK' hne' hy
  obtain ⟨hL', hR', hLR', hdeg'⟩ := chord_facts hc'' hK'' hne'' hx''
  have hxC : (x : ℂ) = ((sliceLeft K' y : ℂ) + sliceRight K' y) / 2 := by
    rw [← hcross]; unfold sliceMid; push_cast; ring
  have hyC : (y : ℂ) = ((sliceLeft K'' x : ℂ) + sliceRight K'' x) / 2 := by
    rw [hy_def]; unfold sliceMid; push_cast; ring
  have hmov : ∀ p ∈ frontier K', p * u ∈ frontier K := fun p hp => by rwa [hfr] at hp
  have hswap : ∀ a : ℝ, (a : ℂ) + x * I ∈ frontier K'' → ((x : ℂ) + a * I) * u ∈ frontier K :=
    fun a ha => hmov _ (by rw [hfr''] at ha; rw [← swapAxes_coords]; exact ha)
  have hR : IsRhombus K u (((x : ℂ) + y * I) * u) ((sliceRight K' y - sliceLeft K' y) / 2)
      ((sliceRight K'' x - sliceLeft K'' x) / 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hmov _ hR using 1; push_cast; linear_combination u * hxC
    · convert hmov _ hL using 1; push_cast; linear_combination u * hxC
    · convert hswap _ hR' using 1; push_cast; linear_combination I * u * hyC
    · convert hswap _ hL' using 1; push_cast; linear_combination I * u * hyC
  set m := ((x : ℂ) + y * I) * u
  rcases (sub_nonneg.2 hLR).lt_or_eq with hs1 | hs1 <;>
    rcases (sub_nonneg.2 hLR').lt_or_eq with ht1 | ht1
  · exact ⟨m, _, _, by linarith, by linarith, hR⟩
  · exact absurd (by simpa [← ht1] using hR.2.2.1) (not_mem_frontier_of_midpoint hK hc.isClosed
      (mul_ne_zero (ofReal_ne_zero.2 (by linarith)) hu0) hR.1 hR.2.1)
  · exact absurd (by simpa [← hs1] using hR.1) (not_mem_frontier_of_midpoint hK hc.isClosed
      (mul_ne_zero (ofReal_ne_zero.2 (by linarith)) (mul_ne_zero I_ne_zero hu0)) hR.2.2.1
      hR.2.2.2)
  -- If `s = t = 0`, then `±i u` and `±u` are support normals at the center.
  exfalso
  obtain ⟨σ₁, h₁, hn₁⟩ := hdeg (by linarith)
  obtain ⟨σ₂, h₂, hn₂⟩ := hdeg' (by linarith)
  have hσ : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → |σ| = 1 := by rintro σ (rfl | rfl) <;> simp
  have hm : m ∈ frontier K := by simpa [← hs1] using hR.1
  have e := mul_right_cancel₀ hu0 (hs m hm _ _ (by simp [hσ σ₁ h₁, hu]) (by simp [hσ σ₂ h₂, hu])
    (isSupportNormal_of_preimage_mul hu (n := σ₁ * I) fun z hz => by
      simp [mul_re]; linarith [hn₁ z hz])
    (isSupportNormal_of_preimage_mul hu (n := σ₂) fun z hz => by
      have := hn₂ (swapAxes z) (show swapAxes (swapAxes z) ∈ K' by rwa [swapAxes_involutive z])
      simp [swapAxes] at this; simp [mul_re]; linarith))
  have := congrArg re e
  simp at this
  rcases h₂ with rfl | rfl <;> norm_num at this

/-! ### Step N: the rhombi do not shrink -/

/-- **Step N.** There is `δ > 0` such that each rhombus with `s, t > 0` has `s ≥ δ`. -/
private theorem exists_le_of_isRhombus {K : Set ℂ} (hc : IsCompact K) (hK : StrictConvex ℝ K)
    (hi : (interior K).Nonempty) (hs : HasUniqueSupportNormals K) :
    ∃ δ > 0, ∀ u : ℂ, ‖u‖ = 1 → ∀ (m : ℂ) (s t : ℝ), 0 < s → 0 < t →
      IsRhombus K u m s t → δ ≤ s := by
  by_contra hcon
  push Not at hcon
  have h' : ∀ k : ℕ, ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ (m : ℂ) (s t : ℝ), 0 < s ∧ 0 < t ∧
      IsRhombus K u m s t ∧ s < 1 / ((k : ℝ) + 1) := fun k => hcon _ (by positivity)
  choose u hu m s t hs0 ht0 hR hlt using h'
  obtain ⟨N, hNc, hN⟩ := exists_continuous_supportNormal hK.convex hi hs
  have hKc := hc.isClosed
  have hmem : ∀ k, (u k, m k, m k + t k * (I * u k)) ∈ Metric.sphere (0 : ℂ) 1 ×ˢ K ×ˢ K :=
    fun k => ⟨by simp [hu k], (hR k).center_mem hK.convex hKc, hKc.frontier_subset (hR k).2.2.1⟩
  obtain ⟨⟨u₀, m₀, b₀⟩, ⟨hu₀, -, -⟩, φ, hφ, hlim⟩ :=
    ((isCompact_sphere 0 1).prod (hc.prod hc)).tendsto_subseq hmem
  have tu : Tendsto (fun k => u (φ k)) atTop (𝓝 u₀) := hlim.fst_nhds
  have tm : Tendsto (fun k => m (φ k)) atTop (𝓝 m₀) := hlim.snd_nhds.fst_nhds
  have tb : Tendsto (fun k => m (φ k) + t (φ k) * (I * u (φ k))) atTop (𝓝 b₀) :=
    hlim.snd_nhds.snd_nhds
  have ts : Tendsto (fun k => ((s (φ k) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h0 : Tendsto s atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (hs0 k).le) (fun k => (hlt k).le)
    exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp (h0.comp hφ.tendsto_atTop)
  have ta : Tendsto (fun k => m (φ k) + s (φ k) * u (φ k)) atTop (𝓝 m₀) := by
    simpa using tm.add (ts.mul tu)
  have tc : Tendsto (fun k => m (φ k) - s (φ k) * u (φ k)) atTop (𝓝 m₀) := by
    simpa using tm.sub (ts.mul tu)
  have td : Tendsto (fun k => m (φ k) - t (φ k) * (I * u (φ k))) atTop (𝓝 (2 * m₀ - b₀)) :=
    ((tm.const_mul 2).sub tb).congr fun k => by ring
  have hm₀ : m₀ ∈ frontier K :=
    isClosed_frontier.mem_of_tendsto ta (Eventually.of_forall fun k => (hR (φ k)).1)
  have hd₀ : 2 * m₀ - b₀ ∈ frontier K :=
    isClosed_frontier.mem_of_tendsto td (Eventually.of_forall fun k => (hR (φ k)).2.2.2)
  -- If the second diagonal does not shrink, the limit center is a midpoint of two frontier points.
  by_cases hbm : b₀ = m₀
  swap
  · exact not_mem_frontier_of_midpoint hK hKc (sub_ne_zero.2 hbm)
      (isClosed_frontier.mem_of_tendsto (by rwa [add_sub_cancel])
        (Eventually.of_forall fun k => (hR (φ k)).2.2.1))
      (by convert hd₀ using 1; ring) hm₀
  subst hbm
  -- The four vertices tend to `b₀`, so their support normals tend to the normal `n` at `b₀`.
  set n := N ⟨b₀, hm₀⟩
  have tN : ∀ {v : ℕ → ℂ} (hv : ∀ k, v k ∈ frontier K), Tendsto v atTop (𝓝 b₀) →
      Tendsto (fun k => N ⟨v k, hv k⟩) atTop (𝓝 n) :=
    fun _ hv => (hNc.tendsto _).comp (tendsto_subtype_rng.2 hv)
  -- Test each support inequality on the opposite vertex.
  have i : ∀ (v : frontier K) (w : ℂ) (r : ℝ), (v : ℂ) - ((2 * r : ℝ) : ℂ) * w ∈ K → 0 < r →
      0 ≤ (w * conj (N v)).re := fun v w r hq hr =>
    (hN v).2.re_mul_conj_nonneg hq (by linarith)
  have hR' := fun k => hR (φ k)
  have j₁ := ge_of_tendsto' (tendsto_re_mul_conj tu (tN (fun k => (hR' k).1) ta)) fun k =>
    i _ _ _ (by convert hKc.frontier_subset (hR' k).2.1 using 1; push_cast; ring) (hs0 _)
  have j₂ := ge_of_tendsto' (tendsto_re_mul_conj tu.neg (tN (fun k => (hR' k).2.1) tc)) fun k =>
    i _ _ _ (by convert hKc.frontier_subset (hR' k).1 using 1; push_cast; ring) (hs0 _)
  have j₃ := ge_of_tendsto' (tendsto_re_mul_conj (tu.const_mul I) (tN (fun k => (hR' k).2.2.1) tb))
    fun k => i _ _ _ (by convert hKc.frontier_subset (hR' k).2.2.2 using 1; push_cast; ring)
      (ht0 _)
  have j₄ := ge_of_tendsto' (tendsto_re_mul_conj (tu.const_mul I).neg
    (tN (fun k => (hR' k).2.2.2) (by convert td using 2; ring))) fun k =>
    i _ _ _ (by convert hKc.frontier_subset (hR' k).2.2.1 using 1; push_cast; ring) (ht0 _)
  simp only [neg_mul, neg_re, mul_assoc, I_mul_re] at j₂ j₃ j₄
  have hz : u₀ * conj n = 0 := Complex.ext (by rw [zero_re]; linarith) (by rw [zero_im]; linarith)
  rcases mul_eq_zero.1 hz with h | h
  · simp [h] at hu₀
  · have h1 : ‖n‖ = 1 := (hN _).1
    rw [(map_eq_zero _).1 h, norm_zero] at h1
    exact zero_ne_one h1

/-! ### The square -/

/-- **Stage 1 of the theorem of Emch (1913).** Let `K` be a compact and strictly convex set in the
plane with a nonempty interior, such that each frontier point has exactly one unit support normal.
Then the frontier of `K` has an inscribed square. -/
theorem hasInscribedSquare_of_strictConvex {K : Set ℂ} (hc : IsCompact K)
    (hK : StrictConvex ℝ K) (hi : (interior K).Nonempty) (hs : HasUniqueSupportNormals K) :
    HasInscribedSquare (frontier K) := by
  obtain ⟨δ, hδ, hle⟩ := exists_le_of_isRhombus hc hK hi hs
  let e : ℝ → ℂ := fun θ => exp (θ * I)
  have he : ∀ θ, ‖e θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have he0 : ∀ θ, e θ ≠ 0 := fun θ => Complex.exp_ne_zero _
  choose M S T hS hT hR using fun θ => exists_rhombus hc hK hi hs (he θ)
  set D := Metric.diam K
  let f : ℝ → ℂ × ℝ × ℝ := fun θ => (M θ, S θ, T θ)
  have hP : IsClosed {q : ℝ × ℂ × ℝ × ℝ | IsRhombus K (e q.1) q.2.1 q.2.2.1 q.2.2.2} := by
    have hcl : ∀ g : ℝ × ℂ × ℝ × ℝ → ℂ, Continuous g → IsClosed {q | g q ∈ frontier K} :=
      fun g hg => isClosed_frontier.preimage hg
    simp only [IsRhombus, Set.ofPred_and]
    refine (hcl _ ?_).inter ((hcl _ ?_).inter ((hcl _ ?_).inter (hcl _ ?_))) <;> fun_prop
  have hfK : ∀ θ, f θ ∈ K ×ˢ Icc δ D ×ˢ Icc δ D := fun θ =>
    ⟨(hR θ).center_mem hK.convex hc.isClosed,
      ⟨hle _ (he θ) _ _ _ (hS θ) (hT θ) (hR θ), (hR θ).le_diam hc (he θ) (hS θ).le⟩,
      ⟨hle _ (by simp [he θ]) _ _ _ (hT θ) (hS θ) (hR θ).rotate,
        (hR θ).rotate.le_diam hc (by simp [he θ]) (hT θ).le⟩⟩
  have huniq : ∀ θ q, q ∈ K ×ˢ Icc δ D ×ˢ Icc δ D → IsRhombus K (e θ) q.1 q.2.1 q.2.2 →
      q = f θ := by
    rintro θ ⟨m, s, t⟩ ⟨-, hsI, htI⟩ hP
    obtain ⟨h₁, h₂, h₃⟩ := rhombus_eq_of_strictConvex hK hc.isClosed (e θ) (he0 θ)
      (hδ.trans_le hsI.1) (hδ.trans_le htI.1) (hS θ) (hT θ) hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
      (hR θ).1 (hR θ).2.1 (hR θ).2.2.1 (hR θ).2.2.2
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  have hf : Continuous f := continuous_of_unique_of_isClosed
    (hc.prod (isCompact_Icc.prod isCompact_Icc)) (P := fun θ q => IsRhombus K (e θ) q.1 q.2.1 q.2.2)
    hP hfK (fun θ => hR θ) huniq
  -- The rhombus for `π / 2` is the rhombus for `0` with the two diagonals interchanged.
  have he2 : e (Real.pi / 2) = I * e 0 := by
    simp only [e]; push_cast; rw [Complex.exp_pi_div_two_mul_I]; simp
  have h0 := huniq (Real.pi / 2) (M 0, T 0, S 0) ⟨(hfK 0).1, (hfK 0).2.2, (hfK 0).2.1⟩
    (he2 ▸ (hR 0).rotate)
  simp only [f, Prod.mk.injEq] at h0
  have hg : Continuous fun θ => S θ - T θ := hf.snd.fst.sub hf.snd.snd
  obtain ⟨θ, -, hz⟩ := exists_zero_of_shift_eq_neg hg (a := 0) (c := Real.pi / 2) (by positivity)
    (by rw [zero_add, ← h0.2.1, ← h0.2.2]; ring)
  have hST : T θ = S θ := by linarith
  refine ⟨M θ + S θ * e θ, M θ + T θ * (I * e θ), M θ - S θ * e θ, M θ - T θ * (I * e θ),
    ⟨M θ, S θ * e θ, mul_ne_zero (ofReal_ne_zero.2 (hS θ).ne') (he0 θ), rfl,
      by rw [hST]; ring, rfl, by rw [hST]; ring⟩,
    (hR θ).1, (hR θ).2.2.1, (hR θ).2.1, (hR θ).2.2.2⟩

end InscribedSquare
