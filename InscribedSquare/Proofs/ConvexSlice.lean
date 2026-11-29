import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Strict
import Mathlib.Topology.Order.Compact
import InscribedSquare.Definitions.ConvexSlice
import InscribedSquare.Proofs.IntermediateValue

/-!
# The horizontal chords of a compact convex set

Let `K` be a compact convex set of the plane `ℂ` that is not empty. Let `c` and `d` be the lowest
and the highest value of the imaginary part on `K`. For each height `y` in `[c, d]`, the
horizontal line at the height `y` cuts `K` in a chord. This file proves these facts.

- The slice of `K` at the height `y` is the interval `[L y, R y]`. The end points `L y + y i` and
  `R y + y i` are in `K`, and also in the frontier of `K`.
- The right end `R` is concave and the left end `L` is convex on `[c, d]`.
- `R` and `L` are continuous on `[c, d]`, also at the two end points, where the chord can be one
  point. The proof: the compactness of `K` gives that `R` is upper semicontinuous, and the
  concavity of `R` gives that `R` is lower semicontinuous on the closed interval.
- The median, which is the midpoint `(L y + R y) / 2` of the chord, is continuous and has its
  values between the lowest and the highest real part on `K`.
- The vertical chords of `K` are the horizontal chords of the reflection of `K` in the diagonal.
  Thus the median of the horizontal chords and the median of the vertical chords cross.
- If `K` is strictly convex, then each chord at a height in the open interval `(c, d)` has a
  positive length.

This is the median step of the proof of Emch.
-/

open Complex Set Filter Topology

namespace InscribedSquare

/-! ### Elementary facts -/

theorem swapAxes_involutive : Function.Involutive swapAxes := fun z => by
  apply Complex.ext <;> simp [swapAxes]

theorem continuous_swapAxes : Continuous swapAxes := by
  unfold swapAxes; fun_prop

theorem isLinearMap_swapAxes : IsLinearMap ℝ swapAxes :=
  ⟨fun z w => by apply Complex.ext <;> simp [swapAxes],
    fun r z => by apply Complex.ext <;> simp [swapAxes]⟩

/-- A convex combination of two points `x₁ + y₁ i` and `x₂ + y₂ i`, in coordinates. -/
theorem smul_add_smul_coords (s t x₁ y₁ x₂ y₂ : ℝ) :
    s • ((x₁ : ℂ) + y₁ * I) + t • ((x₂ : ℂ) + y₂ * I) =
      ((s * x₁ + t * x₂ : ℝ) : ℂ) + ((s * y₁ + t * y₂ : ℝ) : ℂ) * I := by
  simp only [Complex.real_smul]; push_cast; ring

/-- The values of the imaginary part on a compact convex set that is not empty are exactly the
closed interval between the minimum and the maximum. -/
theorem im_image_eq_Icc {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) :
    im '' K = Icc (sInf (im '' K)) (sSup (im '' K)) := by
  have h1 := hK.image continuous_im
  refine Subset.antisymm (fun y hy => ⟨csInf_le h1.bddBelow hy, le_csSup h1.bddAbove hy⟩) ?_
  exact (hKc.is_linear_image imLm.isLinear).ordConnected.out (h1.sInf_mem (hne.image im))
    (h1.sSup_mem (hne.image im))

/-- Each horizontal slice of a compact set is in the interval between the minimum and the maximum
of the real part. -/
theorem horizontalSlice_subset {K : Set ℂ} (hK : IsCompact K) (y : ℝ) :
    horizontalSlice K y ⊆ Icc (sInf (re '' K)) (sSup (re '' K)) := fun x hx =>
  ⟨csInf_le (hK.image continuous_re).bddBelow ⟨_, hx, by simp⟩,
    le_csSup (hK.image continuous_re).bddAbove ⟨_, hx, by simp⟩⟩

theorem bddAbove_horizontalSlice {K : Set ℂ} (hK : IsCompact K) (y : ℝ) :
    BddAbove (horizontalSlice K y) :=
  bddAbove_Icc.mono (horizontalSlice_subset hK y)

theorem bddBelow_horizontalSlice {K : Set ℂ} (hK : IsCompact K) (y : ℝ) :
    BddBelow (horizontalSlice K y) :=
  bddBelow_Icc.mono (horizontalSlice_subset hK y)

theorem isClosed_horizontalSlice {K : Set ℂ} (hK : IsClosed K) (y : ℝ) :
    IsClosed (horizontalSlice K y) :=
  hK.preimage (continuous_ofReal.add continuous_const)

/-- The horizontal slice of a compact convex set at each height in `[c, d]` is not empty. -/
theorem horizontalSlice_nonempty {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {y : ℝ} (hy : y ∈ Icc (sInf (im '' K)) (sSup (im '' K))) :
    (horizontalSlice K y).Nonempty := by
  rw [← im_image_eq_Icc hK hKc hne] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z.re, by simpa [horizontalSlice, re_add_im] using hz⟩

theorem le_sliceRight {K : Set ℂ} (hK : IsCompact K) {y x : ℝ}
    (hx : x ∈ horizontalSlice K y) : x ≤ sliceRight K y :=
  le_csSup (bddAbove_horizontalSlice hK y) hx

theorem sliceLeft_le {K : Set ℂ} (hK : IsCompact K) {y x : ℝ}
    (hx : x ∈ horizontalSlice K y) : sliceLeft K y ≤ x :=
  csInf_le (bddBelow_horizontalSlice hK y) hx

/-- The right end of the chord is a point of `K`. -/
theorem sliceRight_mem {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty)
    {y : ℝ} (hy : y ∈ Icc (sInf (im '' K)) (sSup (im '' K))) :
    sliceRight K y ∈ horizontalSlice K y :=
  (isClosed_horizontalSlice hK.isClosed y).csSup_mem (horizontalSlice_nonempty hK hKc hne hy)
    (bddAbove_horizontalSlice hK y)

/-- The left end of the chord is a point of `K`. -/
theorem sliceLeft_mem {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty)
    {y : ℝ} (hy : y ∈ Icc (sInf (im '' K)) (sSup (im '' K))) :
    sliceLeft K y ∈ horizontalSlice K y :=
  (isClosed_horizontalSlice hK.isClosed y).csInf_mem (horizontalSlice_nonempty hK hKc hne hy)
    (bddBelow_horizontalSlice hK y)

/-- The left end of the chord is not to the right of the right end. -/
theorem sliceLeft_le_sliceRight {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {y : ℝ} (hy : y ∈ Icc (sInf (im '' K)) (sSup (im '' K))) :
    sliceLeft K y ≤ sliceRight K y :=
  le_sliceRight hK (sliceLeft_mem hK hKc hne hy)

/-! ### Concavity of the right end and convexity of the left end -/

/-- The right end of the horizontal chord is a concave function of the height. -/
theorem concaveOn_sliceRight {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) :
    ConcaveOn ℝ (Icc (sInf (im '' K)) (sSup (im '' K))) (sliceRight K) := by
  refine ⟨convex_Icc _ _, fun y₁ h₁ y₂ h₂ s t hs ht hst => le_sliceRight hK ?_⟩
  have h := hKc (sliceRight_mem hK hKc hne h₁) (sliceRight_mem hK hKc hne h₂) hs ht hst
  rw [smul_add_smul_coords] at h
  simpa [horizontalSlice] using h

/-- The left end of the horizontal chord is a convex function of the height. -/
theorem convexOn_sliceLeft {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) :
    ConvexOn ℝ (Icc (sInf (im '' K)) (sSup (im '' K))) (sliceLeft K) := by
  refine ⟨convex_Icc _ _, fun y₁ h₁ y₂ h₂ s t hs ht hst => sliceLeft_le hK ?_⟩
  have h := hKc (sliceLeft_mem hK hKc hne h₁) (sliceLeft_mem hK hKc hne h₂) hs ht hst
  rw [smul_add_smul_coords] at h
  simpa [horizontalSlice] using h

/-! ### Continuity -/

/-- A concave function is lower semicontinuous at `y₀` along the segment from `y₀` to a point
`e` of its domain. -/
theorem eventually_lt_of_concaveOn_uIcc {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f)
    {y₀ e a : ℝ} (hy₀ : y₀ ∈ s) (he : e ∈ s) (ha : a < f y₀) :
    ∀ᶠ y in 𝓝[uIcc y₀ e] y₀, a < f y := by
  rcases eq_or_ne e y₀ with rfl | hne
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rwa [show y = e by simpa using hy]
  have hev : ∀ᶠ y in 𝓝 y₀, a < f y₀ + (y - y₀) / (e - y₀) * (f e - f y₀) :=
    (by fun_prop : Continuous fun y => f y₀ + (y - y₀) / (e - y₀) * (f e - f y₀)).continuousAt
      |>.eventually (lt_mem_nhds (by simpa using ha))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hyI
  rw [← segment_eq_uIcc] at hyI
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hyI
  have h := hf.2 hy₀ he hα hβ hαβ
  have hαβ' : α • y₀ + β • e - y₀ = β * (e - y₀) := by
    simp only [smul_eq_mul]; linear_combination y₀ * hαβ
  rw [hαβ', mul_div_cancel_right₀ _ (sub_ne_zero.2 hne)] at hy
  simp only [smul_eq_mul] at h ⊢
  obtain rfl : α = 1 - β := by linarith
  linarith

/-- A concave function on a closed interval is lower semicontinuous within the interval, also at
the end points. -/
theorem eventually_lt_of_concaveOn_Icc {c d : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc c d) f)
    {y₀ a : ℝ} (hy₀ : y₀ ∈ Icc c d) (ha : a < f y₀) :
    ∀ᶠ y in 𝓝[Icc c d] y₀, a < f y := by
  have hsub : Icc c d ⊆ uIcc y₀ c ∪ uIcc y₀ d := fun y hy => (le_total y y₀).imp
    (fun h => mem_uIcc.2 (.inr ⟨hy.1, h⟩)) (fun h => mem_uIcc.2 (.inl ⟨h, hy.2⟩))
  refine nhdsWithin_mono _ hsub ?_
  rw [nhdsWithin_union]
  exact eventually_sup.2
    ⟨eventually_lt_of_concaveOn_uIcc hf hy₀ (left_mem_Icc.2 (hy₀.1.trans hy₀.2)) ha,
      eventually_lt_of_concaveOn_uIcc hf hy₀ (right_mem_Icc.2 (hy₀.1.trans hy₀.2)) ha⟩

/-- Let `φ` be continuous, and let `f y` be the largest value of `φ` on the points of the
compact set `K` at the height `y`. If `f` is concave on `[c, d]`, then `f` is continuous on
`[c, d]`. The compactness of `K` gives the upper semicontinuity, and the concavity gives the lower
semicontinuity. -/
theorem continuousOn_of_concaveOn_of_isGreatest {K : Set ℂ} (hK : IsCompact K) {φ : ℂ → ℝ}
    (hφ : Continuous φ) {c d : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc c d) f)
    (hmem : ∀ y ∈ Icc c d, ∃ z ∈ K, z.im = y ∧ φ z = f y)
    (hmax : ∀ z ∈ K, z.im ∈ Icc c d → φ z ≤ f z.im) :
    ContinuousOn f (Icc c d) := fun y₀ hy₀ =>
  tendsto_order.2 ⟨fun _ ha => eventually_lt_of_concaveOn_Icc hf hy₀ ha, fun b hb => by
    have hT : IsClosed (im '' (K ∩ {z | b ≤ φ z})) :=
      ((hK.inter_right (isClosed_le continuous_const hφ)).image continuous_im).isClosed
    have hy₀T : y₀ ∉ im '' (K ∩ {z | b ≤ φ z}) := by
      rintro ⟨z, ⟨hzK, hzb : b ≤ φ z⟩, rfl⟩; linarith [hmax z hzK hy₀]
    filter_upwards [nhdsWithin_le_nhds (hT.isOpen_compl.mem_nhds hy₀T), self_mem_nhdsWithin]
      with y hyT hy
    obtain ⟨z, hz, rfl, hfz⟩ := hmem y hy
    exact lt_of_not_ge fun h => hyT ⟨z, ⟨hz, show b ≤ φ z by rwa [hfz]⟩, rfl⟩⟩

/-- **The right end of the horizontal chord is continuous**, on the closed interval `[c, d]`
between the lowest and the highest point of `K`. -/
theorem continuousOn_sliceRight {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) :
    ContinuousOn (sliceRight K) (Icc (sInf (im '' K)) (sSup (im '' K))) :=
  continuousOn_of_concaveOn_of_isGreatest hK continuous_re (concaveOn_sliceRight hK hKc hne)
    (fun y hy => ⟨_, sliceRight_mem hK hKc hne hy, by simp, by simp⟩)
    (fun z hz _ => le_sliceRight hK (by simpa [horizontalSlice] using hz))

/-- **The left end of the horizontal chord is continuous**, on the closed interval `[c, d]`
between the lowest and the highest point of `K`. -/
theorem continuousOn_sliceLeft {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) :
    ContinuousOn (sliceLeft K) (Icc (sInf (im '' K)) (sSup (im '' K))) := by
  have h := continuousOn_of_concaveOn_of_isGreatest hK continuous_re.neg
    (convexOn_sliceLeft hK hKc hne).neg
    (fun y hy => ⟨_, sliceLeft_mem hK hKc hne hy, by simp, by simp⟩)
    (fun z hz _ => neg_le_neg (sliceLeft_le hK (by simpa [horizontalSlice] using hz)))
  exact h.neg.congr fun y _ => by simp

/-- **The median of the horizontal chords is continuous** on `[c, d]`, and its values are between
the lowest and the highest real part on `K`. These are the hypotheses on `g` in
`exists_graphs_cross`. -/
theorem continuousOn_sliceMid {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) :
    ContinuousOn (sliceMid K) (Icc (sInf (im '' K)) (sSup (im '' K))) :=
  ((continuousOn_sliceLeft hK hKc hne).add (continuousOn_sliceRight hK hKc hne)).div_const 2

/-- The median of the horizontal chords maps `[c, d]` to `[a, b]`, where `a` and `b` are the
lowest and the highest real part on `K`. -/
theorem mapsTo_sliceMid {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) :
    MapsTo (sliceMid K) (Icc (sInf (im '' K)) (sSup (im '' K)))
      (Icc (sInf (re '' K)) (sSup (re '' K))) := by
  intro y hy
  have hL := horizontalSlice_subset hK y (sliceLeft_mem hK hKc hne hy)
  have hR := horizontalSlice_subset hK y (sliceRight_mem hK hKc hne hy)
  exact ⟨by unfold sliceMid; linarith [hL.1, hR.1], by unfold sliceMid; linarith [hL.2, hR.2]⟩

/-! ### Vertical chords -/

theorem image_swapAxes_eq_preimage (K : Set ℂ) : swapAxes '' K = swapAxes ⁻¹' K :=
  congrFun (image_eq_preimage_of_inverse swapAxes_involutive swapAxes_involutive) K

theorem im_image_swapAxes (K : Set ℂ) : im '' (swapAxes '' K) = re '' K := by
  rw [image_image]; congr 1; ext z; simp [swapAxes]

theorem re_image_swapAxes (K : Set ℂ) : re '' (swapAxes '' K) = im '' K := by
  rw [image_image]; congr 1; ext z; simp [swapAxes]

/-- **The two medians of a compact convex set cross.** Let `g` be the median of the horizontal
chords and `h` the median of the vertical chords. Some `x` in `[a, b]` has `g (h x) = x`. Thus the
point `x + h(x) i` is the midpoint of its horizontal chord and of its vertical chord. -/
theorem exists_sliceMid_cross {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) :
    ∃ x ∈ Icc (sInf (re '' K)) (sSup (re '' K)),
      sliceMid K (sliceMid (swapAxes '' K) x) = x := by
  have hK' : IsCompact (swapAxes '' K) := hK.image continuous_swapAxes
  have hKc' : Convex ℝ (swapAxes '' K) := hKc.is_linear_image isLinearMap_swapAxes
  have hh := continuousOn_sliceMid hK' hKc' (hne.image _)
  have hhm := mapsTo_sliceMid hK' hKc' (hne.image _)
  rw [im_image_swapAxes, re_image_swapAxes] at *
  have hab := csInf_le_csSup (hne.image re) (hK.image continuous_re).bddBelow
    (hK.image continuous_re).bddAbove
  exact exists_graphs_cross hab (continuousOn_sliceMid hK hKc hne) hh
    (mapsTo_sliceMid hK hKc hne) hhm

/-! ### The end points are on the frontier -/

/-- A point `x + y i` of the interior of `K` is strictly inside the horizontal chord at the
height `y`. -/
theorem mem_Ioo_of_mem_interior {K : Set ℂ} (hK : IsCompact K) {x y : ℝ}
    (hx : (x : ℂ) + y * I ∈ interior K) : x ∈ Ioo (sliceLeft K y) (sliceRight K y) := by
  have hev : ∀ᶠ x' in 𝓝 x, x' ∈ horizontalSlice K y :=
    mem_of_superset ((isOpen_interior.preimage (f := fun x' : ℝ => (x' : ℂ) + y * I)
      (by fun_prop)).mem_nhds hx) fun _ h => interior_subset (s := K) h
  obtain ⟨a, ha, hxa⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi x))).exists
  obtain ⟨b, hb, hbx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Iio x))).exists
  exact ⟨(sliceLeft_le hK hb).trans_lt hbx, hxa.trans_le (le_sliceRight hK ha)⟩

/-- The right end of each chord is a point of the frontier of `K`. -/
theorem sliceRight_mem_frontier {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {y : ℝ} (hy : y ∈ Icc (sInf (im '' K)) (sSup (im '' K))) :
    (sliceRight K y : ℂ) + y * I ∈ frontier K :=
  ⟨subset_closure (sliceRight_mem hK hKc hne hy),
    fun h => lt_irrefl _ (mem_Ioo_of_mem_interior hK h).2⟩

/-- The left end of each chord is a point of the frontier of `K`. -/
theorem sliceLeft_mem_frontier {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {y : ℝ} (hy : y ∈ Icc (sInf (im '' K)) (sSup (im '' K))) :
    (sliceLeft K y : ℂ) + y * I ∈ frontier K :=
  ⟨subset_closure (sliceLeft_mem hK hKc hne hy),
    fun h => lt_irrefl _ (mem_Ioo_of_mem_interior hK h).1⟩

/-- For a strictly convex set, each chord at a height strictly between the lowest and the highest
point of `K` has a positive length. -/
theorem sliceLeft_lt_sliceRight {K : Set ℂ} (hK : IsCompact K) (hKc : StrictConvex ℝ K)
    (hne : K.Nonempty) {y : ℝ} (hy : y ∈ Ioo (sInf (im '' K)) (sSup (im '' K))) :
    sliceLeft K y < sliceRight K y := by
  set c := sInf (im '' K)
  set d := sSup (im '' K)
  have hIcc := im_image_eq_Icc hK hKc.convex hne
  obtain ⟨p, hp, hpc⟩ : c ∈ im '' K := hIcc ▸ left_mem_Icc.2 (hy.1.trans hy.2).le
  obtain ⟨q, hq, hqd⟩ : d ∈ im '' K := hIcc ▸ right_mem_Icc.2 (hy.1.trans hy.2).le
  have hcd : 0 < d - c := by linarith [hy.1, hy.2]
  have hint := hKc hp hq (fun h => by rw [h] at hpc; linarith [hy.1, hy.2])
    (div_pos (by linarith [hy.2]) hcd : 0 < (d - y) / (d - c))
    (div_pos (by linarith [hy.1]) hcd : 0 < (y - c) / (d - c)) (by field_simp; ring)
  rw [← re_add_im p, ← re_add_im q, smul_add_smul_coords, hpc, hqd,
    show (d - y) / (d - c) * c + (y - c) / (d - c) * d = y by field_simp; ring] at hint
  exact (mem_Ioo_of_mem_interior hK hint).1.trans (mem_Ioo_of_mem_interior hK hint).2

end InscribedSquare
