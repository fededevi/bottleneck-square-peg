import InscribedSquare.Definitions.Polygons
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A square between a straight wall and a unimodal graph

This is the sufficient direction of the straight-wall lemma (Lemma 2 of
`NOTE.md`). The wall is the horizontal line at the height `ν`. Below it
is the graph of a function `f` on `[a, b]` that increases on `[a, m]` and decreases on `[m, b]`.
The chord from `(a, f a)` to `(b, f b)` is horizontal, and its length is at least its distance
`ν - f a` to the wall. Then an axis-parallel square stands on a horizontal chord of the graph,
and its top side is on the wall. Its side is at least `ν - f m`.

The proof slides the left end `t` of a chord along `[a, m]`. The right end is
`t + (ν - f t)`, so the chord is as long as its distance to the wall. The intermediate value
theorem gives a `t` where the graph has the same height at the two ends.
-/

open Complex Set

namespace InscribedSquare

/-- The axis-parallel square with the bottom side from `t + c i` to `t + (ν - c) + c i`. -/
private theorem isSquare_axis {t c ν : ℝ} (h : c < ν) :
    IsSquare (t + c * I) (↑(t + (ν - c)) + c * I) (↑(t + (ν - c)) + ν * I) (t + ν * I) := by
  refine ⟨t + (ν - c) / 2 + (c + ν) / 2 * I, -((ν - c) / 2) * (1 + I), ?_, ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero (by norm_cast; linarith) fun h0 => ?_
    simpa using congrArg Complex.im h0
  all_goals apply Complex.ext <;> simp <;> ring

/-- **The straight-wall lemma, sufficient direction.** Let `f` be continuous on `[a, b]`,
monotone on `[a, m]` and antitone on `[m, b]`, with `f m < ν`. Let the chord at the height
`f a = f b` have a length `b - a` of at least `ν - f a`. Then there are `t` and `S` in `[a, b]`
such that the two points of the graph above `t` and `t + S` and the two points `t + ν i`,
`t + S + ν i` of the line at the height `ν` are the vertices of a square of side
`S = ν - f t ≥ ν - f m`. -/
theorem exists_square_straight_wall {f : ℝ → ℝ} {a m b ν : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hinc : MonotoneOn f (Icc a m))
    (hdec : AntitoneOn f (Icc m b)) (hν : f m < ν) (hab : f a = f b)
    (hchord : ν - f a ≤ b - a) :
    ∃ t ∈ Icc a b, ∃ S, t + S ∈ Icc a b ∧ ν - f m ≤ S ∧ S = ν - f t ∧
      IsSquare (t + f t * I) (↑(t + S) + f (t + S) * I) (↑(t + S) + ν * I) (t + ν * I) := by
  -- On `[a, b]` the graph is between `f a` and `f m`.
  have hbnd : ∀ x ∈ Icc a b, f a ≤ f x ∧ f x ≤ f m := fun x hx => by
    rcases le_total x m with h | h
    · exact ⟨hinc ⟨le_rfl, ham⟩ ⟨hx.1, h⟩ hx.1, hinc ⟨hx.1, h⟩ ⟨ham, le_rfl⟩ h⟩
    · exact ⟨hab ▸ hdec ⟨h, hx.2⟩ ⟨hmb, le_rfl⟩ hx.2, hdec ⟨le_rfl, hmb⟩ ⟨h, hx.2⟩ h⟩
  have hsub : Icc a m ⊆ Icc a b := Icc_subset_Icc_right hmb
  -- It suffices to find `t ∈ [a, m]` with `t + (ν - f t) ≤ b` and the same height there.
  suffices ∃ t ∈ Icc a m, t + (ν - f t) ≤ b ∧ f (t + (ν - f t)) = f t by
    obtain ⟨t, ht, hle, heq⟩ := this
    have hft := hbnd t (hsub ht)
    refine ⟨t, hsub ht, ν - f t, ⟨by linarith [ht.1], hle⟩, by linarith, rfl, ?_⟩
    rw [heq]
    exact isSquare_axis (by linarith)
  -- The right end of the chord, cut at `b`, stays in `[a, b]`.
  have hmaps : MapsTo (fun t => min (t + (ν - f t)) b) (Icc a m) (Icc a b) := fun t ht => by
    have := (hbnd t (hsub ht)).2
    exact ⟨le_min (by linarith [ht.1]) (ham.trans hmb), min_le_right _ _⟩
  have hcont : ContinuousOn (fun t => f (min (t + (ν - f t)) b) - f t) (Icc a m) := by
    have h1 : ContinuousOn (fun t => min (t + (ν - f t)) b) (Icc a m) :=
      continuous_min.comp_continuousOn
        ((continuousOn_id.add (continuousOn_const.sub (hf.mono hsub))).prodMk continuousOn_const)
    exact (hf.comp h1 hmaps).sub (hf.mono hsub)
  have hfam := (hbnd a ⟨le_rfl, ham.trans hmb⟩).2
  have hfa := hbnd (a + (ν - f a)) ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' ham hcont (show (0 : ℝ) ∈ Icc
      (f (min (m + (ν - f m)) b) - f m) (f (min (a + (ν - f a)) b) - f a) from
    ⟨by linarith [(hbnd _ (hmaps ⟨ham, le_rfl⟩)).2],
      by rw [min_eq_left (show a + (ν - f a) ≤ b by linarith)]; linarith [hfa.1]⟩)
  simp only at h0
  rcases le_total (t + (ν - f t)) b with hle | hlt
  · exact ⟨t, ht, hle, by rw [min_eq_left hle] at h0; linarith⟩
  -- Otherwise `f t = f a`, so `f` is constant on `[a, t]`, and `b - (ν - f a)` works.
  rw [min_eq_right hlt] at h0
  have hta : f t = f a := by linarith
  have hs : b - (ν - f a) ∈ Icc a m := ⟨by linarith, by linarith [ht.2]⟩
  have hc : f (b - (ν - f a)) = f a :=
    le_antisymm ((hinc hs ht (by linarith)).trans hta.le) (hinc ⟨le_rfl, ham⟩ hs hs.1)
  exact ⟨_, hs, by rw [hc]; linarith, by rw [hc, sub_add_cancel, hab]⟩

end InscribedSquare
