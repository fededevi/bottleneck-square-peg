import InscribedSquare.Definitions.Polygons
import InscribedSquare.Proofs.FirstExit

/-!
# A square at the closed end of a band

This is the band-end lemma (the lemma in `NOTE.md`),
with the side bound of Lemma 5' in `NOTE.md`. The walls are
graphs, so the proof needs no Jordan curve theorem.

The bottom wall is a segment of the real axis. The top wall is the graph `y = w(x)`. The end arc
is the graph `x = h(y)`. The square `Σ(u)` has the side `w(u)`, the bottom side from `u` to
`u + w(u)` on the bottom wall, and the vertex `u + w(u) i` on the top wall. Its free vertex is
`V₃(u) = u + w(u) + w(u) i`. The first parameter where `V₃` leaves the band puts `V₃` on the
top wall or on the end arc (`exists_first_zero_of_two`). The backward chain of Lemma 5' gives the
side bound.
-/

open Complex Set

namespace InscribedSquare

/-- The axis-parallel square with the bottom side from `u` to `u + w`. -/
private theorem isSquare_axis_bottom {u w : ℝ} (hw : w ≠ 0) :
    IsSquare u ↑(u + w) (↑(u + w) + w * I) (u + w * I) := by
  refine ⟨u + w / 2 + w / 2 * I, -(w / 2) * (1 + I), ?_, ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero (by norm_cast; simpa using hw) fun h0 => ?_
    simpa using congrArg Complex.im h0
  all_goals apply Complex.ext <;> simp <;> ring

/-- **The band-end lemma.** The bottom wall is the segment `[u₀, β]` of the real axis. The top
wall is the graph `y = w(x)` over `[u₀, β]`, with `w` continuous there. The end arc is the graph
`x = h(y)` over the heights `w([u₀, u₁])`, with `h` continuous there. For `u ∈ [u₀, u₁]` let
`w(u) > 0` and `u + w(u) ≤ β`. The free vertex `V₃(u) = u + w(u) + w(u) i` is inside the band
when it is below the top wall, `w(u) < w(u + w(u))`, and on the left of the end arc,
`u + w(u) < h(w(u))`. Let `V₃(u₀)` be inside and `V₃(u₁)` not inside.

Then there is a `u ∈ (u₀, u₁]` such that the axis-parallel square with the vertices `u`,
`u + w(u)`, `u + w(u) + w(u) i` and `u + w(u) i` has its four vertices in `S`. Its side is
`w(u)`. `V₃(v)` is inside for each `v ∈ [u₀, u)`.

**The side bound.** If `ν ≤ w(x)` for each `x ∈ (u₀, u₁]` with `x ≤ u₀ + w(u₀)`, then
`ν ≤ w(u)`. This needs no monotonicity of `w`. Two cases:

* If `w` is monotone on `[a, u₁]` for an `a ≤ u₀`, take `ν = w(a)`: the side is `≥ w(a)`.
* If the vertical chords of the band over `(u₀, u₀ + w(u₀)]` are admissible, take for `ν` the
  neck width: the side of each admissible chord is `≥ ν` (Lemma 0 for chords). -/
theorem exists_square_band_end {S : Set ℂ} {w h : ℝ → ℝ} {β u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    (hw : ContinuousOn w (Icc u₀ β)) (hh : ContinuousOn h (w '' Icc u₀ u₁))
    (hpos : ∀ u ∈ Icc u₀ u₁, 0 < w u) (hfit : ∀ u ∈ Icc u₀ u₁, u + w u ≤ β)
    (hbot : ∀ x ∈ Icc u₀ β, (x : ℂ) ∈ S) (htop : ∀ x ∈ Icc u₀ β, (x : ℂ) + w x * I ∈ S)
    (hend : ∀ y ∈ w '' Icc u₀ u₁, (h y : ℂ) + y * I ∈ S)
    (hin : w u₀ < w (u₀ + w u₀) ∧ u₀ + w u₀ < h (w u₀))
    (hout : w (u₁ + w u₁) ≤ w u₁ ∨ h (w u₁) ≤ u₁ + w u₁) :
    ∃ u ∈ Ioc u₀ u₁,
      (IsSquare u ↑(u + w u) (↑(u + w u) + w u * I) (u + w u * I) ∧
        (u : ℂ) ∈ S ∧ (↑(u + w u) : ℂ) ∈ S ∧ ↑(u + w u) + w u * I ∈ S ∧ u + w u * I ∈ S) ∧
      (∀ v ∈ Ico u₀ u, w v < w (v + w v) ∧ v + w v < h (w v)) ∧
      ∀ ν : ℝ, (∀ x ∈ Ioc u₀ u₁, x ≤ u₀ + w u₀ → ν ≤ w x) → ν ≤ w u := by
  have h1 := hfit u₁ ⟨hu, le_rfl⟩
  have hsub : Icc u₀ u₁ ⊆ Icc u₀ β :=
    Icc_subset_Icc_right (by linarith [hpos u₁ ⟨hu, le_rfl⟩])
  have hw' := hw.mono hsub
  have hg : ContinuousOn (fun u => u + w u) (Icc u₀ u₁) := continuousOn_id.add hw'
  have hmaps : MapsTo (fun u => u + w u) (Icc u₀ u₁) (Icc u₀ β) := fun u hu' =>
    ⟨by linarith [hu'.1, hpos u hu'], hfit u hu'⟩
  -- The first parameter `u` where `V₃` leaves the band.
  obtain ⟨u, hu', hzero, hbefore⟩ := exists_first_zero_of_two (φ := fun u => w (u + w u) - w u)
    (ψ := fun u => h (w u) - (u + w u)) hu ((hw.comp hg hmaps).sub hw')
    ((hh.comp hw' (mapsTo_image w _)).sub hg) ⟨sub_pos.2 hin.1, sub_pos.2 hin.2⟩
    (by rcases hout with h1 | h1 <;> [left; right] <;> linarith)
  have huI : u ∈ Icc u₀ u₁ := ⟨hu'.1.le, hu'.2⟩
  have hw0 := hpos u huI
  have hin' : ∀ v ∈ Ico u₀ u, w v < w (v + w v) ∧ v + w v < h (w v) := fun v hv =>
    ⟨sub_pos.1 (hbefore v hv).1, sub_pos.1 (hbefore v hv).2⟩
  refine ⟨u, hu', ⟨isSquare_axis_bottom hw0.ne', hbot u (hsub huI),
    by exact_mod_cast hbot _ (hmaps huI), ?_, htop u (hsub huI)⟩, hin', ?_⟩
  · rcases hzero with ⟨h1, -⟩ | ⟨h1, -⟩
    · simpa [show w (u + w u) = w u by linarith] using htop _ (hmaps huI)
    · simpa [show h (w u) = u + w u by linarith] using hend _ (mem_image_of_mem w huI)
  -- The backward chain. `m > 0` is the smallest width on `[u₀, u₁]`.
  intro ν hν
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u₀, le_rfl, hu⟩ hw'
  have hm := hpos x₀ hx₀
  -- Each `x ∈ (u₀, u]` with `x ≤ u₀ + n m` has `ν ≤ w x`: if `x > u₀ + w(u₀)`, then
  -- `x = y + w(y)` for some `y ∈ (u₀, x - m]`, and `w(y) < w(x)` because `V₃(y)` is inside.
  have key : ∀ n : ℕ, ∀ x ∈ Ioc u₀ u, x ≤ u₀ + n * w x₀ → ν ≤ w x := by
    intro n
    induction n with
    | zero => intro x hx hxn; simp at hxn; linarith [hx.1]
    | succ n ih =>
      intro x hx hxn
      have hxI : x ∈ Icc u₀ u₁ := ⟨hx.1.le, hx.2.trans hu'.2⟩
      by_cases hx' : x ≤ u₀ + w u₀
      · exact hν x ⟨hx.1, hxI.2⟩ hx'
      obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hx.1.le
        (hg.mono (Icc_subset_Icc_right hxI.2)) ⟨(not_le.1 hx').le, by linarith [hpos x hxI]⟩
      have hyI : y ∈ Icc u₀ u₁ := ⟨hy.1, hy.2.trans hxI.2⟩
      simp only at hyx
      have hyx' : y < x := by linarith [hpos y hyI]
      have hy0 : u₀ < y := lt_of_le_of_ne hy.1 fun h0 => hx' (by rw [← hyx, ← h0])
      have hlt := (hin' y ⟨hy.1, hyx'.trans_le hx.2⟩).1
      rw [hyx] at hlt
      have hmy : w x₀ ≤ w y := hmin hyI
      have := ih y ⟨hy0, hyx'.le.trans hx.2⟩
        (by push_cast at hxn; linarith [add_one_mul (n : ℝ) (w x₀)])
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((u - u₀) / w x₀)
  exact key n u ⟨hu'.1, le_rfl⟩ (by rw [div_le_iff₀ hm] at hn; linarith)

end InscribedSquare
