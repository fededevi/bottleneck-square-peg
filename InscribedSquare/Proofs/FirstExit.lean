import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The first exit of a path from an open set

These two lemmas replace the Jordan curve theorem in the crossing step of some hand proofs. A
path that starts in an open set and ends outside it has a first parameter outside the set. At
that parameter the path is on the frontier of the set. If the set is given by strict
inequalities, the frontier point makes one inequality an equality.

* `exists_first_exit`: the general form, for an open set `U` of a topological space.
* `exists_first_zero_of_two`: the form for the set where two real functions are positive.


-/

open Set

namespace InscribedSquare

/-- **First exit.** Let `γ` be continuous on `[a, b]`, with `γ a` in the open set `U` and `γ b`
not in `U`. Then there is a first parameter `t ∈ (a, b]` with `γ t` on the frontier of `U`.
For each `s ∈ [a, t)`, `γ s` is in `U`. -/
theorem exists_first_exit {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∈ U)
    (hb : γ b ∉ U) :
    ∃ t ∈ Ioc a b, γ t ∈ frontier U ∧ ∀ s ∈ Ico a t, γ s ∈ U := by
  -- `t` is the smallest parameter outside `U`.
  set T := Icc a b ∩ γ ⁻¹' Uᶜ
  have hbdd : BddBelow T := ⟨a, fun x hx => hx.1.1⟩
  have htT := (hγ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl).csInf_mem
    ⟨b, ⟨hab, le_rfl⟩, hb⟩ hbdd
  set t := sInf T
  have hat : a < t := lt_of_le_of_ne htT.1.1 fun h => htT.2 (h ▸ ha)
  have hbefore : ∀ s ∈ Ico a t, γ s ∈ U := fun s hs => by
    by_contra h
    exact (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans htT.1.2⟩, h⟩).not_gt hs.2
  refine ⟨t, ⟨hat, htT.1.2⟩, ⟨?_, by rw [hU.interior_eq]; exact htT.2⟩, hbefore⟩
  -- `γ t` is a limit of the points `γ s` with `s ∈ [a, t)`, which are in `U`.
  have hc : ContinuousWithinAt γ (Ico a t) t :=
    (hγ t htT.1).mono fun s hs => ⟨hs.1, hs.2.le.trans htT.1.2⟩
  exact closure_mono (image_subset_iff.2 hbefore)
    (hc.mem_closure_image (by rw [closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩))

/-- **First zero of two functions.** Let `φ` and `ψ` be continuous on `[a, b]`. Let both be
positive at `a`, and let one of them be `≤ 0` at `b`. Then there is a first parameter
`t ∈ (a, b]` where one of them is zero. At `t` the other one is `≥ 0`. For each `s ∈ [a, t)`,
both are positive. -/
theorem exists_first_zero_of_two {φ ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hψ : ContinuousOn ψ (Icc a b))
    (ha : 0 < φ a ∧ 0 < ψ a) (hb : φ b ≤ 0 ∨ ψ b ≤ 0) :
    ∃ t ∈ Ioc a b, ((φ t = 0 ∧ 0 ≤ ψ t) ∨ (ψ t = 0 ∧ 0 ≤ φ t)) ∧
      ∀ s ∈ Ico a t, 0 < φ s ∧ 0 < ψ s := by
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  obtain ⟨t, ht, hfr, hbefore⟩ := exists_first_exit hU hab (hφ.prodMk hψ) ha
    (by rintro ⟨h1, h2⟩; rcases hb with h | h <;> linarith)
  refine ⟨t, ht, ?_, hbefore⟩
  -- The closure of the open quadrant is in the closed quadrant.
  obtain ⟨h1, h2⟩ : 0 ≤ φ t ∧ 0 ≤ ψ t := closure_minimal (t := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2})
    (fun p hp => ⟨hp.1.le, hp.2.le⟩) ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)) hfr.1
  have hn : ¬(0 < φ t ∧ 0 < ψ t) := by have := hfr.2; rwa [hU.interior_eq] at this
  rcases not_and_or.1 hn with h | h
  · exact Or.inl ⟨le_antisymm (not_lt.1 h) h1, h2⟩
  · exact Or.inr ⟨le_antisymm (not_lt.1 h) h2, h1⟩

end InscribedSquare
