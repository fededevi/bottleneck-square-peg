import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Two consequences of the intermediate value theorem

The proofs of the inscribed square theorems use the intermediate value theorem in two forms.

- A continuous function with `f(a + c) = -f(a)` has a zero in `[a, a + c]`. The proof for curves
  with a half-turn symmetry uses it, and the proof of Emch for convex curves uses it for the
  difference of the two diagonals of a rotating rhombus.
- Two curves that are graphs, `x = g(y)` and `y = h(x)`, in a rectangle cross. The proof of Emch
  uses it for the two medians of a convex curve.
-/

namespace InscribedSquare

/-- A continuous function with `f(a + c) = -f(a)` for some `c ≥ 0` has a zero in `[a, a + c]`. -/
theorem exists_zero_of_shift_eq_neg {f : ℝ → ℝ} (hf : Continuous f) {a c : ℝ} (hc : 0 ≤ c)
    (h : f (a + c) = -f a) : ∃ θ ∈ Set.Icc a (a + c), f θ = 0 := by
  obtain ⟨θ, hθ, hz⟩ := intermediate_value_uIcc hf.continuousOn (show (0 : ℝ) ∈ Set.uIcc (f a)
    (f (a + c)) by rw [h, Set.mem_uIcc]; rcases le_total (f a) 0 with h0 | h0 <;> simp [h0])
  exact ⟨θ, by rwa [Set.uIcc_of_le (by linarith)] at hθ, hz⟩

/-- Two graphs in a rectangle cross. If `g` maps `[c, d]` to `[a, b]` and `h` maps `[a, b]` to
`[c, d]`, both continuous, then some `x` in `[a, b]` has `g (h x) = x`. The point `(x, h x)` is on
the graph `x = g(y)` and on the graph `y = h(x)`. -/
theorem exists_graphs_cross {a b c d : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc c d)) (hh : ContinuousOn h (Set.Icc a b))
    (hgm : Set.MapsTo g (Set.Icc c d) (Set.Icc a b))
    (hhm : Set.MapsTo h (Set.Icc a b) (Set.Icc c d)) :
    ∃ x ∈ Set.Icc a b, g (h x) = x := by
  have hcont : ContinuousOn (fun x => g (h x) - x) (Set.Icc a b) :=
    (hg.comp hh hhm).sub continuousOn_id
  have ha := hgm (hhm (Set.left_mem_Icc.2 hab))
  have hb := hgm (hhm (Set.right_mem_Icc.2 hab))
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' hab hcont
    (show (0 : ℝ) ∈ Set.Icc (g (h b) - b) (g (h a) - a) by
      constructor <;> linarith [ha.1, hb.2])
  exact ⟨x, hx, by simp only at hz; linarith⟩

end InscribedSquare
