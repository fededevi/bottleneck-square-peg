import Mathlib.Topology.Maps.Proper.Basic

/-!
# A unique solution moves continuously

Step R of the proof of Emch: for each direction there is exactly one inscribed rhombus with its
diagonals in that direction and the perpendicular direction. Its center then depends continuously
on the direction. The reason is general: a condition that is closed in the pair (parameter, point),
with exactly one solution in a compact set for each parameter, has a continuous solution.
-/

namespace InscribedSquare

/-- Let `P t x` be a condition that is closed in the pair `(t, x)`. If for each `t` the point
`f t` of the compact set `K` satisfies `P t (f t)`, and it is the only point of `K` that does, then
`f` is continuous. -/
theorem continuous_of_unique_of_isClosed {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {P : T → X → Prop} (hP : IsClosed {q : T × X | P q.1 q.2})
    {f : T → X} (hfK : ∀ t, f t ∈ K) (hfP : ∀ t, P t (f t))
    (huniq : ∀ t x, x ∈ K → P t x → x = f t) : Continuous f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : T → K := fun t => ⟨f t, hfK t⟩
  have hgraph : g.graph = (Prod.map id Subtype.val) ⁻¹' {q : T × X | P q.1 q.2} := by
    ext ⟨t, x⟩
    exact ⟨fun h => h ▸ hfP t, fun h => Subtype.ext (huniq t x x.2 h).symm⟩
  have hg : Continuous g := continuous_of_isClosed_graph (by
    rw [hgraph]
    exact hP.preimage (continuous_id.prodMap continuous_subtype_val))
  exact continuous_subtype_val.comp hg

end InscribedSquare
