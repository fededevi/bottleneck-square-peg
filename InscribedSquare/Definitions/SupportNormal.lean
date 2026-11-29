import Mathlib.Analysis.Complex.Basic

/-!
# Support lines of a set in the plane

A vector `n` is a support normal of a set `K` at a point `m` if no point of `K` is on the side of
`n` of the line through `m` perpendicular to `n`. The real part of `(y - m) * conj n` is the inner
product of `y - m` and `n`.

A convex set has no corners if at each point of its frontier at most one unit vector is a
support normal. For a closed convex set with interior points, there is then exactly one. The
proof of Emch for convex curves needs this condition, and the general convex case follows by
approximation.
-/

open Complex

namespace InscribedSquare

/-- The vector `n` is a support normal of `K` at `m`: each point `y` of `K` has
`⟪y - m, n⟫ ≤ 0`, where the inner product is the real part of `(y - m) * conj n`. -/
def IsSupportNormal (K : Set ℂ) (m n : ℂ) : Prop :=
  ∀ y ∈ K, ((y - m) * (starRingEnd ℂ) n).re ≤ 0

/-- The set `K` has no corners: at each point of its frontier, at most one unit vector is a
support normal. -/
def HasUniqueSupportNormals (K : Set ℂ) : Prop :=
  ∀ m ∈ frontier K, ∀ n₁ n₂ : ℂ, ‖n₁‖ = 1 → ‖n₂‖ = 1 →
    IsSupportNormal K m n₁ → IsSupportNormal K m n₂ → n₁ = n₂

end InscribedSquare
