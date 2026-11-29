import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Jordan curves

A Jordan curve is a subset of the plane that is homeomorphic to the circle. A smooth Jordan
curve has a smooth periodic parametrization with a derivative that is never zero.
-/

namespace InscribedSquare

/-- The set `S` is a Jordan curve: `S`, with the topology of the plane, is homeomorphic to the
unit circle. -/
def IsJordanCurve (S : Set ℂ) : Prop :=
  Nonempty (S ≃ₜ Circle)

/-- The set `S` is a smooth Jordan curve. A map `γ` with period 1 is infinitely differentiable,
is injective on `[0, 1)`, has a derivative that is never zero, and has the image `S`. -/
def IsSmoothJordanCurve (S : Set ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    (∀ t, deriv γ t ≠ 0) ∧ Set.range γ = S

/-- The map `φ` is a parametrization of a Jordan curve: it is continuous, has period 1 and is
injective on `[0, 1)`. Its image is the curve. Two curves are close as parametrized curves if
their parametrizations are close at each parameter `t`. -/
def IsJordanParam (φ : ℝ → ℂ) : Prop :=
  Continuous φ ∧ Function.Periodic φ 1 ∧ Set.InjOn φ (Set.Ico 0 1)

/-- The map `γ` is a smooth parametrization of a Jordan curve: it is infinitely differentiable,
has period 1, is injective on `[0, 1)`, and its derivative is never zero. -/
def IsSmoothJordanParam (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    ∀ t, deriv γ t ≠ 0

end InscribedSquare
