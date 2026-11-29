import Mathlib.Analysis.Complex.Basic

/-!
# Squares and rectangles in the plane

The plane is the complex numbers `ℂ`. Multiplication by `I` turns a vector by a right angle,
so a square has a short description.

The four vertices are in cyclic order. A square or a rectangle here is never degenerate:
its four vertices are different points.
-/

open Complex

namespace InscribedSquare

/-- The points `a`, `b`, `c`, `d` are the vertices of a square, in cyclic order. There is a center
`z` and a vector `w ≠ 0` with `a = z + w`, `b = z + I w`, `c = z - w` and `d = z - I w`. -/
def IsSquare (a b c d : ℂ) : Prop :=
  ∃ z w : ℂ, w ≠ 0 ∧ a = z + w ∧ b = z + I * w ∧ c = z - w ∧ d = z - I * w

/-- The points `a`, `b`, `c`, `d` are the vertices of a rectangle, in cyclic order. The diagonals
`ac` and `bd` have the same midpoint and the same length, and the four points are different. -/
def IsRectangle (a b c d : ℂ) : Prop :=
  a + c = b + d ∧ dist a c = dist b d ∧ a ≠ c ∧ a ≠ b ∧ a ≠ d

/-- The set `S` has four points that are the vertices of a square. -/
def HasInscribedSquare (S : Set ℂ) : Prop :=
  ∃ a b c d : ℂ, IsSquare a b c d ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S

/-- The set `S` has four points that are the vertices of a rectangle. The ratio of the side `ab`
to the side `bc` is `r`. -/
def HasInscribedRectangle (S : Set ℂ) (r : ℝ) : Prop :=
  ∃ a b c d : ℂ, IsRectangle a b c d ∧ dist a b = r * dist b c ∧
    a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S

end InscribedSquare
