import InscribedSquare.Definitions.Polygons
import Mathlib.Data.Set.Card

/-!
# The inscribed squares of a set, as a set that can be counted

A square is given by its four vertices, as a set of four points. The same square comes from four
pairs `(z, w)`: the center `z` and the vectors `w`, `I w`, `-w`, `-I w`. A set of four points
counts each square one time. The half-diagonal `‖w‖` is the same for the four pairs, so it is the
size of the square.
-/

open Complex

namespace InscribedSquare

/-- The inscribed squares of `S` with half-diagonal at most `r`, each given by its set of four
vertices. -/
def inscribedSquaresUpTo (S : Set ℂ) (r : ℝ) : Set (Set ℂ) :=
  {Q | ∃ z w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ r ∧ Q = {z + w, z + I * w, z - w, z - I * w} ∧ Q ⊆ S}

/-- All the inscribed squares of `S`, each given by its set of four vertices. -/
def inscribedSquares (S : Set ℂ) : Set (Set ℂ) :=
  {Q | ∃ z w : ℂ, w ≠ 0 ∧ Q = {z + w, z + I * w, z - w, z - I * w} ∧ Q ⊆ S}

end InscribedSquare
