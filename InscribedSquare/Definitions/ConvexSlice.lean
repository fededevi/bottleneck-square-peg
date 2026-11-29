import Mathlib.Analysis.Complex.Basic

/-!
# Horizontal chords of a set in the plane

For a set `K` of the plane and a height `y`, the horizontal slice is the set of the real numbers
`x` with `x + y i ∈ K`. For a compact convex set it is a closed interval. Its ends are the ends of
the horizontal chord at the height `y`, and its midpoint is a point of the median of the
horizontal chords. The proof of Emch for convex curves uses the medians in two perpendicular
directions. The reflection in the diagonal turns vertical chords into horizontal chords.
-/

open Complex

namespace InscribedSquare

/-- The horizontal slice of a set `K` of the plane at the height `y`. It is the set of the real
numbers `x` such that the point `x + y i` is in `K`. -/
def horizontalSlice (K : Set ℂ) (y : ℝ) : Set ℝ := {x : ℝ | (x : ℂ) + y * I ∈ K}

/-- The right end of the horizontal chord of `K` at the height `y`: the supremum of the slice. -/
noncomputable def sliceRight (K : Set ℂ) (y : ℝ) : ℝ := sSup (horizontalSlice K y)

/-- The left end of the horizontal chord of `K` at the height `y`: the infimum of the slice. -/
noncomputable def sliceLeft (K : Set ℂ) (y : ℝ) : ℝ := sInf (horizontalSlice K y)

/-- The median of the horizontal chords of `K`. At the height `y`, it is the midpoint of the
chord. -/
noncomputable def sliceMid (K : Set ℂ) (y : ℝ) : ℝ := (sliceLeft K y + sliceRight K y) / 2

/-- The reflection of the plane in the diagonal. It interchanges the real part and the imaginary
part, thus it sends `x + y i` to `y + x i`. -/
def swapAxes (z : ℂ) : ℂ := (z.im : ℂ) + z.re * I

end InscribedSquare
