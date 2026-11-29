import InscribedSquare.Proofs.ConvexApproximation
import InscribedSquare.Proofs.SmoothConvexSquare

/-!
# The theorem of Emch: each convex curve has an inscribed square

The boundary of a compact convex set with interior points has an inscribed square.

The proof has two stages.

- `hasInscribedSquare_of_strictConvex`: the case of a strictly convex set with no corners. It
  follows Emch 1913: for each direction there is exactly one inscribed rhombus with its diagonals
  in that direction and the perpendicular direction, and a turn by a right angle interchanges its
  diagonals.
- `hasInscribedSquare_of_convex_of_smooth`: each compact convex set is a limit of sets of the first
  stage, and the inscribed squares do not shrink to a point in the limit.
-/

namespace InscribedSquare

/-- **The theorem of Emch.** The boundary of a compact convex set with interior points has an
inscribed square. -/
theorem hasInscribedSquare_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hc : IsCompact K)
    (hi : (interior K).Nonempty) : HasInscribedSquare (frontier K) :=
  hasInscribedSquare_of_convex_of_smooth
    (fun _ hc' hK' hi' hs' => hasInscribedSquare_of_strictConvex hc' hK' hi' hs') hK hc hi

end InscribedSquare
