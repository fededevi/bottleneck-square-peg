import InscribedSquare

/-! Run `lake env lean Axioms.lean`. It prints each Lean theorem that the paper names. Each proved theorem uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. The conjecture `neck_bound` is open, so it
uses `sorryAx`. -/

#print axioms InscribedSquare.toeplitz_of_neck_bound
#print axioms InscribedSquare.neckWidth_pos
#print axioms InscribedSquare.neck_bound_of_convex
#print axioms InscribedSquare.neckWidth_le_side
#print axioms InscribedSquare.exists_square_straight_wall
#print axioms InscribedSquare.exists_square_slab
#print axioms InscribedSquare.exists_square_band_end
#print axioms InscribedSquare.exists_square_funnel
#print axioms InscribedSquare.safe_disk
#print axioms InscribedSquare.neckPair_norm_lower_bound
#print axioms InscribedSquare.isNeckPair_of_guard
#print axioms InscribedSquare.hasInscribedSquare_of_tendsto
#print axioms InscribedSquare.hasInscribedSquare_of_convex
#print axioms InscribedSquare.le_norm_of_square_subset_frontier_sharp
#print axioms InscribedSquare.exists_first_zero_of_two
#print axioms InscribedSquare.exists_first_exit
#print axioms InscribedSquare.at_most_one_vertex
#print axioms InscribedSquare.not_square_subset_two_lines
#print axioms InscribedSquare.thin_triangle_squares_far_from_necks
#print axioms InscribedSquare.exists_thin_triangle_param
#print axioms InscribedSquare.not_beyond_corner
#print axioms InscribedSquare.neckWidth_le_quarter_diam
#print axioms InscribedSquare.neckWidth_le_longSide_of_convex
#print axioms InscribedSquare.neckWidth_le_side_of_square_of_convex
#print axioms InscribedSquare.exists_square_neckWidth_le_of_convex
#print axioms InscribedSquare.neckWidth_le_width
#print axioms InscribedSquare.neck_bound
