import Mathlib.Analysis.Complex.Basic

/-!
# The safe-disk lemma

A square with center `z` and vector `w` has the vertices `z + w`, `z + I w`, `z - w` and
`z - I w`. Its half-diagonal is `‖w‖` and its side is `√2 ‖w‖`. Two different vertices have a
distance of `√2 ‖w‖` (adjacent vertices) or `2 ‖w‖` (opposite vertices).

* `at_most_one_vertex`: if each two points of a set `K` have a distance less than the side, then
  at most one vertex is in `K`.
* `safe_disk`: let two sets `S` and `S'` agree outside `K`, and let each two points of `K` have a
  distance of at most `√2 r`. Suppose that no square with `r < ‖w‖` has three vertices in `S \ K`
  and the fourth vertex (the free vertex) in `K`. Then `S` and `S'` have the same inscribed
  squares with `r < ‖w‖`. So a change of the curve in `K` does not change the large squares.

A related parity rule appears in the surgery rule of B. J. Schulz (note v378 of his research
archive). See `NOTE.md`. The hypothesis on `K` is a
bound on the distances, not
on `Metric.diam`, because Mathlib gives the value 0 to the diameter of an unbounded set.
-/

open Complex

namespace InscribedSquare

/-- If `p - q = c w` and `2 ≤ |c|^2`, then `√2 ‖w‖ ≤ |p - q|`. -/
private lemma sqrt_two_mul_le_dist {c w : ℂ} (hc : 2 ≤ c.re ^ 2 + c.im ^ 2) {p q : ℂ}
    (h : p - q = c * w) : √2 * ‖w‖ ≤ dist p q := by
  rw [dist_eq_norm, h, norm_mul, Complex.norm_def c]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  rw [Complex.normSq_apply]
  nlinarith

/-- If each two points of `K` have a distance less than the side `√2 ‖w‖` of the square, then at
most one vertex of the square is in `K`. -/
theorem at_most_one_vertex {K : Set ℂ} {z w : ℂ}
    (hK : ∀ a ∈ K, ∀ b ∈ K, dist a b < √2 * ‖w‖) :
    (K ∩ {z + w, z + I * w, z - w, z - I * w}).Subsingleton := by
  rintro p ⟨hpK, hp⟩ q ⟨hqK, hq⟩
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
  first
  | rfl
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := 1 - I) (by norm_num)
      (by ring1))).false.elim
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := 1 + I) (by norm_num)
      (by ring1))).false.elim
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := -1 - I) (by norm_num)
      (by ring1))).false.elim
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := -1 + I) (by norm_num)
      (by ring1))).false.elim
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := 2) (by norm_num)
      (by ring1))).false.elim
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := -2) (by norm_num)
      (by ring1))).false.elim
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := 2 * I) (by norm_num)
      (by ring1))).false.elim
  | exact ((hK _ hpK _ hqK).trans_le (sqrt_two_mul_le_dist (c := -2 * I) (by norm_num)
      (by ring1))).false.elim

/-- The free vertex `z + u` is not in `K` if the three other vertices are in `T` and no
near-square of `D = T \ K` has its free vertex `z + u` in `K`. -/
private lemma free_vertex_not_mem {K T D : Set ℂ} {z u : ℂ}
    (hK : ∀ a ∈ K, ∀ b ∈ K, dist a b < √2 * ‖u‖) (hT : T \ K = D)
    (hD : z + I * u ∈ D → z - u ∈ D → z - I * u ∈ D → z + u ∉ K)
    (h1 : z + I * u ∈ T) (h2 : z - u ∈ T) (h3 : z - I * u ∈ T) : z + u ∉ K := by
  intro h0
  subst hT
  exact hD
    ⟨h1, fun h => ((hK _ h0 _ h).trans_le (sqrt_two_mul_le_dist (c := 1 - I) (by norm_num)
      (by ring))).false⟩
    ⟨h2, fun h => ((hK _ h0 _ h).trans_le (sqrt_two_mul_le_dist (c := 2) (by norm_num)
      (by ring))).false⟩
    ⟨h3, fun h => ((hK _ h0 _ h).trans_le (sqrt_two_mul_le_dist (c := 1 + I) (by norm_num)
      (by ring))).false⟩ h0

/-- **The safe-disk lemma.** The sets `S` and `S'` agree outside `K`, and each two points of `K`
have a distance of at most `√2 r`. Suppose that no square with half-diagonal `‖w‖ > r` has three
vertices in `S \ K` and its fourth vertex `z + w` in `K`. (The vector `w` is arbitrary, so the
fourth vertex can be each of the four vertices.) Then a square with half-diagonal `‖w‖ > r` has
its four vertices in `S` if and only if it has its four vertices in `S'`. -/
theorem safe_disk {S S' K : Set ℂ} {r : ℝ} (hS : S \ K = S' \ K)
    (hK : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ √2 * r)
    (hnear : ∀ z w : ℂ, r < ‖w‖ → z + I * w ∈ S \ K → z - w ∈ S \ K → z - I * w ∈ S \ K →
      z + w ∉ K)
    {z w : ℂ} (hw : r < ‖w‖) :
    ({z + w, z + I * w, z - w, z - I * w} : Set ℂ) ⊆ S ↔
      ({z + w, z + I * w, z - w, z - I * w} : Set ℂ) ⊆ S' := by
  have hK' : ∀ a ∈ K, ∀ b ∈ K, dist a b < √2 * ‖w‖ := fun a ha b hb =>
    (hK a ha b hb).trans_lt (mul_lt_mul_of_pos_left hw (by positivity))
  have e : I * (I * w) = -w := by rw [← mul_assoc, I_mul_I, neg_one_mul]
  have key : ∀ T : Set ℂ, T \ K = S \ K →
      ({z + w, z + I * w, z - w, z - I * w} : Set ℂ) ⊆ T →
      ({z + w, z + I * w, z - w, z - I * w} : Set ℂ) ⊆ S \ K := by
    intro T hT hV
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hV ⊢
    obtain ⟨h0, h1, h2, h3⟩ := hV
    have n0 := free_vertex_not_mem hK' hT (hnear z w hw) h1 h2 h3
    have n1 := free_vertex_not_mem (u := I * w) (by simpa using hK') hT
      (hnear z (I * w) (by simpa using hw)) (by rwa [e, ← sub_eq_add_neg]) h3
      (by rwa [e, sub_neg_eq_add])
    have n2 := free_vertex_not_mem (u := -w) (by simpa using hK') hT
      (hnear z (-w) (by simpa using hw)) (by rwa [mul_neg, ← sub_eq_add_neg])
      (by rwa [sub_neg_eq_add]) (by rwa [mul_neg, sub_neg_eq_add])
    have n3 := free_vertex_not_mem (u := -(I * w)) (by simpa using hK') hT
      (hnear z (-(I * w)) (by simpa using hw)) (by rwa [mul_neg, e, neg_neg])
      (by rwa [sub_neg_eq_add]) (by rwa [mul_neg, e, neg_neg])
    rw [← sub_eq_add_neg] at n2 n3
    rw [← hT]
    exact ⟨⟨h0, n0⟩, ⟨h1, n1⟩, ⟨h2, n2⟩, ⟨h3, n3⟩⟩
  exact ⟨fun h => (key S rfl h).trans (hS ▸ Set.sdiff_subset),
    fun h => (key S' hS.symm h).trans Set.sdiff_subset⟩

end InscribedSquare
