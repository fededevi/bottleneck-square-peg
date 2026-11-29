import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.Floor
import InscribedSquare.Definitions.JordanCurve
import InscribedSquare.Definitions.NeckWidth
import InscribedSquare.Proofs.SquareOnTwoLines

/-!
# A thin triangle: the squares are far from the narrowest necks

Let `0 < θ ≤ 5°`, and let `T` be the boundary of the isosceles triangle with the apex `0` and the
two other vertices `A = e^{iθ}` and `A' = e^{-iθ}`. The legs have the length 1, and the base has
the length `2 sin θ`. The parametrization `φ` goes from `0` to `A` on `[0, 1/3]`, from `A` to
`A'` on `[1/3, 2/3]`, and from `A'` back to `0` on `[2/3, 1]`. Then:

1. `sin θ cos θ / 2 ≤ ν ≤ sin θ / 2`, where `ν = neckWidth (1/4) φ`.
2. Each neck pair `(s, t)` with `‖φ s - φ t‖ ≤ sin θ / 2` has `Re (φ s) ≤ 1/4`.
3. Each inscribed square has a vertex on the base, where `Re = cos θ`.

So the distance from each inscribed square to each narrow neck is at least `cos θ - 1/4`. This
distance is not bounded by a multiple of `ν`.

The proof of (1) and (2) is in the coordinates `c = cos θ` and `s = sin θ`. The two arcs of a neck
pair are a parameter arc `[p, q] ⊆ [0, 1]` and the arc `[q, p + 1]` through the apex. On each of
the three edges, the map is affine, so the distance to a fixed point is largest at an end of the
edge. If `[p, q]` is in at most two edges, then it stays near `x`. So `x` and `y` are on different
legs, and the arc through the apex reaches the distance `1/4` from `x` only if `‖x‖ ≥ 1/4`. Then
the distance from `x` to the other leg gives the bounds. The proof of (3) uses
`not_square_subset_two_lines`.
-/

open Complex Metric Set

namespace InscribedSquare

/-- The square of the norm in coordinates. -/
private lemma sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; ring

private lemma norm_le_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) :
    ‖z‖ ≤ r := by
  by_contra h'
  nlinarith [sq_norm_eq z, norm_nonneg z, lt_of_not_ge h']

private lemma le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra h'
  nlinarith [lt_of_not_ge h']

/-- A point of a segment is not farther from `x` than the farther end of the segment. -/
private lemma norm_sub_le_max_of_mem_segment {a b z x : ℂ} (h : z ∈ segment ℝ a b) :
    ‖z - x‖ ≤ max ‖a - x‖ ‖b - x‖ := by
  have := (convex_closedBall x (max ‖a - x‖ ‖b - x‖)).segment_subset
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_right _ _) h
  rwa [mem_closedBall, dist_eq_norm] at this

/-- A map that is affine on `[l, r]` maps each point of `[v, v'] ⊆ [l, r]` into the segment of
`φ v` and `φ v'`. -/
private lemma mem_segment_of_affine {φ : ℝ → ℂ} {l r : ℝ} {a b : ℂ}
    (h : ∀ u ∈ Icc l r, φ u = a + u * b) {v u v' : ℝ} (hl : l ≤ v) (hvu : v ≤ u) (huv : u ≤ v')
    (hr : v' ≤ r) : φ u ∈ segment ℝ (φ v) (φ v') := by
  rcases hvu.eq_or_lt with rfl | hlt
  · exact left_mem_segment _ _ _
  have hvv : 0 < v' - v := by linarith
  have hvv' : (v' : ℂ) - v ≠ 0 := by exact_mod_cast hvv.ne'
  rw [segment_eq_image]
  refine ⟨(u - v) / (v' - v), ⟨div_nonneg (by linarith) hvv.le, (div_le_one hvv).2 (by linarith)⟩,
    ?_⟩
  simp only [Complex.real_smul]
  rw [h u ⟨by linarith, by linarith⟩, h v ⟨hl, by linarith⟩, h v' ⟨by linarith, hr⟩]
  push_cast
  field_simp
  ring

section Generic

variable {φ : ℝ → ℂ} {c s : ℝ}

/-- The range of the triangle map is in the convex hull of the three vertices. -/
private lemma range_subset_convexHull (hp : Function.Periodic φ 1)
    (hU : ∀ v ∈ Icc (0 : ℝ) (1 / 3), φ v = 3 * v * (c + s * I))
    (hB : ∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), φ v = c + (3 - 6 * v) * s * I)
    (hL : ∀ v ∈ Icc (2 / 3 : ℝ) 1, φ v = (3 - 3 * v) * (c - s * I)) :
    range φ ⊆ convexHull ℝ {0, (c : ℂ) + s * I, (c : ℂ) - s * I} := by
  rintro _ ⟨u, rfl⟩
  have hfr : φ (Int.fract u) = φ u := by
    rw [← Int.self_sub_floor]; simpa using hp.sub_int_mul_eq (x := u) ⌊u⌋
  rw [← hfr]
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  set v := Int.fract u
  have hA : φ (1 / 3) = c + s * I := by rw [hU _ ⟨by norm_num, le_rfl⟩]; push_cast; ring
  have hA' : φ (2 / 3) = c - s * I := by rw [hL _ ⟨le_rfl, by norm_num⟩]; push_cast; ring
  have hO : φ 0 = 0 := by rw [hU _ ⟨le_rfl, by norm_num⟩]; simp
  have hO' : φ 1 = 0 := by rw [hL _ ⟨by norm_num, le_rfl⟩]; simp
  have hsub := fun a b (ha : a ∈ ({0, (c : ℂ) + s * I, (c : ℂ) - s * I} : Set ℂ))
    (hb : b ∈ ({0, (c : ℂ) + s * I, (c : ℂ) - s * I} : Set ℂ)) =>
    segment_subset_convexHull (𝕜 := ℝ) ha hb
  rcases le_total v (1 / 3) with h | h
  · refine hsub 0 (c + s * I) (by simp) (by simp) ?_
    rw [← hO, ← hA]
    exact mem_segment_of_affine (a := 0) (b := 3 * (c + s * I)) (fun u hu => by rw [hU u hu]; ring)
      le_rfl h0 h le_rfl
  rcases le_total v (2 / 3) with h' | h'
  · refine hsub (c + s * I) (c - s * I) (by simp) (by simp) ?_
    rw [← hA, ← hA']
    exact mem_segment_of_affine (a := c + 3 * s * I) (b := -6 * s * I)
      (fun u hu => by rw [hB u hu]; ring) le_rfl h h' le_rfl
  · refine hsub (c - s * I) 0 (by simp) (by simp) ?_
    rw [← hO', ← hA']
    exact mem_segment_of_affine (a := 3 * (c - s * I)) (b := -3 * (c - s * I))
      (fun u hu => by rw [hL u hu]; ring) le_rfl h' h1.le le_rfl

/-- The diameter of the triangle is 1. -/
private lemma diam_range_eq_one (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs10 : s < 1 / 10) (hp : Function.Periodic φ 1)
    (hU : ∀ v ∈ Icc (0 : ℝ) (1 / 3), φ v = 3 * v * (c + s * I))
    (hB : ∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), φ v = c + (3 - 6 * v) * s * I)
    (hL : ∀ v ∈ Icc (2 / 3 : ℝ) 1, φ v = (3 - 3 * v) * (c - s * I)) :
    diam (range φ) = 1 := by
  have hsub := range_subset_convexHull hp hU hB hL
  have hbd : Bornology.IsBounded (range φ) :=
    (isBounded_convexHull.2 (Set.toFinite _).isBounded).subset hsub
  apply le_antisymm
  · refine diam_le_of_forall_dist_le zero_le_one fun x hx y hy => ?_
    obtain ⟨x', hx', y', hy', hle⟩ := convexHull_exists_dist_ge2 (hsub hx) (hsub hy)
    refine hle.trans ?_
    rw [dist_eq_norm]
    simp only [mem_insert_iff, mem_singleton_iff] at hx' hy'
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
      refine norm_le_of_sq zero_le_one ?_ <;>
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, zero_re, zero_im] <;> nlinarith
  · have := dist_le_diam_of_mem hbd (mem_range_self (1 / 3)) (mem_range_self 0)
    rw [hU _ ⟨by norm_num, le_rfl⟩, hU _ ⟨le_rfl, by norm_num⟩, dist_eq_norm] at this
    refine le_trans (le_of_sq_le (norm_nonneg _) ?_) this
    rw [sq_norm_eq]
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, re_ofNat, im_ofNat]
    nlinarith

/-- Two points `x = r (c + e s i)` and `y = r' (c - e s i)` on the two legs, with `e = ±1` and
`‖x‖ ≥ 1/4`. If `‖x - y‖ ≤ s / 2`, then `‖x - y‖ ≥ s c / 2` and `Re x ≤ 1/4`. -/
private lemma leg_bound {c s r r' e : ℝ} {x y : ℂ} (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hr : 0 ≤ r) (hx4 : 1 / 4 ≤ ‖x‖) (hw : ‖x - y‖ ≤ s / 2)
    (hxre : x.re = r * c) (hyre : y.re = r' * c) (hxim : x.im = e * r * s)
    (hyim : y.im = -(e * r' * s)) (he : e ^ 2 = 1) :
    s * c / 2 ≤ ‖x - y‖ ∧ x.re ≤ 1 / 4 := by
  have hx2 : ‖x‖ ^ 2 = r ^ 2 := by
    rw [sq_norm_eq, hxre, hxim]; linear_combination r ^ 2 * hcs + r ^ 2 * s ^ 2 * he
  have hr4 : 1 / 4 ≤ r := le_of_sq_le hr (by nlinarith [norm_nonneg x])
  have hw2 : ‖x - y‖ ^ 2 = (r - r') ^ 2 * c ^ 2 + (r + r') ^ 2 * s ^ 2 := by
    rw [sq_norm_eq, sub_re, sub_im, hxre, hyre, hxim, hyim]
    linear_combination (r + r') ^ 2 * s ^ 2 * he
  have key : ‖x - y‖ ^ 2 - (2 * r * s * c) ^ 2 = (r' - r * (c ^ 2 - s ^ 2)) ^ 2 := by
    rw [hw2]; linear_combination (r' ^ 2 - r ^ 2 * (c ^ 2 + s ^ 2)) * hcs
  have hge : 2 * r * s * c ≤ ‖x - y‖ :=
    le_of_sq_le (norm_nonneg _) (by nlinarith [sq_nonneg (r' - r * (c ^ 2 - s ^ 2))])
  constructor
  · nlinarith [mul_pos hs hc]
  · rw [hxre]; nlinarith [mul_pos hs hc]

/-- **The core of the neck analysis.** Let `0 ≤ p ≤ q ≤ 1`, let `x` and `y` be the points `φ p`
and `φ q` in some order, with `‖x - y‖ ≤ s / 2`. The arc `[p, q]` and the arc `[q, p + 1]` through
the apex each contain a point at a distance of at least `1/4` from `x`. Then `x` and `y` are on
different legs, `‖x - y‖ ≥ s c / 2` and `Re x ≤ 1/4`. -/
private lemma neck_core (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs10 : s < 1 / 10) (hp : Function.Periodic φ 1)
    (hU : ∀ v ∈ Icc (0 : ℝ) (1 / 3), φ v = 3 * v * (c + s * I))
    (hB : ∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), φ v = c + (3 - 6 * v) * s * I)
    (hL : ∀ v ∈ Icc (2 / 3 : ℝ) 1, φ v = (3 - 3 * v) * (c - s * I))
    {p q : ℝ} {x y : ℂ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    (hxy : (x = φ p ∧ y = φ q) ∨ (x = φ q ∧ y = φ p)) (hw : ‖x - y‖ ≤ s / 2)
    (H1 : ∃ u ∈ Icc p q, 1 / 4 ≤ ‖φ u - x‖) (H2 : ∃ u ∈ Icc q (p + 1), 1 / 4 ≤ ‖φ u - x‖) :
    s * c / 2 ≤ ‖x - y‖ ∧ x.re ≤ 1 / 4 := by
  obtain ⟨hpx, hqx⟩ : ‖φ p - x‖ ≤ ‖x - y‖ ∧ ‖φ q - x‖ ≤ ‖x - y‖ := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [norm_sub_rev]
  have hA : φ (1 / 3) = c + s * I := by rw [hU _ ⟨by norm_num, le_rfl⟩]; push_cast; ring
  have hA' : φ (2 / 3) = c - s * I := by rw [hL _ ⟨le_rfl, by norm_num⟩]; push_cast; ring
  have hO : φ 0 = 0 := by rw [hU _ ⟨le_rfl, by norm_num⟩]; simp
  have hO' : φ 1 = 0 := by rw [hL _ ⟨by norm_num, le_rfl⟩]; simp
  have aU : ∀ u ∈ Icc (0 : ℝ) (1 / 3), φ u = 0 + u * (3 * (c + s * I)) := fun u hu => by
    rw [hU u hu]; ring
  have aB : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), φ u = (c + 3 * s * I) + u * (-6 * s * I) :=
    fun u hu => by rw [hB u hu]; ring
  have aL : ∀ u ∈ Icc (2 / 3 : ℝ) 1, φ u = 3 * (c - s * I) + u * (-3 * (c - s * I)) :=
    fun u hu => by rw [hL u hu]; ring
  -- The points of the base are within `2 s` of each end of the base.
  have hbase : ∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), ‖φ (1 / 3) - φ v‖ ≤ 2 * s ∧
      ‖φ (2 / 3) - φ v‖ ≤ 2 * s := fun v hv => by
    rw [hA, hA', hB v hv]
    obtain ⟨h1, h2⟩ := hv
    constructor <;> refine norm_le_of_sq (by linarith) ?_ <;>
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, re_ofNat, im_ofNat] <;>
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 6 * v)
        (by linarith : (0 : ℝ) ≤ v)) (sq_nonneg s), mul_nonneg (mul_nonneg
        (by linarith : (0 : ℝ) ≤ 6 - 6 * v) (by linarith : (0 : ℝ) ≤ 6 * v - 2)) (sq_nonneg s)]
  set w := ‖x - y‖
  have hw4 : w + 2 * s < 1 / 4 := by linarith
  -- The arc `[p, q]` is not in one edge or in two edges.
  obtain ⟨u, ⟨hpu, huq⟩, hfar⟩ := H1
  have seg := fun {z a b : ℂ} (h : z ∈ segment ℝ a b) => norm_sub_le_max_of_mem_segment (x := x) h
  have fin : ‖φ u - x‖ ≤ w + 2 * s → False := fun h => by linarith
  have hAx : ∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), ‖φ v - x‖ ≤ w → ‖φ (1 / 3) - x‖ ≤ w + 2 * s ∧
      ‖φ (2 / 3) - x‖ ≤ w + 2 * s := fun v hv h => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (φ (1 / 3)) (φ v) x
    have h2 := norm_sub_le_norm_sub_add_norm_sub (φ (2 / 3)) (φ v) x
    have := hbase v hv
    constructor <;> linarith
  have hpq' : p ≤ 1 / 3 ∧ 2 / 3 ≤ q := by
    rcases le_total p (1 / 3) with hp3 | hp3
    · rcases le_total (2 / 3) q with hq3 | hq3
      · exact ⟨hp3, hq3⟩
      exfalso
      rcases le_total q (1 / 3) with hq | hq
      · exact fin ((seg (mem_segment_of_affine aU hp0 hpu huq hq)).trans
          (max_le (by linarith) (by linarith)))
      have := (hAx q ⟨hq, hq3⟩ hqx).1
      rcases le_total u (1 / 3) with hu | hu
      · exact fin ((seg (mem_segment_of_affine aU hp0 hpu hu le_rfl)).trans
          (max_le (by linarith) (by linarith)))
      · exact fin ((seg (mem_segment_of_affine aB le_rfl hu huq hq3)).trans
          (max_le (by linarith) (by linarith)))
    exfalso
    rcases le_total q (2 / 3) with hq | hq
    · exact fin ((seg (mem_segment_of_affine aB hp3 hpu huq hq)).trans
        (max_le (by linarith) (by linarith)))
    rcases le_total p (2 / 3) with hp' | hp'
    · have := (hAx p ⟨hp3, hp'⟩ hpx).2
      rcases le_total u (2 / 3) with hu | hu
      · exact fin ((seg (mem_segment_of_affine aB hp3 hpu hu le_rfl)).trans
          (max_le (by linarith) (by linarith)))
      · exact fin ((seg (mem_segment_of_affine aL le_rfl hu huq hq1)).trans
          (max_le (by linarith) (by linarith)))
    · exact fin ((seg (mem_segment_of_affine aL hp' hpu huq hq1)).trans
        (max_le (by linarith) (by linarith)))
  obtain ⟨hp3, hq3⟩ := hpq'
  -- The arc through the apex reaches the distance `1/4` only if `‖x‖ ≥ 1/4`.
  have hx4 : 1 / 4 ≤ ‖x‖ := by
    obtain ⟨u, ⟨hqu, hup⟩, hfar⟩ := H2
    have hle : ‖φ u - x‖ ≤ max w ‖x‖ := by
      rcases le_total u 1 with hu | hu
      · refine (seg (mem_segment_of_affine aL hq3 hqu hu le_rfl)).trans (max_le
          (hqx.trans (le_max_left _ _)) ?_)
        rw [hO', zero_sub, norm_neg]; exact le_max_right _ _
      · have h1 : φ u = φ (u - 1) := by rw [← hp (u - 1), sub_add_cancel]
        rw [h1]
        refine (seg (mem_segment_of_affine aU le_rfl (by linarith) (by linarith : u - 1 ≤ p)
          hp3)).trans (max_le ?_ (hpx.trans (le_max_left _ _)))
        rw [hO, zero_sub, norm_neg]; exact le_max_right _ _
    by_contra hn
    have := max_lt (show w < 1 / 4 by linarith) (lt_of_not_ge hn)
    linarith
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine leg_bound (r := 3 * p) (r' := 3 - 3 * q) (e := 1) hc hs hcs (by linarith) hx4 hw ?_ ?_
      ?_ ?_ (by norm_num) <;> (first | rw [hU p ⟨hp0, hp3⟩] | rw [hL q ⟨hq3, hq1⟩]) <;>
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat] <;> ring
  · refine leg_bound (r := 3 - 3 * q) (r' := 3 * p) (e := -1) hc hs hcs (by linarith) hx4 hw ?_ ?_
      ?_ ?_ (by norm_num) <;> (first | rw [hU p ⟨hp0, hp3⟩] | rw [hL q ⟨hq3, hq1⟩]) <;>
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat] <;> ring

/-- The three statements for the triangle with the vertices `0`, `c + s i` and `c - s i`. -/
private lemma thin_triangle_generic (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs10 : s < 1 / 10) (hp : Function.Periodic φ 1)
    (hU : ∀ v ∈ Icc (0 : ℝ) (1 / 3), φ v = 3 * v * (c + s * I))
    (hB : ∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), φ v = c + (3 - 6 * v) * s * I)
    (hL : ∀ v ∈ Icc (2 / 3 : ℝ) 1, φ v = (3 - 3 * v) * (c - s * I)) :
    (s * c / 2 ≤ neckWidth (1 / 4) φ ∧ neckWidth (1 / 4) φ ≤ s / 2) ∧
    (∀ a b, IsNeckPair (1 / 4) φ a b → ‖φ a - φ b‖ ≤ s / 2 → (φ a).re ≤ 1 / 4) ∧
    ∀ z w : ℂ, w ≠ 0 → z + w ∈ range φ → z + I * w ∈ range φ → z - w ∈ range φ →
      z - I * w ∈ range φ →
      (z + w).re = c ∨ (z + I * w).re = c ∨ (z - w).re = c ∨ (z - I * w).re = c := by
  have hD := diam_range_eq_one hs hcs hs10 hp hU hB hL
  have main : ∀ a b, IsNeckPair (1 / 4) φ a b → ‖φ a - φ b‖ ≤ s / 2 →
      s * c / 2 ≤ ‖φ a - φ b‖ ∧ (φ a).re ≤ 1 / 4 := by
    rintro a b ⟨hab, hba, ⟨u, ⟨hu1, hu2⟩, hfu⟩, ⟨u', ⟨hu1', hu2'⟩, hfu'⟩⟩ hw
    rw [hD, mul_one] at hfu hfu'
    set n := ⌊a⌋
    have hsh : ∀ v, φ (v - n) = φ v := fun v => by simpa using hp.sub_int_mul_eq (x := v) n
    have hsh1 : ∀ v, φ (v - n - 1) = φ v := fun v => by
      simpa [sub_sub] using hp.sub_int_mul_eq (x := v) (n + 1)
    have ha0 : 0 ≤ a - n := Int.self_sub_floor a ▸ Int.fract_nonneg a
    have ha1 : a - n < 1 := Int.self_sub_floor a ▸ Int.fract_lt_one a
    rcases le_total (b - n) 1 with hb1 | hb1
    · exact neck_core hc hs hcs hs10 hp hU hB hL ha0 hb1
        (Or.inl ⟨(hsh a).symm, (hsh b).symm⟩) hw
        ⟨u - n, ⟨by linarith, by linarith⟩, by rw [hsh]; exact hfu⟩
        ⟨u' - n, ⟨by linarith, by linarith⟩, by rw [hsh]; exact hfu'⟩
    · exact neck_core hc hs hcs hs10 hp hU hB hL (p := b - n - 1) (q := a - n) (by linarith)
        ha1.le (Or.inr ⟨(hsh a).symm, (hsh1 b).symm⟩) hw
        ⟨u' - n - 1, ⟨by linarith, by linarith⟩, by rw [hsh1]; exact hfu'⟩
        ⟨u - n, ⟨by linarith, by linarith⟩, by rw [hsh]; exact hfu⟩
  -- The neck pair `(1/12, 11/12)` has the width `s / 2`.
  have hc1 : c ≤ 1 := by nlinarith
  have hpair : IsNeckPair (1 / 4) φ (1 / 12) (11 / 12) := by
    refine ⟨by norm_num, by norm_num, ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩,
      ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩⟩ <;> rw [hD, mul_one] <;>
      refine le_of_sq_le (norm_nonneg _) ?_ <;> rw [sq_norm_eq]
    · rw [hU _ ⟨by norm_num, le_rfl⟩, hU _ ⟨by norm_num, by norm_num⟩]
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat]
      nlinarith
    · rw [hL _ ⟨by norm_num, le_rfl⟩, hU _ ⟨by norm_num, by norm_num⟩]
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat]
      nlinarith
  have hpw : ‖φ (1 / 12) - φ (11 / 12)‖ ≤ s / 2 := by
    rw [hU _ ⟨by norm_num, by norm_num⟩, hL _ ⟨by norm_num, by norm_num⟩]
    refine norm_le_of_sq (by linarith) ?_
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat]
    nlinarith
  have hbdd : BddBelow {r | ∃ a b, IsNeckPair (1 / 4) φ a b ∧ r = ‖φ a - φ b‖} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩
  refine ⟨⟨le_csInf ⟨_, _, _, hpair, rfl⟩ ?_, (csInf_le hbdd ⟨_, _, hpair, rfl⟩).trans hpw⟩,
    fun a b h hw => (main a b h hw).2, ?_⟩
  · rintro _ ⟨a, b, h, rfl⟩
    by_cases hw : ‖φ a - φ b‖ ≤ s / 2
    · exact (main a b h hw).1
    · nlinarith
  -- Each point of the triangle is on the base or on one of the two lines of the legs.
  have hpt : ∀ q ∈ range φ, q.re ≠ c → q ∈ (range fun t : ℝ => 0 + t * (c + s * I)) ∪
      range fun t : ℝ => 0 + t * (c - s * I) := by
    rintro _ ⟨u, rfl⟩ hre
    have hfr : φ (Int.fract u) = φ u := by
      rw [← Int.self_sub_floor]; simpa using hp.sub_int_mul_eq (x := u) ⌊u⌋
    rw [← hfr] at hre ⊢
    have h0 := Int.fract_nonneg u
    have h1 := Int.fract_lt_one u
    rcases le_total (Int.fract u) (1 / 3) with h | h
    · exact Or.inl ⟨3 * Int.fract u, by rw [hU _ ⟨h0, h⟩]; push_cast; ring⟩
    rcases le_total (Int.fract u) (2 / 3) with h' | h'
    · rw [hB _ ⟨h, h'⟩] at hre; simp at hre
    · exact Or.inr ⟨3 - 3 * Int.fract u, by rw [hL _ ⟨h', h1.le⟩]; push_cast; ring⟩
  intro z w hw h₀ h₁ h₂ h₃
  by_contra hn
  simp only [not_or] at hn
  refine not_square_subset_two_lines (p := 0) (z := z) (d₁ := c + s * I) (d₂ := c - s * I) hw
    ?_ ?_ ?_
  · simp; nlinarith [mul_pos hc hs]
  · simp; nlinarith
  · intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [hpt _ h₀ hn.1, hpt _ h₁ hn.2.1, hpt _ h₂ hn.2.2.1, hpt _ h₃ hn.2.2.2]

/-- The triangle map exists, and it is a Jordan parametrization. -/
private lemma exists_param_generic (hc : 0 < c) (hs : 0 < s) :
    ∃ φ : ℝ → ℂ, IsJordanParam φ ∧
      (∀ v ∈ Icc (0 : ℝ) (1 / 3), φ v = 3 * v * (c + s * I)) ∧
      (∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), φ v = c + (3 - 6 * v) * s * I) ∧
      (∀ v ∈ Icc (2 / 3 : ℝ) 1, φ v = (3 - 3 * v) * (c - s * I)) := by
  set X : ℝ → ℝ := fun v => if v ≤ 1 / 3 then 3 * v else if v ≤ 2 / 3 then 1 else 3 - 3 * v
  set Y : ℝ → ℝ := fun v =>
    if v ≤ 1 / 3 then 3 * v else if v ≤ 2 / 3 then 3 - 6 * v else -(3 - 3 * v)
  have hX : Continuous X := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) fun v h => ?_) (by fun_prop) (by fun_prop) fun v h => ?_
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hY : Continuous Y := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) fun v h => ?_) (by fun_prop) (by fun_prop) fun v h => ?_
    · rw [h]; norm_num
    · rw [h]; norm_num
  set ψ : ℝ → ℂ := fun v => ((X v * c : ℝ) : ℂ) + ((Y v * s : ℝ) : ℂ) * I
  have hψ : Continuous ψ := by fun_prop
  have hψ01 : ψ 0 = ψ 1 := by simp only [ψ, X, Y]; norm_num
  have hfr : ∀ v, 0 ≤ v → v < 1 → ψ (Int.fract v) = ψ v := fun v h0 h1 => by
    rw [Int.fract_eq_self.2 ⟨h0, h1⟩]
  refine ⟨fun u => ψ (Int.fract u), ⟨hψ.continuousOn.comp_fract'' hψ01, fun u => by
    simp only [Int.fract_add_one], ?_⟩, ?_, ?_, ?_⟩
  · rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ h
    simp only [Int.fract_eq_self.2 ⟨hu0, hu1⟩, Int.fract_eq_self.2 ⟨hv0, hv1⟩] at h
    have h1 : X u = X v := by
      have := congrArg re h
      simp only [ψ, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im] at this
      exact mul_right_cancel₀ hc.ne' (by linarith)
    have h2 : Y u = Y v := by
      have := congrArg im h
      simp only [ψ, add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im] at this
      exact mul_right_cancel₀ hs.ne' (by linarith)
    simp only [X, Y] at h1 h2
    split_ifs at h1 h2 <;> linarith
  · intro v ⟨h0, h1⟩
    show ψ (Int.fract v) = _
    rw [hfr v h0 (by linarith)]
    simp only [ψ, X, Y, h1, ↓reduceIte]; push_cast; ring
  · intro v ⟨h0, h1⟩
    show ψ (Int.fract v) = _
    rw [hfr v (by linarith) (by linarith)]
    rcases h0.lt_or_eq with h0 | rfl
    · simp only [ψ, X, Y, not_le.2 h0, h1, ↓reduceIte]; push_cast; ring
    · simp only [ψ, X, Y]; norm_num
  · intro v ⟨h0, h1⟩
    show ψ (Int.fract v) = _
    rcases h1.lt_or_eq with h1 | rfl
    · rw [hfr v (by linarith) h1]
      rcases h0.lt_or_eq with h0 | rfl
      · simp only [ψ, X, Y, not_le.2 h0, not_le.2 (by linarith : (1 / 3 : ℝ) < v),
          ↓reduceIte]
        push_cast; ring
      · simp only [ψ, X, Y]; norm_num; ring
    · simp only [Int.fract_one, ψ, X, Y]; norm_num

end Generic


/-- The cosine and the sine of a small positive angle `θ ≤ 5° = π / 36`. -/
private lemma cos_sin_of_small {θ : ℝ} (hθ : 0 < θ) (hθ5 : θ ≤ Real.pi / 36) :
    0 < Real.cos θ ∧ 0 < Real.sin θ ∧ Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 ∧
      Real.sin θ < 1 / 10 := by
  have := Real.pi_lt_d2
  have := Real.pi_pos
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
    Real.sin_pos_of_pos_of_lt_pi hθ (by linarith), Real.cos_sq_add_sin_sq θ,
    by linarith [Real.sin_le hθ.le]⟩

/-- **The parametrization of the thin triangle.** For `0 < θ ≤ 5°` there is a Jordan
parametrization `φ` of the boundary of the triangle with the vertices `0`, `e^{iθ}` and
`e^{-iθ}`. It goes from `0` to `e^{iθ}` on `[0, 1/3]`, along the base to `e^{-iθ}` on
`[1/3, 2/3]`, and back to `0` on `[2/3, 1]`, each time with a constant speed. This shows that the
hypotheses of `thin_triangle_squares_far_from_necks` can hold. -/
theorem exists_thin_triangle_param {θ : ℝ} (hθ : 0 < θ) (hθ5 : θ ≤ Real.pi / 36) :
    ∃ φ : ℝ → ℂ, IsJordanParam φ ∧
      (∀ v ∈ Icc (0 : ℝ) (1 / 3), φ v = 3 * v * (Real.cos θ + Real.sin θ * I)) ∧
      (∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), φ v = Real.cos θ + (3 - 6 * v) * Real.sin θ * I) ∧
      (∀ v ∈ Icc (2 / 3 : ℝ) 1, φ v = (3 - 3 * v) * (Real.cos θ - Real.sin θ * I)) :=
  have h := cos_sin_of_small hθ hθ5
  exists_param_generic h.1 h.2.1

/-- **A thin triangle: the squares are far from the narrowest necks.** Let `0 < θ ≤ 5°`, and let
`φ` be the parametrization of the boundary of the triangle with the vertices `0`, `e^{iθ}` and
`e^{-iθ}` from `exists_thin_triangle_param`. Let `ν = neckWidth (1/4) φ`. Then:

1. `sin θ cos θ / 2 ≤ ν ≤ sin θ / 2`.
2. Each neck pair `(a, b)` with `‖φ a - φ b‖ ≤ sin θ / 2` has `Re (φ a) ≤ 1/4`.
3. Each square with `w ≠ 0` and its four vertices on the triangle has a vertex on the base, where
   the real part is `cos θ`.

So each inscribed square has a vertex at a distance of at least `cos θ - 1/4` from the point
`φ a` of each narrow neck pair. This distance is not bounded by a multiple of `ν`. -/
theorem thin_triangle_squares_far_from_necks {θ : ℝ} (hθ : 0 < θ) (hθ5 : θ ≤ Real.pi / 36)
    {φ : ℝ → ℂ} (hp : Function.Periodic φ 1)
    (hU : ∀ v ∈ Icc (0 : ℝ) (1 / 3), φ v = 3 * v * (Real.cos θ + Real.sin θ * I))
    (hB : ∀ v ∈ Icc (1 / 3 : ℝ) (2 / 3), φ v = Real.cos θ + (3 - 6 * v) * Real.sin θ * I)
    (hL : ∀ v ∈ Icc (2 / 3 : ℝ) 1, φ v = (3 - 3 * v) * (Real.cos θ - Real.sin θ * I)) :
    (Real.sin θ * Real.cos θ / 2 ≤ neckWidth (1 / 4) φ ∧
      neckWidth (1 / 4) φ ≤ Real.sin θ / 2) ∧
    (∀ a b, IsNeckPair (1 / 4) φ a b → ‖φ a - φ b‖ ≤ Real.sin θ / 2 → (φ a).re ≤ 1 / 4) ∧
    ∀ z w : ℂ, w ≠ 0 → z + w ∈ range φ → z + I * w ∈ range φ → z - w ∈ range φ →
      z - I * w ∈ range φ → (z + w).re = Real.cos θ ∨ (z + I * w).re = Real.cos θ ∨
        (z - w).re = Real.cos θ ∨ (z - I * w).re = Real.cos θ :=
  have h := cos_sin_of_small hθ hθ5
  thin_triangle_generic h.1 h.2.1 h.2.2.1 h.2.2.2 hp hU hB hL

end InscribedSquare
