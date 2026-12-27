import MathLibrary.Analysis.WhitneyGapGeometry
import Mathlib.Tactic.Linarith

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set MathLibrary.Analysis.Whitney

private theorem le_left_or_right_le_of_mem {E : Set ℝ} (g : Gap E) {p : ℝ} (hp : p ∈ E) :
    p ≤ g.left ∨ g.right ≤ p := by
  by_contra! h
  exact Set.disjoint_left.mp g.disjoint h hp

/-- The closest point in the closed set from a bounded gap can be chosen
as one of its two actual endpoints. -/
theorem exists_nearest_gap_endpoint {E : Set ℝ} (g : Gap E) {x : ℝ}
    (hx : x ∈ Ioo g.left g.right) :
    ∃ q ∈ E, (q = g.left ∨ q = g.right) ∧ ∀ p ∈ E, |x - q| ≤ |x - p| := by
  have hDistLeft (p : ℝ) (hp : p ≤ g.left) : |x - g.left| ≤ |x - p| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le),
      abs_of_nonneg (sub_nonneg.mpr (hp.trans hx.1.le))]
    linarith
  have hDistRight (p : ℝ) (hp : g.right ≤ p) : |x - g.right| ≤ |x - p| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.le.trans hp))]
    linarith
  by_cases hNear : |x - g.left| ≤ |x - g.right|
  · refine ⟨g.left, g.left_mem, Or.inl rfl, fun p hp => ?_⟩
    rcases le_left_or_right_le_of_mem g hp with hLeft | hRight
    · exact hDistLeft p hLeft
    · exact hNear.trans (hDistRight p hRight)
  · refine ⟨g.right, g.right_mem, Or.inr rfl, fun p hp => ?_⟩
    rcases le_left_or_right_le_of_mem g hp with hLeft | hRight
    · exact (le_of_not_ge hNear).trans (hDistLeft p hLeft)
    · exact hDistRight p hRight

/-- On the left exterior interval the minimum of the compact set is nearest. -/
theorem abs_sub_leftmost_le {E : Set ℝ} {a x p : ℝ}
    (ha : IsLeast E a) (hx : x < a) (hp : p ∈ E) : |x - a| ≤ |x - p| := by
  have h := ha.2 hp
  rw [abs_of_nonpos (sub_nonpos.mpr hx.le), abs_of_nonpos (sub_nonpos.mpr (hx.le.trans h))]
  linarith

/-- On the right exterior interval the maximum of the compact set is nearest. -/
theorem abs_sub_rightmost_le {E : Set ℝ} {b x p : ℝ}
    (hb : IsGreatest E b) (hx : b < x) (hp : p ∈ E) : |x - b| ≤ |x - p| := by
  have h := hb.2 hp
  rw [abs_of_nonneg (sub_nonneg.mpr hx.le), abs_of_nonneg (sub_nonneg.mpr (h.trans hx.le))]
  linarith

/-- Each point outside a compact set lies in one exterior interval or a bounded gap. -/
theorem compact_complement_gap_cases {E : Set ℝ} (hE : IsCompact E)
    {a b x : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (hx : x ∉ E) :
    x < a ∨ b < x ∨ ∃ g : Gap E, x ∈ Ioo g.left g.right := by
  rcases lt_trichotomy x a with h | rfl | hax
  · exact Or.inl h
  · exact (hx ha.1).elim
  rcases lt_trichotomy x b with hxb | rfl | h
  · exact Or.inr (Or.inr (exists_gap hE ha.1 hb.1 hax hxb hx).exists)
  · exact (hx hb.1).elim
  · exact Or.inr (Or.inl h)

/-- Comparing a nearest endpoint with an arbitrary point of the closed set
costs at most twice the distance from the point being extended. -/
theorem abs_sub_nearest_le_two_mul {q p x : ℝ} (hNear : |x - q| ≤ |x - p|) :
    |q - p| ≤ 2 * |x - p| := by
  have hTriangle := abs_add_le (q - x) (x - p)
  rw [show q - x + (x - p) = q - p by ring, abs_sub_comm q x] at hTriangle
  linarith only [hTriangle, hNear]

end MathLibrary.Analysis.WhitneyFiniteOrder
