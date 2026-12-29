import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- The concrete one-dimensional nonconvex open set in the exercise. -/
def disconnectedMinkowskiIntervals : Set ℝ := Ioo 0 1 ∪ Ioo 4 5

private theorem real_bounded_open_interval_add {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Ioo a b + Ioo c d = Ioo (a + c) (b + d) := by
  rw [Real.Ioo_eq_ball a b, Real.Ioo_eq_ball c d,
    ball_add_ball (by linarith : 0 < (b - a) / 2) (by linarith : 0 < (d - c) / 2), Real.ball_eq_Ioo]
  congr 1 <;> ring

/-- The whole middle interval comes from sums with a point in each branch. -/
theorem disconnected_interval_cross_sum : Ioo (0 : ℝ) 1 + Ioo 4 5 = Ioo 4 6 := by
  have h := real_bounded_open_interval_add (a := 0) (b := 1) (c := 4) (d := 5) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The actual unweighted Minkowski sum consists of three separate open intervals.

Math Workspace anchor: h-88fe9cbe8ce03585
-/
theorem disconnected_intervals_minkowski_sum :
    disconnectedMinkowskiIntervals + disconnectedMinkowskiIntervals = Ioo 0 2 ∪ Ioo 4 6 ∪ Ioo 8 10 := by
  have hLeft := real_bounded_open_interval_add (a := 0) (b := 1) (c := 0) (d := 1) (by norm_num) (by norm_num)
  have hRight := real_bounded_open_interval_add (a := 4) (b := 5) (c := 4) (d := 5) (by norm_num) (by norm_num)
  have hCross : Ioo (4 : ℝ) 5 + Ioo 0 1 = Ioo 4 6 := by rw [add_comm, disconnected_interval_cross_sum]
  norm_num at hLeft hRight
  rw [disconnectedMinkowskiIntervals, union_add, add_union, add_union, hLeft, hRight,
    disconnected_interval_cross_sum, hCross]
  ext x
  simp only [mem_union]
  tauto

/-- A dilation by two retains the two original branches. -/
theorem disconnected_intervals_double :
    (2 : ℝ) • disconnectedMinkowskiIntervals = Ioo 0 2 ∪ Ioo 8 10 := by
  rw [disconnectedMinkowskiIntervals, smul_set_union,
    LinearOrderedField.smul_Ioo (by norm_num : (0 : ℝ) < 2),
    LinearOrderedField.smul_Ioo (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Exactly the cross-branch interval is missing from the dilation.

Math Workspace anchor: h-88fe9cbe8ce03585
-/
theorem disconnected_intervals_minkowski_gap :
    (disconnectedMinkowskiIntervals + disconnectedMinkowskiIntervals) \
      ((2 : ℝ) • disconnectedMinkowskiIntervals) = Ioo 4 6 := by
  rw [disconnected_intervals_minkowski_sum, disconnected_intervals_double]
  ext x
  simp only [mem_diff, mem_union, mem_Ioo]
  constructor
  · rintro ⟨(hx | hx) | hx, hOutside⟩
    · exact False.elim (hOutside (Or.inl hx))
    · exact hx
    · exact False.elim (hOutside (Or.inr hx))
  · intro hx
    refine ⟨Or.inl (Or.inr hx), ?_⟩
    rintro (hLeft | hRight)
    · linarith [hx.1, hLeft.2]
    · linarith [hx.2, hRight.1]

/-- The set really is nonconvex, witnessed by the cross-branch excess. -/
theorem disconnected_minkowski_intervals_not_convex : ¬ Convex ℝ disconnectedMinkowskiIntervals := by
  intro hConvex
  have hSame : (2 : ℝ) • disconnectedMinkowskiIntervals =
      disconnectedMinkowskiIntervals + disconnectedMinkowskiIntervals := by
    convert hConvex.add_smul (p := 1) (q := 1) (by norm_num) (by norm_num) using 1 <;> norm_num
  have hMid : (5 : ℝ) ∈ (disconnectedMinkowskiIntervals + disconnectedMinkowskiIntervals) \
      ((2 : ℝ) • disconnectedMinkowskiIntervals) := by
    rw [disconnected_intervals_minkowski_gap]
    exact ⟨by norm_num, by norm_num⟩
  exact hMid.2 (by rw [hSame]; exact hMid.1)

/-- In dimension one the actual two input lengths are two, the sum set has
length six, and the volume-root lower bound is only four.

Math Workspace anchor: h-88fe9cbe8ce03585
-/
theorem disconnected_intervals_minkowski_volume :
    let K := disconnectedMinkowskiIntervals
    volume K = 2 ∧ volume (K + K) = 6 ∧ volume K + volume K < volume (K + K) := by
  dsimp only
  have hK : volume disconnectedMinkowskiIntervals = 2 := by
    have hDisj : Disjoint (Ioo (0 : ℝ) 1) (Ioo 4 5) := disjoint_left.2 fun _ hx hy =>
      by linarith [hx.2, hy.1]
    rw [disconnectedMinkowskiIntervals, measure_union hDisj measurableSet_Ioo]
    norm_num [Real.volume_Ioo]
  have hSum : volume (disconnectedMinkowskiIntervals + disconnectedMinkowskiIntervals) = 6 := by
    have hPair : Disjoint (Ioo (0 : ℝ) 2) (Ioo 4 6) := disjoint_left.2 fun _ hx hy =>
      by linarith [hx.2, hy.1]
    have hFar : Disjoint (Ioo (0 : ℝ) 2 ∪ Ioo 4 6) (Ioo 8 10) := by
      refine disjoint_left.2 ?_
      rintro x (hx | hx) hy <;> linarith [hx.2, hy.1]
    rw [disconnected_intervals_minkowski_sum, measure_union hFar measurableSet_Ioo,
      measure_union hPair measurableSet_Ioo]
    norm_num [Real.volume_Ioo]
  rw [hK, hSum]
  norm_num

end MathLibrary.GeometricMeasureTheory
