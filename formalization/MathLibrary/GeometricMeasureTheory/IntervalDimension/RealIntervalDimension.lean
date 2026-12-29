import MathLibrary.GeometricMeasureTheory.RealIntervals.RealIntervalContent
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- A nondegenerate real interval has dimension one and the stated outer measures
on both sides of the critical exponent.

Math Workspace anchor: h-bb9e734a013d5485
-/
theorem real_interval_dimension_and_measure_cutoffs {I : Set ℝ} (hI : OrdConnected I)
    (hTwo : ∃ x ∈ I, ∃ y ∈ I, x ≠ y) :
    dimH I = 1 ∧
      (∀ s : ℝ, 0 ≤ s → s < 1 → μH[s] I = ∞) ∧
      (∀ s : ℝ, 1 < s → μH[s] I = 0) ∧ μH[1] I = ediam I := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hTwo
  have hOpen : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, Ioo_subset_Icc_self.trans (hI.out hx hy)⟩
    · exact ⟨y, x, h, Ioo_subset_Icc_self.trans (hI.out hy hx)⟩
  obtain ⟨a, b, hab, hCover⟩ := hOpen
  have hInterior : (interior I).Nonempty :=
    (nonempty_Ioo.2 hab).mono (interior_maximal hCover isOpen_Ioo)
  have hDim : dimH I = 1 := by
    simpa only [Module.finrank_self, Nat.cast_one] using Real.dimH_of_nonempty_interior hInterior
  refine ⟨hDim, ?_, ?_, (real_interval_hausdorff_one_content_and_measure hI
    (show (0 : ℝ≥0∞) < 1 from zero_lt_one)).2⟩
  · intro s hs hOne
    lift s to ℝ≥0 using hs
    apply hausdorffMeasure_of_lt_dimH
    rw [hDim]
    exact_mod_cast hOne
  · intro s hOne
    lift s to ℝ≥0 using zero_le_one.trans hOne.le
    apply hausdorffMeasure_of_dimH_lt
    rw [hDim]
    exact_mod_cast hOne

/-- Removing the rational points from the real unit interval preserves its
one-dimensional Hausdorff outer measure and dimension.

Math Workspace anchor: h-7c8978bfe5b262b5
-/
theorem hausdorffMeasure_dimH_unitInterval_diff_rat :
    μH[1] (Icc (0 : ℝ) 1 \ range ((↑) : ℚ → ℝ)) = 1 ∧
    dimH (Icc (0 : ℝ) 1 \ range ((↑) : ℚ → ℝ)) = 1 := by
  let S := Icc (0 : ℝ) 1 \ range ((↑) : ℚ → ℝ)
  have hCount : (range ((↑) : ℚ → ℝ)).Countable := countable_range _
  have hNull : μH[1] (range ((↑) : ℚ → ℝ)) = 0 :=
    hausdorffMeasure_of_dimH_lt (d := 1) (by
      rw [hCount.dimH_zero, ENNReal.coe_one]
      exact zero_lt_one)
  have hMeasure : μH[1] S = 1 := by
    rw [show S = Icc (0 : ℝ) 1 \ range ((↑) : ℚ → ℝ) from rfl, measure_diff_null hNull,
      hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  refine ⟨hMeasure, ?_⟩
  have hPositive : μH[((1 : ℝ≥0) : ℝ)] S ≠ 0 := by
    rw [NNReal.coe_one, hMeasure]
    exact one_ne_zero
  have hFinite : μH[((1 : ℝ≥0) : ℝ)] S ≠ ∞ := by
    rw [NNReal.coe_one, hMeasure]
    exact ENNReal.one_ne_top
  simpa only [ENNReal.coe_one] using dimH_of_hausdorffMeasure_ne_zero_ne_top hPositive hFinite

end MathLibrary.GeometricMeasureTheory
