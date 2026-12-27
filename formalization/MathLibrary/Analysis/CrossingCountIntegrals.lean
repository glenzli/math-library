import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Topology.EMetricSpace.BoundedVariation

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped BigOperators ENNReal

/-- The integral of the strict crossing count of a finite list of consecutive
values is the sum of the absolute increments.

Math Workspace anchor: h-960f4d219f6236e1 Integral of the strict crossing count for a finite partition.
-/
theorem lintegral_strict_crossings_eq_sum_abs (f : ℝ → ℝ) (u : ℕ → ℝ) (n : ℕ) :
    (∫⁻ y : ℝ, ∑ i ∈ Finset.range n,
      (uIoo (f (u i)) (f (u (i + 1)))).indicator (1 : ℝ → ℝ≥0∞) y) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)|) := by
  classical
  have crossingSetMeasurable (i : ℕ) :
      MeasurableSet (uIoo (f (u i)) (f (u (i + 1)))) := measurableSet_Ioo
  rw [lintegral_finset_sum (Finset.range n)
      (f := fun i => (uIoo (f (u i)) (f (u (i + 1)))).indicator (1 : ℝ → ℝ≥0∞))
      (fun i _ => measurable_const.indicator (crossingSetMeasurable i)),
    ENNReal.ofReal_sum_of_nonneg (s := Finset.range n)
      (fun i _ => abs_nonneg (f (u (i + 1)) - f (u i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator_one (crossingSetMeasurable i), Real.volume_uIoo]

/-- On the parameter interval \([0,2]\), clipping at one gives a singleton
fiber at every level in \([0,1)\), an infinite fiber at one, and an empty fiber
at every other level. The multiplicity integral and total variation both
equal one.

Math Workspace anchor: h-5204f640e0b81dd0 Exact multiplicities, integral and variation for the clipped line.
-/
theorem plateau_fiber_count_integral_variation :
    let N : ℝ → ℕ∞ := fun y => ({t ∈ Icc (0 : ℝ) 2 | min t 1 = y}).encard
    (∀ y ∈ Ico (0 : ℝ) 1, N y = 1) ∧ N 1 = ⊤ ∧
      (∀ y ∉ Icc (0 : ℝ) 1, N y = 0) ∧
      (∫⁻ y : ℝ, (N y).toENNReal) = 1 ∧
      eVariationOn (fun t : ℝ => min t 1) (Icc (0 : ℝ) 2) = 1 := by
  let N : ℝ → ℕ∞ := fun y => ({t ∈ Icc (0 : ℝ) 2 | min t 1 = y}).encard
  change (∀ y ∈ Ico (0 : ℝ) 1, N y = 1) ∧ N 1 = ⊤ ∧
    (∀ y ∉ Icc (0 : ℝ) 1, N y = 0) ∧ (∫⁻ y : ℝ, (N y).toENNReal) = 1 ∧
    eVariationOn (fun t : ℝ => min t 1) (Icc (0 : ℝ) 2) = 1
  have belowPlateau (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) : N y = 1 := by
    have fiber : {t ∈ Icc (0 : ℝ) 2 | min t 1 = y} = {y} := by
      ext t
      change (t ∈ Icc (0 : ℝ) 2 ∧ min t 1 = y) ↔ t = y
      constructor
      · rintro ⟨_, hValue⟩
        by_cases ht : t ≤ 1
        · rwa [min_eq_left ht] at hValue
        · rw [min_eq_right (le_of_lt (lt_of_not_ge ht))] at hValue
          exact (hy.2.ne hValue.symm).elim
      · rintro rfl
        exact ⟨⟨hy.1, (hy.2.trans (by norm_num : (1 : ℝ) < 2)).le⟩,
          min_eq_left hy.2.le⟩
    change ({t ∈ Icc (0 : ℝ) 2 | min t 1 = y}).encard = 1
    rw [fiber, encard_singleton]
  have plateau : N 1 = ⊤ := by
    have fiber : {t ∈ Icc (0 : ℝ) 2 | min t 1 = 1} = Icc (1 : ℝ) 2 := by
      ext t
      change (t ∈ Icc (0 : ℝ) 2 ∧ min t 1 = 1) ↔ t ∈ Icc (1 : ℝ) 2
      constructor
      · rintro ⟨ht, hValue⟩
        exact ⟨hValue.symm.le.trans (min_le_left t 1), ht.2⟩
      · intro ht
        exact ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht.1, ht.2⟩, min_eq_right ht.1⟩
    change ({t ∈ Icc (0 : ℝ) 2 | min t 1 = 1}).encard = ⊤
    rw [fiber, encard_eq_top_iff]
    exact Icc_infinite (by norm_num)
  have outsideRange (y : ℝ) (hy : y ∉ Icc (0 : ℝ) 1) : N y = 0 := by
    have fiber : {t ∈ Icc (0 : ℝ) 2 | min t 1 = y} = ∅ := by
      ext t
      change (t ∈ Icc (0 : ℝ) 2 ∧ min t 1 = y) ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨ht, hValue⟩
      apply hy
      rw [← hValue]
      exact ⟨le_min ht.1 (by norm_num), min_le_right _ _⟩
    change ({t ∈ Icc (0 : ℝ) 2 | min t 1 = y}).encard = 0
    rw [fiber, encard_empty]
  have offPlateau :
      (fun y : ℝ => (N y).toENNReal) =ᵐ[volume] (Ico (0 : ℝ) 1).indicator 1 := by
    have avoidOne : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [avoidOne] with y hy
    by_cases hyIn : y ∈ Ico (0 : ℝ) 1
    · rw [belowPlateau y hyIn, indicator_of_mem hyIn]
      simp
    · have hyOut : y ∉ Icc (0 : ℝ) 1 := by
        intro hyClosed
        exact hyIn ⟨hyClosed.1, lt_of_le_of_ne hyClosed.2 hy⟩
      rw [outsideRange y hyOut, indicator_of_notMem hyIn]
      simp
  have integralMultiplicity : (∫⁻ y : ℝ, (N y).toENNReal) = 1 := by
    rw [lintegral_congr_ae offPlateau, lintegral_indicator_one measurableSet_Ico,
      Real.volume_Ico]
    norm_num
  have variation : eVariationOn (fun t : ℝ => min t 1) (Icc (0 : ℝ) 2) = 1 := by
    have monotoneClip : Monotone (fun t : ℝ => min t 1) :=
      fun _ _ h => min_le_min h le_rfl
    have zeroMem : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
    have twoMem : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
    apply le_antisymm
    · have upper := (monotoneClip.monotoneOn (Icc (0 : ℝ) 2)).eVariationOn_le zeroMem twoMem
      norm_num [min_def] at upper ⊢
      exact upper
    · have lower := eVariationOn.edist_le (fun t : ℝ => min t 1) twoMem zeroMem
      norm_num [edist_dist, Real.dist_eq, min_def] at lower ⊢
      exact lower
  exact ⟨belowPlateau, plateau, outsideRange, integralMultiplicity, variation⟩

end MathLibrary.Analysis
