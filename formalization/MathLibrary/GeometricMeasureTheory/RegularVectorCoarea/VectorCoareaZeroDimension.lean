import MathLibrary.GeometricMeasureTheory.VectorCoareaComplexSquare.ComplexSquareCoarea
import Mathlib.MeasureTheory.Measure.Count

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

private theorem measure_finset_of_unit_singletons {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (hOne : ∀ x : X, μ {x} = 1) (s : Finset X) :
    μ (s : Set X) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hDisjoint : Disjoint ({x} : Set X) (s : Set X) := disjoint_singleton_left.mpr hx
    rw [Finset.coe_insert, ← Set.singleton_union, measure_union hDisjoint s.measurableSet, hOne, ih,
      Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_comm]

/-- The normalized zero-dimensional Hausdorff measure in the (d=k) case is counting measure,
including its value on every infinite set.

Math Workspace anchor: h-b68fd9ede9ceb271
-/
theorem normalizedHausdorffMeasure_zero_eq_count {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : (normalizedHausdorffMeasure 0 : Measure X) = Measure.count := by
  have hOne (x : X) : (normalizedHausdorffMeasure 0 : Measure X) {x} = 1 := by
    rw [normalizedHausdorffMeasure_zero_eq_hausdorffMeasure, Measure.hausdorffMeasure_zero_singleton]
  ext s _
  by_cases hs : s.Finite
  · rw [← hs.coe_toFinset, measure_finset_of_unit_singletons _ hOne, Measure.count_apply_finset]
  · rw [Measure.count_apply_infinite hs]
    refine top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun n => ?_)
    obtain ⟨t, ht, hc⟩ := (show s.Infinite from hs).exists_subset_card_eq n
    rw [← hc, ← measure_finset_of_unit_singletons _ hOne t]
    exact measure_mono ht

end MathLibrary.GeometricMeasureTheory
