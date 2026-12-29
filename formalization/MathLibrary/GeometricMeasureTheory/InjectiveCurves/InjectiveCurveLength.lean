import MathLibrary.GeometricMeasureTheory.InjectiveCurves.CurveEndpointDistance
import MathLibrary.GeometricMeasureTheory.CurveVariation.ParametricVariation

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem partition_sum_le_hausdorffMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → X) {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b))
    {n : ℕ} {t : ℕ → ℝ} (ht : StrictMonoOn t (Iic n)) (ht₀ : t 0 = a) (htn : t n = b) :
    (∑ i ∈ Finset.range n, edist (f (t (i + 1))) (f (t i))) ≤ μH[1] (f '' Icc a b) := by
  letI : NoAtoms (μH[1] : Measure X) := Measure.noAtoms_hausdorff X zero_lt_one
  let A i := f '' Icc (t i) (t (i + 1))
  have hSub (i : ℕ) (hi : i ∈ Finset.range n) : Icc (t i) (t (i + 1)) ⊆ Icc a b := by
    have hi' : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [← ht₀, ← htn]
    exact Icc_subset_Icc (ht.monotoneOn (Nat.zero_le n) (i.le_succ.trans hi') (Nat.zero_le i))
      (ht.monotoneOn hi' (Nat.le_refl n) hi')
  have hSep {i j : ℕ} (hi : i ∈ Finset.range n) (hj : j ∈ Finset.range n) (hij : i < j) :
      (A i ∩ A j).Subsingleton := by
    dsimp only [A]
    rw [← hinj.image_inter (hSub i hi) (hSub j hj)]
    apply Set.Subsingleton.image
    intro x hx y hy
    have h := ht.monotoneOn ((Nat.succ_le_of_lt hij).trans (Nat.le_of_lt (Finset.mem_range.mp hj)))
      (Nat.le_of_lt (Finset.mem_range.mp hj)) (Nat.succ_le_of_lt hij)
    exact le_antisymm (hx.1.2.trans (h.trans hy.2.1)) (hy.1.2.trans (h.trans hx.2.1))
  have hSum : μH[1] (⋃ i ∈ Finset.range n, A i) = ∑ i ∈ Finset.range n, μH[1] (A i) := by
    apply measure_biUnion_finset₀
    · intro i hi j hj hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hSep hi hj h).measure_zero _
      · change μH[1] (A i ∩ A j) = 0
        rw [inter_comm]
        exact (hSep hj hi h).measure_zero _
    · intro i hi
      exact (isCompact_Icc.image_of_continuousOn (hf.mono (hSub i hi))).isClosed.measurableSet.nullMeasurableSet
  calc
    _ ≤ ∑ i ∈ Finset.range n, μH[1] (A i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      exact edist_endpoints_le_hausdorffMeasure_image_Icc f
        (ht.monotoneOn (i.le_succ.trans hi') hi' i.le_succ) (hf.mono (hSub i hi))
    _ = μH[1] (⋃ i ∈ Finset.range n, A i) := hSum.symm
    _ ≤ μH[1] (f '' Icc a b) := measure_mono (iUnion₂_subset fun i hi => image_mono (hSub i hi))

/-- The image of a continuous injective curve on a closed real interval has
Hausdorff length equal to its parameter variation, including infinite length.

Math Workspace anchor: h-2937fa4732316d0d
-/
theorem hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    μH[1] (f '' Icc a b) = eVariationOn f (Icc a b) := by
  refine le_antisymm (hausdorffMeasure_image_Icc_le_eVariationOn f hab hf) ?_
  rw [eVariationOn_Icc_eq_iSup_endpoint_partitions f a b]
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun ht₀ => iSup_le fun htn => ?_
  exact partition_sum_le_hausdorffMeasure f hf hinj ht ht₀ htn

end MathLibrary.GeometricMeasureTheory
