import Mathlib.MeasureTheory.Measure.Hausdorff

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal NNReal MeasureTheory

/-- Pushing an actual diameter-cutoff cover through a positive-constant
Lipschitz map multiplies the cutoff by the Lipschitz constant and the cost
by its power, for arbitrary covering sets.

Math Workspace anchor: h-a88b1f498c303b48
-/
theorem hausdorff_pre_image_le_of_lipschitzOnWith
    {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {L : ℝ≥0} (hL : 0 < L) {f : X → Y} {E : Set X} (hf : LipschitzOnWith L f E)
    {s : ℝ} (hs : 0 ≤ s) (δ : ℝ≥0∞) :
    OuterMeasure.mkMetric'.pre (fun U : Set Y => ediam U ^ s) ((L : ℝ≥0∞) * δ) (f '' E) ≤
      (L : ℝ≥0∞) ^ s * OuterMeasure.mkMetric'.pre (fun U : Set X => ediam U ^ s) δ E := by
  have hL0 : (L : ℝ≥0∞) ^ s ≠ 0 := by simp [hL.ne']
  have hLtop : (L : ℝ≥0∞) ^ s ≠ ∞ := by simp [hs]
  have hdiam (U : Set X) : ediam (f '' (U ∩ E)) ≤ (L : ℝ≥0∞) * ediam U := by
    simpa only [NNReal.coe_one, ENNReal.rpow_one] using hf.holderOnWith.ediam_image_inter_le U
  simp only [OuterMeasure.mkMetric'.pre, OuterMeasure.boundedBy_apply, extend,
    ENNReal.mul_iInf_of_ne hL0 hLtop, ← ENNReal.tsum_mul_left]
  refine iInf₂_mono' fun U hCover => ⟨fun j => f '' (U j ∩ E), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hCover hx)
    exact mem_iUnion.2 ⟨j, mem_image_of_mem f ⟨hj, hx⟩⟩
  · refine ENNReal.tsum_le_tsum fun j => iSup_le fun hNE => ?_
    have hSource : (U j).Nonempty := (image_nonempty.1 hNE).mono inter_subset_left
    by_cases hCutoff : ediam (U j) ≤ δ
    · have hImageCutoff : ediam (f '' (U j ∩ E)) ≤ (L : ℝ≥0∞) * δ :=
        (hdiam (U j)).trans (by gcongr)
      simp only [ciSup_pos hSource, iInf_pos hCutoff, iInf_pos hImageCutoff]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hs]
      exact ENNReal.rpow_le_rpow (hdiam (U j)) hs
    · simp [hSource, hCutoff, hL0]

end MathLibrary.GeometricMeasureTheory
