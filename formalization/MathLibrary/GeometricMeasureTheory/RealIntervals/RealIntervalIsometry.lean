import MathLibrary.GeometricMeasureTheory.RealIntervals.RealIntervalContent

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal

local notation "pre" => OuterMeasure.mkMetric'.pre

/-- Isometries preserve the actual finite-cutoff covering cost at exponent one.

Math Workspace anchor: h-d679f26f0ae21982
-/
theorem hausdorff_one_content_isometry_image {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (δ : ℝ≥0∞) (E : Set X) :
    pre (fun U : Set Y => ediam U ^ (1 : ℝ)) δ (f '' E) =
      pre (fun U : Set X => ediam U ^ (1 : ℝ)) δ E := by
  simp only [ENNReal.rpow_one]
  have hComap : OuterMeasure.comap f (pre (fun U : Set Y => ediam U) δ) =
      pre (fun U : Set X => ediam U) δ := by
    simp only [OuterMeasure.mkMetric'.pre]
    rw [OuterMeasure.comap_boundedBy _ (Or.inl ?_)]
    · congr with U : 1
      apply extend_congr <;> simp [hf.ediam_image]
    · intro S T h
      simp only [MeasureTheory.extend, le_iInf_iff]
      intro hT
      exact (iInf_le _ ((ediam_mono h).trans hT)).trans (ediam_mono h)
  exact congrArg (fun μ : OuterMeasure X => μ E) hComap

private theorem hausdorff_one_outer_isometry_range {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {f : X → Y} (hf : Isometry f) :
    (OuterMeasure.mkMetric fun d => d ^ (1 : ℝ)) (range f) =
      (OuterMeasure.mkMetric fun d => d ^ (1 : ℝ)) (univ : Set X) := by
  have hMono : Monotone (fun d : ℝ≥0∞ => d ^ (1 : ℝ)) := by
    simp only [ENNReal.rpow_one]
    exact monotone_id
  simpa only [OuterMeasure.comap_apply, image_univ] using
    congrArg (fun m : OuterMeasure X => m (univ : Set X))
      (OuterMeasure.isometry_comap_mkMetric _ hf (Or.inl hMono))

/-- An isometric copy of a real interval has the same length at every positive
cutoff and for the limiting outer measure. The map's domain is the interval itself.

Math Workspace anchor: h-d679f26f0ae21982
-/
theorem real_interval_isometric_image_hausdorff_one {Y : Type*} [EMetricSpace Y]
    {I : Set ℝ} (hI : OrdConnected I) {f : I → Y} (hf : Isometry f)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    pre (fun U : Set Y => ediam U ^ (1 : ℝ)) δ (range f) = ediam I ∧
    (OuterMeasure.mkMetric fun d => d ^ (1 : ℝ)) (range f) = ediam I := by
  have hSource := real_interval_hausdorff_one_content_and_measure hI hδ
  have hVal : Isometry (Subtype.val : I → ℝ) := isometry_subtype_coe
  have hFixed := hausdorff_one_content_isometry_image hVal δ (univ : Set I)
  rw [image_univ, Subtype.range_coe] at hFixed
  have hFixedImage := hausdorff_one_content_isometry_image hf δ (univ : Set I)
  rw [image_univ] at hFixedImage
  refine ⟨hFixedImage.trans (hFixed.symm.trans hSource.1), ?_⟩
  have hReal := hausdorff_one_outer_isometry_range hVal
  rw [Subtype.range_coe] at hReal
  simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric] at hSource
  exact (hausdorff_one_outer_isometry_range hf).trans (hReal.symm.trans hSource.2)

end MathLibrary.GeometricMeasureTheory
