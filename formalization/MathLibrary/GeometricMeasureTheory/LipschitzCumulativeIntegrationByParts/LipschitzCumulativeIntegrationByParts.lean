import MathLibrary.GeometricMeasureTheory.LipschitzCumulativeIntegrationByParts.RealCumulativeLipschitzPositive
import MathLibrary.GeometricMeasureTheory.LipschitzCumulativeIntegrationByParts.RealCumulativeLipschitzDerivative
import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeFlatNorm.RealCumulativeMeasureCore
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral

/-! # Integration by parts for a real signed measure and a Lipschitz test -/

open Filter MeasureTheory Set
open scoped NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Jordan decomposition and the zero total mass remove the endpoint term
in the Fubini formula for a genuine interval primitive. -/
theorem real_signed_cumulative_of_primitive {s : SignedMeasure ℝ} {a b : ℝ}
    (hCarrier : s.totalVariation (Icc a b)ᶜ = 0) (hZero : s univ = 0)
    {f g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b))
    (hFTC : ∀ x ∈ Icc a b, (∫ t in Icc x b, g t) = f b - f x) :
    bvSignedTestIntegral s f = -(∫ t, realSignedCumulative s t * g t) := by
  let p := s.toJordanDecomposition.posPart
  let n := s.toJordanDecomposition.negPart
  have hBoth : p (Icc a b)ᶜ + n (Icc a b)ᶜ = 0 := by
    simpa only [SignedMeasure.totalVariation, Measure.add_apply, p, n] using hCarrier
  have hSupport : p (Icc a b)ᶜ = 0 ∧ n (Icc a b)ᶜ = 0 := by simpa using hBoth
  have hMass : p.real univ - n.real univ = 0 := by
    calc
      _ = s.toJordanDecomposition.toSignedMeasure univ :=
        (Measure.toSignedMeasure_sub_apply MeasurableSet.univ).symm
      _ = s univ := by rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
      _ = _ := hZero
  have hPos := real_positive_measure_cumulative_of_primitive hSupport.1 hg hFTC
  have hNeg := real_positive_measure_cumulative_of_primitive hSupport.2 hg hFTC
  have hSplit : (∫ t in Icc a b, realSignedCumulative s t * g t) =
      (∫ t in Icc a b, p.real (Iic t) * g t) - (∫ t in Icc a b, n.real (Iic t) * g t) := by
    calc
      _ = ∫ t in Icc a b, p.real (Iic t) * g t - n.real (Iic t) * g t := by
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [real_signed_cumulative_eq_jordan, sub_mul]
      _ = _ := integral_sub hPos.2.1 hNeg.2.1
  have hWhole : (∫ t, realSignedCumulative s t * g t) =
      ∫ t in Icc a b, realSignedCumulative s t * g t := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
    · have hOutside : t ∉ Ico a b := fun h => ht ⟨h.1, h.2.le⟩
      rw [indicator_of_notMem ht, real_signed_cumulative_zero_outside_Ico hCarrier hZero hOutside, zero_mul]
  calc
    _ = (∫ x, f x ∂p) - (∫ x, f x ∂n) := rfl
    _ = (p.real univ * f b - ∫ t in Icc a b, p.real (Iic t) * g t) -
        (n.real univ * f b - ∫ t in Icc a b, n.real (Iic t) * g t) := by
      rw [hPos.2.2, hNeg.2.2]
    _ = (p.real univ - n.real univ) * f b -
        ((∫ t in Icc a b, p.real (Iic t) * g t) - (∫ t in Icc a b, n.real (Iic t) * g t)) := by ring
    _ = _ := by rw [hMass, zero_mul, zero_sub, ← hSplit, ← hWhole]

/-- The cumulative formula holds for a Lipschitz test through its derivative almost everywhere.

Math Workspace anchor: h-fe85d1475a4a5ca8
-/
theorem real_signed_cumulative_integration_by_parts_lipschitz {s : SignedMeasure ℝ} {a b : ℝ}
    (hCarrier : s.totalVariation (Icc a b)ᶜ = 0) (hZero : s univ = 0)
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    bvSignedTestIntegral s φ = -(∫ t, realSignedCumulative s t * deriv φ t) := by
  by_cases hab : a ≤ b
  · obtain ⟨hIntegrable, hFTC⟩ := lipschitz_real_interval_derivative_ftc hφ hab
    exact real_signed_cumulative_of_primitive hCarrier hZero hIntegrable hFTC
  · have hEmpty : Icc a b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ht => hab (ht.1.trans ht.2)
    apply real_signed_cumulative_of_primitive hCarrier hZero
    · simp [hEmpty]
    · simp [hEmpty]

end MathLibrary.GeometricMeasureTheory
