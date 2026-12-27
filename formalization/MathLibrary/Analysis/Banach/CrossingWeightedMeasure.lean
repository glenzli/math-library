import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

namespace MathLibrary.Analysis.CrossingWeightedMeasure

open Set MeasureTheory
open scoped ENNReal

/-- Open-interval masses identify the pushed-forward finite measure and give the
weighted integral formula for every nonnegative Borel weight. In particular, the
density measure on the target is finite. -/
theorem map_and_lintegral_eq_of_Ioo {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {N : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hN : Measurable N)
    (hIntervals : ∀ c d : ℝ, c < d → μ (f ⁻¹' Ioo c d) = ∫⁻ y in Ioo c d, N y) :
    μ.map f = volume.withDensity N ∧ IsFiniteMeasure (volume.withDensity N) ∧
      ∀ w : ℝ → ℝ≥0∞, Measurable w → (∫⁻ t, w (f t) ∂μ) = ∫⁻ y, w y * N y := by
  have hMap : μ.map f = volume.withDensity N := by
    apply Real.measure_ext_Ioo_rat
    intro c d
    by_cases hcd : (c : ℝ) < d
    · rw [Measure.map_apply_of_aemeasurable hf measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo]
      exact hIntervals c d hcd
    · simp only [Ioo_eq_empty hcd, measure_empty]
  have hFinite : IsFiniteMeasure (volume.withDensity N) := by
    rw [← hMap]
    infer_instance
  refine ⟨hMap, hFinite, ?_⟩
  intro w hw
  calc
    (∫⁻ t, w (f t) ∂μ) = ∫⁻ y, w y ∂μ.map f := (lintegral_map' hw.aemeasurable hf).symm
    _ = ∫⁻ y, w y ∂volume.withDensity N := by rw [hMap]
    _ = ∫⁻ y, w y * N y := by
      simpa only [Pi.mul_apply, mul_comm] using lintegral_withDensity_eq_lintegral_mul volume hN hw

/-- For an absolutely continuous real curve, the open-interval crossing masses
suffice for the measure and weighted integral identities with density `|deriv f|`. -/
theorem map_and_weighted_deriv_lintegral_eq_of_Ioo {a b : ℝ} {f : ℝ → ℝ} {N : ℝ → ℝ≥0∞}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) (hN : Measurable N)
    (hIntervals : ∀ c d : ℝ, c < d →
      (∫⁻ t in Icc a b ∩ (f ⁻¹' Ioo c d), ENNReal.ofReal |deriv f t|) = ∫⁻ y in Ioo c d, N y) :
    ((volume.restrict (Icc a b)).withDensity (fun t => ENNReal.ofReal |deriv f t|)).map f =
      volume.withDensity N ∧ IsFiniteMeasure (volume.withDensity N) ∧
      ∀ w : ℝ → ℝ≥0∞, Measurable w →
        (∫⁻ t in Icc a b, w (f t) * ENNReal.ofReal |deriv f t|) = ∫⁻ y, w y * N y := by
  let base : Measure ℝ := volume.restrict (Icc a b)
  let density (t : ℝ) := ENNReal.ofReal |deriv f t|
  let μ := base.withDensity density
  have hfCont : ContinuousOn f (Icc a b) := by
    simpa only [uIcc_of_le hab] using hf.continuousOn
  have hfAE : AEMeasurable f base :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hfCont.restrict.measurable
  have hDeriv : Integrable (fun t => |deriv f t|) base :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf.intervalIntegrable_deriv.abs
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hDeriv.hasFiniteIntegral
  have hDensity : AEMeasurable density base :=
    ENNReal.measurable_ofReal.comp_aemeasurable hDeriv.aestronglyMeasurable.aemeasurable
  have hPreimage (c d : ℝ) (hcd : c < d) : μ (f ⁻¹' Ioo c d) = ∫⁻ y in Ioo c d, N y := by
    change base.withDensity density (f ⁻¹' Ioo c d) = _
    rw [withDensity_apply', Measure.restrict_restrict' measurableSet_Icc, inter_comm]
    exact hIntervals c d hcd
  obtain ⟨hMap, hFinite, hWeighted⟩ := map_and_lintegral_eq_of_Ioo
    (hfAE.mono' (withDensity_absolutelyContinuous base density)) hN hPreimage
  refine ⟨hMap, hFinite, ?_⟩
  intro w hw
  calc
    (∫⁻ t in Icc a b, w (f t) * ENNReal.ofReal |deriv f t|) =
        ∫⁻ t, density t * w (f t) ∂base := lintegral_congr (fun _ => mul_comm _ _)
    _ = ∫⁻ t, w (f t) ∂μ :=
      (lintegral_withDensity_eq_lintegral_mul₀ hDensity (hw.comp_aemeasurable hfAE)).symm
    _ = ∫⁻ y, w y * N y := hWeighted w hw

end MathLibrary.Analysis.CrossingWeightedMeasure
