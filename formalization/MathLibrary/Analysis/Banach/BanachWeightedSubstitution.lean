import MathLibrary.Analysis.Banach.BanachIndicatrix
import MathLibrary.Analysis.Banach.ClippedDerivative
import MathLibrary.Analysis.Banach.ClippedLevelMultiplicity
import MathLibrary.Analysis.Banach.CrossingWeightedMeasure
import MathLibrary.Analysis.Banach.RealAbsoluteContinuousVariation

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal

private theorem clipped_variation_eq_lintegral_inside_band {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c < d) (hf : AbsolutelyContinuousOnInterval f a b) :
    eVariationOn (fun t => max c (min d (f t))) (Icc a b) =
      ∫⁻ t in Icc a b ∩ (f ⁻¹' Ioo c d), ENNReal.ofReal |deriv f t| := by
  let C (t : ℝ) := max c (min d (f t))
  let band := f ⁻¹' Ioo c d
  obtain ⟨hC, hDerivative⟩ := real_clip_absolutelyContinuous_and_ae_abs_deriv hab hcd hf
  change AbsolutelyContinuousOnInterval C a b at hC
  change ∀ᵐ t ∂volume.restrict (Ioo a b), |deriv C t| = band.indicator (fun s => |deriv f s|) t
    at hDerivative
  have hDerivativeClosed : ∀ᵐ t ∂volume.restrict (Icc a b),
      |deriv C t| = band.indicator (fun s => |deriv f s|) t := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  have hfContinuous : ContinuousOn f (Icc a b) := by
    simpa only [uIcc_of_le hab] using hf.continuousOn
  have hfMeasurable : AEMeasurable f (volume.restrict (Icc a b)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hfContinuous.restrict.measurable
  have bandNullMeasurable : NullMeasurableSet band (volume.restrict (Icc a b)) :=
    hfMeasurable.nullMeasurableSet_preimage measurableSet_Ioo
  have hIntegrable : Integrable (fun t => |deriv C t|) (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hC.intervalIntegrable_deriv.abs
  change eVariationOn C (Icc a b) = ∫⁻ t in Icc a b ∩ band, ENNReal.ofReal |deriv f t|
  calc
    eVariationOn C (Icc a b) = ENNReal.ofReal (∫ t in a..b, |deriv C t|) :=
      real_eVariationOn_eq_integral_abs_deriv hab hC
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal |deriv C t| := by
      rw [intervalIntegral.integral_of_le hab]
      change ENNReal.ofReal (∫ t, |deriv C t| ∂volume.restrict (Ioc a b)) = _
      rw [restrict_Ioc_eq_restrict_Icc]
      exact ofReal_integral_eq_lintegral_ofReal hIntegrable (.of_forall fun _ => abs_nonneg _)
    _ = ∫⁻ t in Icc a b, band.indicator (fun s => ENNReal.ofReal |deriv f s|) t := by
      apply lintegral_congr_ae
      filter_upwards [hDerivativeClosed] with t ht
      rw [ht]
      by_cases hInside : t ∈ band <;> simp only [hInside, indicator_of_mem, indicator_of_notMem,
        ENNReal.ofReal_zero, not_false_eq_true]
    _ = ∫⁻ t in Icc a b ∩ band, ENNReal.ofReal |deriv f t| := by
      rw [setLIntegral_indicator₀ _ bandNullMeasurable, inter_comm]

/-- The mass of an open target band is the integral of its full level-set multiplicity. -/
theorem banach_crossing_mass_Ioo {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    (∫⁻ t in Icc a b ∩ (f ⁻¹' Ioo c d), ENNReal.ofReal |deriv f t|) =
      ∫⁻ y in Ioo c d, (({t ∈ Icc a b | f t = y}).encard).toENNReal := by
  by_cases hcd : c < d
  · let C (t : ℝ) := max c (min d (f t))
    have hC : AbsolutelyContinuousOnInterval C a b :=
      (real_clip_absolutelyContinuous_and_ae_abs_deriv hab hcd hf).1
    have hCContinuous : ContinuousOn C (Icc a b) := by
      simpa only [uIcc_of_le hab] using hC.continuousOn
    calc
      _ = eVariationOn C (Icc a b) := (clipped_variation_eq_lintegral_inside_band hab hcd hf).symm
      _ = ∫⁻ y : ℝ, (({t ∈ Icc a b | C t = y}).encard).toENNReal :=
        (banach_indicatrix hab hCContinuous).2
      _ = _ := lintegral_clipped_level_multiplicity f a b hcd
  · simp [Ioo_eq_empty hcd]

/-- Banach's weighted substitution for an absolutely continuous real curve and any
nonnegative Borel weight. The multiplicity counts all level-set points and takes
value infinity on an infinite fiber.

Math Workspace anchor: h-684d833a1fe8deea One-dimensional weighted substitution with exact level multiplicity.
-/
theorem banach_weighted_substitution {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ t in Icc a b, w (f t) * ENNReal.ofReal |deriv f t|) =
      ∫⁻ y : ℝ, w y * (({t ∈ Icc a b | f t = y}).encard).toENNReal := by
  have hfContinuous : ContinuousOn f (Icc a b) := by
    simpa only [uIcc_of_le hab] using hf.continuousOn
  exact (CrossingWeightedMeasure.map_and_weighted_deriv_lintegral_eq_of_Ioo hab hf
    (measurable_level_multiplicity hfContinuous) (fun _ _ _ => banach_crossing_mass_Ioo hab hf)).2.2 w hw

end MathLibrary.Analysis
