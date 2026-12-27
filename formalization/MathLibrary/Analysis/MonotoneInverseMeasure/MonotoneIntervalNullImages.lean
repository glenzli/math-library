import MathLibrary.Analysis.MonotoneInverseMeasure.MonotoneIntervalDecomposition
import MathLibrary.Analysis.MonotoneInverse.MonotoneAbsoluteContinuityFromTotal

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.Analysis

private theorem monotoneIntervalMeasure_full_source_mass {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    monotoneIntervalMeasure hab hf hm (Icc a b) = ENNReal.ofReal (f b - f a) := by
  rw [monotoneIntervalMeasure_apply hab hf hm Subset.rfl,
    hf.image_Icc_of_monotoneOn hab hm.monotoneOn, Real.volume_Icc]

private theorem monotoneIntervalMeasure_source_complement_zero {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    monotoneIntervalMeasure hab hf hm (Icc a b)ᶜ = 0 := by
  rw [measure_compl measurableSet_Icc
    (by rw [monotoneIntervalMeasure_full_source_mass]; exact ENNReal.ofReal_ne_top),
    monotoneIntervalMeasure_univ, monotoneIntervalMeasure_full_source_mass, tsub_self]

/-- The total mass of the canonical singular part is precisely the increment left over
from the integral of the ordinary derivative. -/
theorem monotoneIntervalMeasure_singularPart_total {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    let ν := monotoneIntervalMeasure hab hf hm
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    (ν.singularPart μ univ).toReal = f b - f a - ∫ x in a..b, deriv f x := by
  let ν := monotoneIntervalMeasure hab hf hm
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let τ := ν.singularPart μ
  change (τ univ).toReal = f b - f a - ∫ x in a..b, deriv f x
  have hMonoU : MonotoneOn f (uIcc a b) := by simpa only [uIcc_of_le hab] using hm.monotoneOn
  have hInc : 0 ≤ f b - f a := sub_nonneg.mpr (hm.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  have hBounds := hMonoU.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le hInc] at hBounds
  have hτLe : τ ≤ ν := Measure.singularPart_le _ _
  have hτNull : τ (Icc a b)ᶜ = 0 :=
    hτLe.absolutelyContinuous (monotoneIntervalMeasure_source_complement_zero hab hf hm)
  have hτMass : τ (Icc a b) = τ univ := by
    simpa only [univ_inter, ← compl_eq_univ_diff, hτNull, add_zero] using
      (measure_inter_add_diff (μ := τ) univ (measurableSet_Icc (a := a) (b := b)))
  have hτFinite : τ univ ≠ ∞ := ne_of_lt <|
    (Measure.le_iff'.mp hτLe univ).trans_lt (by rw [monotoneIntervalMeasure_univ]; exact ENNReal.ofReal_lt_top)
  have hSplit : ν (Icc a b) = ENNReal.ofReal (∫ x in Icc a b, deriv f x) + τ (Icc a b) :=
    monotoneIntervalMeasure_apply_eq_integral_add_singularPart hab hf hm Subset.rfl measurableSet_Icc
  change monotoneIntervalMeasure hab hf hm (Icc a b) = _ at hSplit
  rw [monotoneIntervalMeasure_full_source_mass, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, hτMass] at hSplit
  have hReal := congrArg ENNReal.toReal hSplit
  rw [ENNReal.toReal_ofReal hInc, ENNReal.toReal_add ENNReal.ofReal_ne_top hτFinite,
    ENNReal.toReal_ofReal hBounds.1] at hReal
  linarith

/-- A strictly increasing continuous function on a compact interval is absolutely
continuous exactly when its image-length measure has no singular part.

Math Workspace anchor: h-e84ef622893911a7
-/
theorem monotoneInterval_absolutelyContinuous_iff_singularPart_eq_zero
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b ↔
      (monotoneIntervalMeasure hab hf hm).singularPart (volume.restrict (Icc a b)) = 0 := by
  let ν := monotoneIntervalMeasure hab hf hm
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  change AbsolutelyContinuousOnInterval f a b ↔ ν.singularPart μ = 0
  haveI : IsFiniteMeasure ν := ⟨by
    change monotoneIntervalMeasure hab hf hm univ < ∞
    rw [monotoneIntervalMeasure_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hZero : (ν.singularPart μ univ).toReal = 0 ↔ ν.singularPart μ = 0 := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _), Measure.measure_univ_eq_zero]
  have hMass : (ν.singularPart μ univ).toReal = f b - f a - ∫ x in a..b, deriv f x :=
    monotoneIntervalMeasure_singularPart_total hab hf hm
  rw [absolutelyContinuousOnInterval_iff_integral_deriv_eq_sub_of_monotoneOn hab hm.monotoneOn,
    ← hZero, hMass]
  constructor <;> intro h <;> linarith

/-- The singular part vanishes exactly when every Borel null subset of the source
interval has a Lebesgue-null image.

Math Workspace anchor: h-e84ef622893911a7
-/
theorem monotoneInterval_singularPart_eq_zero_iff_image_null
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    (monotoneIntervalMeasure hab hf hm).singularPart (volume.restrict (Icc a b)) = 0 ↔
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc a b → volume E = 0 → volume (f '' E) = 0 := by
  let ν := monotoneIntervalMeasure hab hf hm
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  change ν.singularPart μ = 0 ↔ _
  constructor
  · intro h E hMeas hSub hNull
    have hSplit : ν = μ.withDensity (fun x => ENNReal.ofReal (deriv f x)) + ν.singularPart μ :=
      (monotoneIntervalMeasure_lebesgueDecomposition hab hf hm).2.2
    have hAC : ν ≪ μ := by
      rw [h, add_zero] at hSplit
      rw [hSplit]
      exact withDensity_absolutelyContinuous _ _
    rw [← monotoneIntervalMeasure_apply hab hf hm hSub]
    apply hAC
    rw [Measure.restrict_apply hMeas, inter_eq_left.mpr hSub, hNull]
  · intro h
    apply Measure.singularPart_eq_zero_of_ac
    apply Measure.AbsolutelyContinuous.mk
    intro E hMeas hNull
    have hSupport : ν.restrict (Icc a b) = ν :=
      Measure.restrict_eq_self_of_ae_mem
        (ae_iff.mpr (monotoneIntervalMeasure_source_complement_zero hab hf hm))
    have hNullSub : volume (E ∩ Icc a b) = 0 := by
      simpa only [μ, Measure.restrict_apply hMeas] using hNull
    rw [← hSupport, Measure.restrict_apply hMeas,
      monotoneIntervalMeasure_apply hab hf hm inter_subset_right]
    exact h _ (hMeas.inter measurableSet_Icc) inter_subset_right hNullSub

end MathLibrary.Analysis
