import MathLibrary.Analysis.MonotoneInverseMeasure.MonotoneIntervalMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

open MeasureTheory Set

namespace MathLibrary.Analysis

private theorem monotoneIntervalMeasure_compl_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    monotoneIntervalMeasure hab hf hm (Icc a b)ᶜ = 0 := by
  have hMass : monotoneIntervalMeasure hab hf hm (Icc a b) = ENNReal.ofReal (f b - f a) := by
    rw [monotoneIntervalMeasure_apply hab hf hm Subset.rfl,
      hf.image_Icc_of_monotoneOn hab hm.monotoneOn, Real.volume_Icc]
  rw [measure_compl measurableSet_Icc (hMass.trans_ne ENNReal.ofReal_ne_top),
    monotoneIntervalMeasure_univ, hMass, tsub_self]

/-- The image-length measure has no atoms, including at either interval endpoint. -/
theorem monotoneIntervalMeasure_singleton {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) (x : ℝ) :
    monotoneIntervalMeasure hab hf hm {x} = 0 := by
  by_cases hx : x ∈ Icc a b
  · rw [monotoneIntervalMeasure_apply hab hf hm (singleton_subset_iff.mpr hx),
      image_singleton, measure_singleton]
  · exact measure_mono_null (singleton_subset_iff.mpr hx)
      (monotoneIntervalMeasure_compl_Icc hab hf hm)

private theorem monotoneIntervalMeasure_restrict_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    (monotoneIntervalMeasure hab hf hm).restrict (Ioo a b) = monotoneIntervalMeasure hab hf hm := by
  letI : NoAtoms (monotoneIntervalMeasure hab hf hm) := ⟨monotoneIntervalMeasure_singleton hab hf hm⟩
  rw [restrict_Ioo_eq_restrict_Icc]
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr (monotoneIntervalMeasure_compl_Icc hab hf hm)

private theorem monotoneInterval_deriv_data {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : MonotoneOn f (Icc a b)) :
    Integrable (deriv f) (volume.restrict (Icc a b)) ∧
      (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Icc a b)] deriv f := by
  have hMonoU : MonotoneOn f (uIcc a b) := by simpa only [uIcc_of_le hab] using hm
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hMonoU.intervalIntegrable_deriv, ?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with x hx
  rw [← derivWithin_of_isOpen isOpen_Ioo hx]
  exact (hm.mono Ioo_subset_Icc_self).derivWithin_nonneg

/-- The image-length measure has density given by the ordinary derivative on the interval.
Its remaining part is carried by a Borel Lebesgue-null set. -/
theorem monotoneIntervalMeasure_lebesgueDecomposition {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    let ν := monotoneIntervalMeasure hab hf hm
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let density := fun x => ENNReal.ofReal (deriv f x)
    density =ᵐ[μ] ν.rnDeriv μ ∧ ν.singularPart μ ⟂ₘ volume ∧
      ν = μ.withDensity density + ν.singularPart μ := by
  dsimp only
  let ν := monotoneIntervalMeasure hab hf hm
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let density := fun x => ENNReal.ofReal (deriv f x)
  change density =ᵐ[μ] ν.rnDeriv μ ∧ ν.singularPart μ ⟂ₘ volume ∧
    ν = μ.withDensity density + ν.singularPart μ
  let bad := {x ∈ Ioo a b | ¬ DifferentiableAt ℝ f x}
  let B := toMeasurable volume bad
  let D := Ioo a b \ B
  let S := Ioo a b ∩ B
  have hMono := hm.monotoneOn.mono Ioo_subset_Icc_self
  have hDiff : ∀ᵐ x ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f x := by
    filter_upwards [hMono.ae_differentiableWithinAt measurableSet_Ioo,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with x hx hxIoo
    exact hx.differentiableAt (isOpen_Ioo.mem_nhds hxIoo)
  have hBad : volume bad = 0 := by
    simpa only [bad, Classical.not_imp, mem_setOf_eq] using
      (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hDiff))
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBNull : volume B = 0 := (measure_toMeasurable bad).trans hBad
  have hD : MeasurableSet D := measurableSet_Ioo.diff hB
  have hS : MeasurableSet S := measurableSet_Ioo.inter hB
  have hSNull : volume S = 0 := measure_mono_null inter_subset_right hBNull
  have hDdiff (x : ℝ) (hx : x ∈ D) : DifferentiableAt ℝ f x := by
    by_contra h
    exact hx.2 (subset_toMeasurable volume bad ⟨hx.1, h⟩)
  have hVol : volume.restrict D = μ := by
    calc
      volume.restrict D = volume.restrict (Ioo a b) :=
        Measure.restrict_congr_set (diff_null_ae_eq_self hBNull)
      _ = μ := restrict_Ioo_eq_restrict_Icc
  have hDensity : ν.restrict D = μ.withDensity density := by
    rw [← hVol]
    ext T hT
    have hSub : T ∩ D ⊆ Icc a b := fun x hx => Ioo_subset_Icc_self hx.2.1
    rw [Measure.restrict_apply hT, withDensity_apply _ hT, Measure.restrict_restrict hT,
      monotoneIntervalMeasure_apply hab hf hm hSub]
    exact (lintegral_deriv_eq_volume_image_of_monotoneOn (hT.inter hD)
      (fun x hx => (hDdiff x hx.2).hasDerivAt.hasDerivWithinAt) (hm.monotoneOn.mono hSub)).symm
  have hSSing : ν.restrict S ⟂ₘ volume := by
    refine ⟨Sᶜ, hS.compl, ?_, ?_⟩
    · rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
    · simpa only [compl_compl] using hSNull
  have hRestrict : ν.restrict Dᶜ = ν.restrict S := by
    have hOn : ν.restrict (Ioo a b) = ν := monotoneIntervalMeasure_restrict_Ioo hab hf hm
    conv_lhs => rw [← hOn]
    rw [Measure.restrict_restrict hD.compl]
    congr 1
    ext x
    simp only [D, S, mem_inter_iff, mem_compl_iff, mem_diff]
    tauto
  have hAdd : ν = ν.restrict S + μ.withDensity density := by
    rw [← hRestrict, ← hDensity, Measure.restrict_compl_add_restrict hD]
  have hMeas : AEMeasurable density μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (monotoneInterval_deriv_data hab hm.monotoneOn).1.aestronglyMeasurable.aemeasurable
  have hSingμ : ν.restrict S ⟂ₘ μ :=
    hSSing.mono_ac Measure.AbsolutelyContinuous.rfl
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hCanonical : ν.restrict S = ν.singularPart μ := by
    apply Measure.eq_singularPart hMeas.measurable_mk hSingμ
    rwa [← withDensity_congr_ae hMeas.ae_eq_mk]
  refine ⟨Measure.eq_rnDeriv₀ hMeas hSingμ hAdd, hCanonical ▸ hSSing, ?_⟩
  rw [← hCanonical, add_comm]
  exact hAdd

/-- The decomposition on a Borel subset of the interval uses the actual real integral
of the ordinary derivative and the canonical singular measure.

Math Workspace anchor: h-e84ef622893911a7
-/
theorem monotoneIntervalMeasure_apply_eq_integral_add_singularPart {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    {E : Set ℝ} (hE : E ⊆ Icc a b) (hMeas : MeasurableSet E) :
    let ν := monotoneIntervalMeasure hab hf hm
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    ν E = ENNReal.ofReal (∫ x in E, deriv f x) + ν.singularPart μ E := by
  have hSplit := (monotoneIntervalMeasure_lebesgueDecomposition hab hf hm).2.2
  have hData := monotoneInterval_deriv_data hab hm.monotoneOn
  have hBound := Measure.restrict_mono (μ := (volume : Measure ℝ)) hE le_rfl
  have hInt := hData.1.mono_measure hBound
  have hNonneg := hData.2.filter_mono (ae_mono hBound)
  dsimp only
  conv_lhs => rw [hSplit]
  rw [Measure.add_apply, withDensity_apply _ hMeas, Measure.restrict_restrict_of_subset hE,
    ofReal_integral_eq_lintegral_ofReal hInt hNonneg]

end MathLibrary.Analysis
