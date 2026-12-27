import MathLibrary.Analysis.MonotoneInverseMeasure.FatCantorInverseIncrement
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal

/-- The singular part of the actual inverse increment measure is carried by the null image
of the retained closed set, with its original length as total mass.

Math Workspace anchor: h-2b0b467f724f1a29
-/
theorem singularPart_inverseSquareFatCantorInverse {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hm : StrictMonoOn g (Icc 0 1))
    (hLeft : LeftInvOn g inverseSquareFatCantorForward (Icc 0 1)) :
    (monotoneIntervalMeasure zero_le_one hg hm).singularPart (volume : Measure ℝ) univ =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  let F := inverseSquareFatCantorForward '' inverseSquareFatCantor
  let U := Ioo (0 : ℝ) 1 \ F
  let μ := monotoneIntervalMeasure zero_le_one hg hm
  let half := ENNReal.ofReal (1 / 2 : ℝ)
  have hFCont : ContinuousOn inverseSquareFatCantorForward (Icc 0 1) :=
    lipschitzWith_inverseSquareFatCantorForward.continuous.continuousOn
  have hFStrict := strictMonoOn_inverseSquareFatCantorForward
  obtain ⟨hBij, hGMap, hInv, -, -, hg₀, hg₁⟩ := interval_inverse_data_of_leftInvOn zero_le_one hFStrict hFCont
    inverseSquareFatCantorForward_zero inverseSquareFatCantorForward_one hLeft
  have hFmeas : MeasurableSet F := measurableSet_monotoneInterval_image zero_le_one hFCont hFStrict
    inverseSquareFatCantor_subset_unitInterval isClosed_inverseSquareFatCantor.measurableSet
  have hFnull : volume F = 0 := volume_image_inverseSquareFatCantorForward
  have hUmeas : MeasurableSet U := measurableSet_Ioo.diff hFmeas
  have hImageIoo : g '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyC := Ioo_subset_Icc_self hy
      have hLower := hm (left_mem_Icc.mpr zero_le_one) hyC hy.1
      have hUpper := hm hyC (right_mem_Icc.mpr zero_le_one) hy.2
      exact ⟨hg₀ ▸ hLower, hg₁ ▸ hUpper⟩
    · intro hx
      have hxC := Ioo_subset_Icc_self hx
      have hLower := hFStrict (left_mem_Icc.mpr zero_le_one) hxC hx.1
      have hUpper := hFStrict hxC (right_mem_Icc.mpr zero_le_one) hx.2
      rw [inverseSquareFatCantorForward_zero] at hLower
      rw [inverseSquareFatCantorForward_one] at hUpper
      exact ⟨inverseSquareFatCantorForward x, ⟨hLower, hUpper⟩, hLeft hxC⟩
  have hμIoo : μ (Ioo 0 1) = 1 := by
    rw [show μ (Ioo 0 1) = volume (g '' Ioo 0 1) from
      monotoneIntervalMeasure_apply zero_le_one hg hm Ioo_subset_Icc_self,
      hImageIoo, Real.volume_Ioo]
    norm_num
  have hμWhole : μ univ = 1 := by
    rw [show μ univ = ENNReal.ofReal (g 1 - g 0) from monotoneIntervalMeasure_univ zero_le_one hg hm,
      hg₀, hg₁, sub_zero, ENNReal.ofReal_one]
  have hOut : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ioo (by rw [hμIoo]; exact ENNReal.one_ne_top), hμWhole, hμIoo, tsub_self]
  have hRestrictU : μ.restrict U = half • volume.restrict U := by
    ext S hS
    rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.restrict_apply hS]
    have hSource : S ∩ U ⊆ Icc (0 : ℝ) 1 := fun _ hx => Ioo_subset_Icc_self hx.2.1
    rw [show μ (S ∩ U) = volume (g '' (S ∩ U)) from monotoneIntervalMeasure_apply zero_le_one hg hm hSource]
    have hWithin (y : ℝ) (hy : y ∈ S ∩ U) : HasDerivWithinAt g (1 / 2 : ℝ) (S ∩ U) y :=
      (hasDerivAt_inverseSquareFatCantorInverse_of_off_image hg hGMap hInv hy.2.1 hy.2.2).hasDerivWithinAt
    have hArea := lintegral_image_eq_lintegral_abs_deriv_mul (hS.inter hUmeas) hWithin
      (hm.injOn.mono hSource) (fun _ => 1)
    simpa only [lintegral_const, one_mul, mul_one, Measure.restrict_apply_univ,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), half] using hArea
  have hMae : Fᶜ =ᵐ[μ] U := by
    have hAll : ∀ᵐ y ∂μ, y ∈ Ioo (0 : ℝ) 1 := ae_iff.mpr hOut
    filter_upwards [hAll] with y hy
    change (y ∉ F) = (y ∈ Ioo (0 : ℝ) 1 ∧ y ∉ F)
    simp [hy]
  have hVae : U =ᵐ[volume] Icc (0 : ℝ) 1 := by
    have hInterior : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1 := Ioo_ae_eq_Icc
    have hOff : ∀ᵐ y, y ∉ F := ae_iff.mpr (by simpa only [not_not] using hFnull)
    filter_upwards [hInterior, hOff] with y hy hFy
    change (y ∈ Ioo (0 : ℝ) 1 ∧ y ∉ F) = (y ∈ Icc (0 : ℝ) 1)
    exact propext ⟨fun h => Eq.mp hy h.1, fun h => ⟨Eq.mpr hy h, hFy⟩⟩
  have hRest : μ.restrict Fᶜ = μ.restrict U :=
    Measure.restrict_congr_set (μ := μ) (s := Fᶜ) (t := U) hMae
  have hVolumeRest : volume.restrict U = (volume : Measure ℝ).restrict (Icc 0 1) :=
    Measure.restrict_congr_set (μ := volume) (s := U) (t := Icc 0 1) hVae
  have hSplit : μ = μ.restrict F + volume.withDensity ((Icc (0 : ℝ) 1).indicator (fun _ => half)) := by
    calc
      μ = μ.restrict F + μ.restrict Fᶜ := (Measure.restrict_add_restrict_compl hFmeas).symm
      _ = _ := by
        rw [hRest, hRestrictU, hVolumeRest,
          withDensity_indicator measurableSet_Icc, withDensity_const]
  have hSing : μ.restrict F ⟂ₘ volume := by
    refine ⟨Fᶜ, hFmeas.compl, ?_, by simpa only [compl_compl] using hFnull⟩
    rw [Measure.restrict_apply hFmeas.compl, compl_inter_self, measure_empty]
  have hSingular := (Measure.eq_singularPart (μ := μ)
    (measurable_const.indicator measurableSet_Icc) hSing hSplit).symm
  have hFsubset : F ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hBij.mapsTo (inverseSquareFatCantor_subset_unitInterval hx)
  have hInverse : g '' F = inverseSquareFatCantor := by
    change g '' (inverseSquareFatCantorForward '' inverseSquareFatCantor) = inverseSquareFatCantor
    rw [image_image]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change g (inverseSquareFatCantorForward z) ∈ inverseSquareFatCantor
      rwa [hLeft (inverseSquareFatCantor_subset_unitInterval hz)]
    · exact fun hx => ⟨x, hx, hLeft (inverseSquareFatCantor_subset_unitInterval hx)⟩
  change μ.singularPart (volume : Measure ℝ) univ = _
  rw [hSingular, Measure.restrict_apply_univ,
    show μ F = volume (g '' F) from monotoneIntervalMeasure_apply zero_le_one hg hm hFsubset,
    hInverse, volume_inverseSquareFatCantor]

end MathLibrary.Analysis
