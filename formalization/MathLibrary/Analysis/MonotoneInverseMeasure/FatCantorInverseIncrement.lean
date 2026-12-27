import MathLibrary.Analysis.MonotoneInverseMeasure.FatCantorIndicatorPrimitive
import MathLibrary.Analysis.MonotoneInverse.IntervalInverseDerivative
import MathLibrary.Analysis.MonotoneInverseMeasure.IntervalInverseDerivativeMass
import MathLibrary.Analysis.MonotoneInverseMeasure.MonotoneIntervalMeasure
import Mathlib.MeasureTheory.Measure.Hausdorff

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped Interval ENNReal

theorem volume_positive_deriv_inverseSquareFatCantorForward :
    volume {x ∈ Ioo (0 : ℝ) 1 | 0 < deriv inverseSquareFatCantorForward x} = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hInterior : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1 := Ioo_ae_eq_Icc
  have hAE : {x ∈ Ioo (0 : ℝ) 1 | 0 < deriv inverseSquareFatCantorForward x} =ᵐ[volume]
      inverseSquareFatCantorComplement := by
    filter_upwards [ae_hasDerivAt_inverseSquareFatCantorForward, hInterior] with x hD hInterval
    change (x ∈ Ioo (0 : ℝ) 1 ∧ 0 < deriv inverseSquareFatCantorForward x) =
      (x ∈ inverseSquareFatCantorComplement)
    rw [hD.deriv]
    by_cases hx : x ∈ inverseSquareFatCantorComplement
    · have hOpen : x ∈ Ioo (0 : ℝ) 1 := Eq.mpr hInterval hx.1
      norm_num [hx, hOpen]
    · simp [hx]
  rw [measure_congr hAE, volume_inverseSquareFatCantorComplement]

theorem volume_image_inverseSquareFatCantorForward :
    volume (inverseSquareFatCantorForward '' inverseSquareFatCantor) = 0 := by
  obtain ⟨N, hBad, hNMeas, hN⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp ae_hasDerivAt_inverseSquareFatCantorForward)
  let S := inverseSquareFatCantor \ N
  have hSMeas : MeasurableSet S := isClosed_inverseSquareFatCantor.measurableSet.diff hNMeas
  have hWithin (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt inverseSquareFatCantorForward 0 S x := by
    have hAt : HasDerivAt inverseSquareFatCantorForward
        (2 * inverseSquareFatCantorComplement.indicator (fun _ => (1 : ℝ)) x) x :=
      not_not.mp fun h => hx.2 (hBad h)
    have hOutside : x ∉ inverseSquareFatCantorComplement := fun h => h.2 hx.1
    simpa only [indicator_of_notMem hOutside, mul_zero] using hAt.hasDerivWithinAt
  have hInj := strictMonoOn_inverseSquareFatCantorForward.injOn.mono
    (diff_subset.trans inverseSquareFatCantor_subset_unitInterval : S ⊆ Icc (0 : ℝ) 1)
  have hJac := lintegral_image_eq_lintegral_abs_deriv_mul hSMeas hWithin hInj (fun _ => 1)
  have hSImage : volume (inverseSquareFatCantorForward '' S) = 0 := by
    simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ, abs_zero, ENNReal.ofReal_zero,
      zero_mul, lintegral_zero] using hJac
  have hNImage : volume (inverseSquareFatCantorForward '' N) = 0 := by
    have h := lipschitzWith_inverseSquareFatCantorForward.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) N
    rw [hausdorffMeasure_real, hN, mul_zero] at h
    exact le_antisymm h bot_le
  refine measure_mono_null ?_ (measure_union_null hSImage hNImage)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxN : x ∈ N
  · exact Or.inr ⟨x, hxN, rfl⟩
  · exact Or.inl ⟨x, ⟨hx, hxN⟩, rfl⟩

theorem hasDerivAt_inverseSquareFatCantorInverse_of_off_image {g : ℝ → ℝ}
    (hGCont : ContinuousOn g (Icc 0 1)) (hGMap : MapsTo g (Icc 0 1) (Icc 0 1))
    (hInv : InvOn g inverseSquareFatCantorForward (Icc 0 1) (Icc 0 1))
    {y : ℝ} (hy : y ∈ Ioo 0 1) (hOff : y ∉ inverseSquareFatCantorForward '' inverseSquareFatCantor) :
    HasDerivAt g (1 / 2 : ℝ) y := by
  have hyC := Ioo_subset_Icc_self hy
  have hSource := hGMap hyC
  have hValue := hInv.2 hyC
  have hInside : g y ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hSource.1 ?_, lt_of_le_of_ne hSource.2 ?_⟩
    · intro hEq
      exact hy.1.ne (by rw [← inverseSquareFatCantorForward_zero, hEq, hValue])
    · intro hEq
      exact hy.2.ne (by rw [← hValue, hEq, inverseSquareFatCantorForward_one])
  have hOutside : g y ∉ inverseSquareFatCantor := fun h => hOff ⟨g y, h, hValue⟩
  have hD := hasDerivAt_interval_inverse_of_pos_derivative strictMonoOn_inverseSquareFatCantorForward
    inverseSquareFatCantorForward_zero inverseSquareFatCantorForward_one hGCont hInv hInside
    (hasDerivAt_inverseSquareFatCantorForward_of_mem_complement ⟨hInside, hOutside⟩) two_pos
  rw [hValue] at hD
  simpa only [one_div] using hD

/-- The actual interval inverse has the stated a.e. derivative and singular increment. -/
theorem inverseSquareFatCantor_inverse_increment_example :
    ∃ (g : ℝ → ℝ) (hg : Continuous g) (hm : StrictMonoOn g (Icc 0 1)),
      InvOn g inverseSquareFatCantorForward (Icc 0 1) (Icc 0 1) ∧
      (∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt g (1 / 2 : ℝ) y) ∧
      (g 1 - g 0) - (∫ y in (0 : ℝ)..1, deriv g y) = 1 / 2 ∧
      monotoneIntervalMeasure zero_le_one hg.continuousOn hm
        (inverseSquareFatCantorForward '' inverseSquareFatCantor) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hFCont : ContinuousOn inverseSquareFatCantorForward (Icc 0 1) :=
    lipschitzWith_inverseSquareFatCantorForward.continuous.continuousOn
  have hFStrict := strictMonoOn_inverseSquareFatCantorForward
  obtain ⟨g, hGCont, hLeft, -⟩ := exists_continuous_inverse_pushforward zero_le_one hFCont hFStrict
  obtain ⟨hBij, hGMap, hInv, hGStrict, -, hg₀, hg₁⟩ :=
    interval_inverse_data_of_leftInvOn zero_le_one hFStrict hFCont
      inverseSquareFatCantorForward_zero inverseSquareFatCantorForward_one hLeft
  refine ⟨g, hGCont, hGStrict, hInv, ?_, ?_, ?_⟩
  · have hInterior : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Ioo (0 : ℝ) 1 := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    have hOff : ∀ᵐ y, y ∉ inverseSquareFatCantorForward '' inverseSquareFatCantor := by
      rw [ae_iff]
      simpa only [not_not] using volume_image_inverseSquareFatCantorForward
    filter_upwards [hInterior, ae_restrict_of_ae hOff] with y hy hOffY
    exact hasDerivAt_inverseSquareFatCantorInverse_of_off_image hGCont.continuousOn hGMap hInv hy hOffY
  · rw [intervalIntegral_deriv_inverse_eq_real_volume_positive_source zero_le_one hFStrict hFCont
      inverseSquareFatCantorForward_zero inverseSquareFatCantorForward_one hLeft,
      volume_positive_deriv_inverseSquareFatCantorForward, ENNReal.toReal_ofReal (by norm_num), hg₀, hg₁]
    norm_num
  · have hImageSubset : inverseSquareFatCantorForward '' inverseSquareFatCantor ⊆ Icc 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact hBij.mapsTo (inverseSquareFatCantor_subset_unitInterval hx)
    have hInverseImage : g '' (inverseSquareFatCantorForward '' inverseSquareFatCantor) =
        inverseSquareFatCantor := by
      rw [image_image]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        change g (inverseSquareFatCantorForward z) ∈ inverseSquareFatCantor
        rwa [hLeft (inverseSquareFatCantor_subset_unitInterval hz)]
      · exact fun hx => ⟨x, hx, hLeft (inverseSquareFatCantor_subset_unitInterval hx)⟩
    rw [monotoneIntervalMeasure_apply zero_le_one hGCont.continuousOn hGStrict hImageSubset,
      hInverseImage, volume_inverseSquareFatCantor]

end MathLibrary.Analysis
