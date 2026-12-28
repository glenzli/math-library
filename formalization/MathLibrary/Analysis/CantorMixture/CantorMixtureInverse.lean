import MathLibrary.Analysis.CantorMixture.CantorNullVolume
import MathLibrary.Analysis.CantorMixture.CantorStaircaseMeasure
import MathLibrary.Analysis.MonotoneInverseMeasure.MonotoneIntervalNullImages
import MathLibrary.Analysis.MonotoneInverse.IntervalInversePositiveImages
import MathLibrary.Analysis.MonotoneInverse.IntervalInverseDerivative
import MathLibrary.Analysis.MonotoneInverse.MonotoneInverseLipschitz

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Interval

/-- The source function obtained by mixing the identity and the Cantor staircase. -/
noncomputable def cantorMixture (β : ℝ≥0) (x : ℝ) : ℝ :=
  (β : ℝ) * x + (1 - (β : ℝ)) * ternaryCantorStaircase x

private theorem cantorMixture_lower {β : ℝ≥0} (hβ : β < 1) {x y : ℝ} (hxy : x ≤ y) :
    (β : ℝ) * (y - x) ≤ cantorMixture β y - cantorMixture β x := by
  have hb : (β : ℝ) ≤ 1 := by exact_mod_cast hβ.le
  have hC := ternaryCantorStaircase.mono hxy
  have hNonneg := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hC)
  unfold cantorMixture
  linarith

theorem continuous_cantorMixture (β : ℝ≥0) : Continuous (cantorMixture β) :=
  (continuous_const.mul continuous_id).add
    (continuous_const.mul continuous_ternaryCantorStaircase)

theorem strictMono_cantorMixture {β : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    StrictMono (cantorMixture β) := by
  intro x y hxy
  have hβR : 0 < (β : ℝ) := by exact_mod_cast hβ₀
  exact sub_pos.mp ((mul_pos hβR (sub_pos.mpr hxy)).trans_le (cantorMixture_lower hβ₁ hxy.le))

private theorem hasDerivAt_cantorMixture_off (β : ℝ≥0) {x : ℝ} (hx : x ∉ cantorSet) :
    HasDerivAt (cantorMixture β) (β : ℝ) x := by
  have hC : HasDerivAt (ternaryCantorStaircase : ℝ → ℝ) 0 x :=
    (hasDerivAt_const x (ternaryCantorStaircase x)).congr_of_eventuallyEq
      (eventuallyEq_ternaryCantorStaircase_of_not_mem hx)
  simpa only [cantorMixture, mul_one, mul_zero, add_zero] using
    ((hasDerivAt_id x).const_mul (β : ℝ)).add (hC.const_mul (1 - (β : ℝ)))

/-- The actual Cantor mixture maps the Cantor set to length `1 - β`; its inverse has the
specified ordinary derivatives on the image and its complementary interior.

Math Workspace anchor: h-ae8b4e5bec626039
-/
theorem cantorMixture_inverse {β : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ g : ℝ → ℝ, InvOn g (cantorMixture β) (Icc 0 1) (Icc 0 1) ∧
      LipschitzOnWith β⁻¹ g (Icc 0 1) ∧
      volume (cantorMixture β '' cantorSet) = ENNReal.ofReal (1 - (β : ℝ)) ∧
      (∀ᵐ y ∂(volume : Measure ℝ).restrict (cantorMixture β '' cantorSet), HasDerivAt g 0 y) ∧
      ∀ y ∈ Ioo 0 1 \ (cantorMixture β '' cantorSet), HasDerivAt g (β : ℝ)⁻¹ y := by
  let f := cantorMixture β
  have hβR : 0 < (β : ℝ) := by exact_mod_cast hβ₀
  have hf₀ : f 0 = 0 := by simp [f, cantorMixture, ternaryCantorStaircase_zero]
  have hf₁ : f 1 = 1 := by simp [f, cantorMixture, ternaryCantorStaircase_one]
  have hFC : ContinuousOn f (Icc 0 1) := (continuous_cantorMixture β).continuousOn
  have hFM : StrictMonoOn f (Icc 0 1) := ((strictMono_cantorMixture hβ₀ hβ₁).strictMonoOn (Icc 0 1))
  obtain ⟨g, -, hLeft, -⟩ := exists_continuous_inverse_pushforward zero_le_one hFC hFM
  obtain ⟨hBij, hGMap, hInv, hgm, hg, -, -⟩ :=
    interval_inverse_data_of_leftInvOn zero_le_one hFM hFC hf₀ hf₁ hLeft
  have hInvLip := (lipschitzOnWith_inverse_image_iff_mul_sub_le_sub hFM.monotoneOn hLeft hβ₀).2
    (fun _ _ _ _ h => cantorMixture_lower hβ₁ h)
  have hLip : LipschitzOnWith β⁻¹ g (Icc 0 1) := hBij.image_eq ▸ hInvLip
  have hGAC : AbsolutelyContinuousOnInterval g 0 1 :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by simpa only [uIcc_of_le zero_le_one] using hLip)
  let F := f '' cantorSet
  let P := Icc (0 : ℝ) 1 \ F
  let ν := monotoneIntervalMeasure zero_le_one hg hgm
  have hFsub : F ⊆ Icc 0 1 := (hBij.mapsTo.mono cantorSet_subset_unitInterval Subset.rfl).image_subset
  have hFmeas : MeasurableSet F := measurableSet_monotoneInterval_image zero_le_one hFC hFM
    cantorSet_subset_unitInterval isClosed_cantorSet.measurableSet
  have hPmeas : MeasurableSet P := measurableSet_Icc.diff hFmeas
  have hPsub : P ⊆ Icc 0 1 := diff_subset
  have hDerivativeOff (y : ℝ) (hy : y ∈ Ioo 0 1 \ F) : HasDerivAt g (β : ℝ)⁻¹ y := by
    have hyI := Ioo_subset_Icc_self hy.1
    have hxI := hGMap hyI
    have heq := hInv.2 hyI
    have hxO : g y ∈ Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne hxI.1 ?_, lt_of_le_of_ne hxI.2 ?_⟩
      · intro he
        rw [← he, hf₀] at heq
        exact hy.1.1.ne heq
      · intro he
        rw [he, hf₁] at heq
        exact hy.1.2.ne heq.symm
    have hxC : g y ∉ cantorSet := fun hx => hy.2 ⟨g y, hx, heq⟩
    have hD := hasDerivAt_interval_inverse_of_pos_derivative hFM hf₀ hf₁ hg hInv hxO
      (hasDerivAt_cantorMixture_off β hxC) hβR
    simpa only [heq] using hD
  have hImage (A : Set ℝ) (hA : A ⊆ Icc 0 1) : g '' (f '' A) = A := by
    rw [image_image]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [Function.comp_def, hInv.1 (hA hz)] using hz
    · intro hx
      exact ⟨x, hx, hInv.1 (hA hx)⟩
  have hGP : g '' P = Icc 0 1 \ cantorSet := by
    have hPre : P = f '' (Icc 0 1 \ cantorSet) := by
      rw [hFM.injOn.image_diff_subset cantorSet_subset_unitInterval, hBij.image_eq]
    rw [hPre, hImage _ diff_subset]
  have hνF : ν F = 0 := by
    change monotoneIntervalMeasure zero_le_one hg hgm F = 0
    rw [monotoneIntervalMeasure_apply zero_le_one hg hgm hFsub, hImage _ cantorSet_subset_unitInterval, volume_ternaryCantorSet]
  have hνP : ν P = 1 := by
    change monotoneIntervalMeasure zero_le_one hg hgm P = 1
    rw [monotoneIntervalMeasure_apply zero_le_one hg hgm hPsub, hGP,
      measure_diff cantorSet_subset_unitInterval isClosed_cantorSet.measurableSet.nullMeasurableSet
        (by rw [volume_ternaryCantorSet]; exact ENNReal.zero_ne_top), volume_ternaryCantorSet,
      tsub_zero, Real.volume_Icc]
    norm_num
  have hSing := (monotoneInterval_absolutelyContinuous_iff_singularPart_eq_zero zero_le_one hg hgm).1 hGAC
  have hIntegral (A : Set ℝ) (hSub : A ⊆ Icc 0 1) (hMeas : MeasurableSet A) :
      ν A = ENNReal.ofReal (∫ y in A, deriv g y) := by
    have h := monotoneIntervalMeasure_apply_eq_integral_add_singularPart zero_le_one hg hgm hSub hMeas
    change ν A = _ at h
    simpa [hSing] using h
  have hNN : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 1)] deriv g := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with y hy
    rw [← derivWithin_of_isOpen isOpen_Ioo hy]
    exact (hgm.monotoneOn.mono Ioo_subset_Icc_self).derivWithin_nonneg
  have hBoundF : (volume : Measure ℝ).restrict F ≤ volume.restrict (Icc 0 1) := Measure.restrict_mono hFsub le_rfl
  have hNNonF := hNN.filter_mono (ae_mono hBoundF)
  have hIntF : Integrable (deriv g) (volume.restrict F) :=
    (show Integrable (deriv g) (volume.restrict (Icc 0 1)) from
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hGAC.intervalIntegrable_deriv).mono_measure hBoundF
  have hFZero : ∫ y in F, deriv g y = 0 := by
    have h := (hIntegral F hFsub hFmeas).symm.trans hνF
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (integral_nonneg_of_ae hNNonF)
  have hFD0 := (integral_eq_zero_iff_of_nonneg_ae hNNonF hIntF).mp hFZero
  have hFD : ∀ᵐ y ∂(volume : Measure ℝ).restrict F, HasDerivAt g 0 y := by
    have hDiff : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc 0 1), DifferentiableAt ℝ g y := by
      apply (ae_restrict_iff' measurableSet_Icc).2
      simpa only [uIcc_of_le zero_le_one] using hGAC.ae_differentiableAt
    filter_upwards [hFD0, hDiff.filter_mono (ae_mono hBoundF)] with y hzero hd
    change deriv g y = (0 : ℝ) at hzero
    rw [← hzero]
    exact hd.hasDerivAt
  have hPD : deriv g =ᵐ[(volume : Measure ℝ).restrict P] fun _ => (β : ℝ)⁻¹ := by
    have hI := (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)
    filter_upwards [ae_restrict_mem (μ := volume) hPmeas, hI.filter_mono (ae_mono Measure.restrict_le_self)] with y hy hyI
    exact (hDerivativeOff y ⟨hyI.mpr hy.1, hy.2⟩).deriv
  have hPInt : (∫ y in P, deriv g y) = (volume P).toReal * (β : ℝ)⁻¹ := by
    rw [integral_congr_ae hPD, integral_const, measureReal_restrict_apply_univ, Measure.real, smul_eq_mul]
  have hPReal : (volume P).toReal = (β : ℝ) := by
    have h := (hIntegral P hPsub hPmeas).symm.trans hνP
    rw [hPInt] at h
    have hR := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hβR.le)), ENNReal.toReal_one] at hR
    rwa [← div_eq_mul_inv, div_eq_iff hβR.ne', one_mul] at hR
  have hFReal : (volume F).toReal = 1 - (β : ℝ) := by
    have hAll := measure_inter_add_diff (μ := (volume : Measure ℝ)) (Icc (0 : ℝ) 1) hFmeas
    rw [inter_eq_right.mpr hFsub, Real.volume_Icc] at hAll
    have hr := congrArg ENNReal.toReal hAll
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hFsub))
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hPsub)), ENNReal.toReal_ofReal (by norm_num)] at hr
    change (volume F).toReal + (volume P).toReal = 1 - 0 at hr
    rw [hPReal] at hr
    linarith
  have hFMass : volume F = ENNReal.ofReal (1 - (β : ℝ)) := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hFsub)), hFReal]
  exact ⟨g, hInv, hBij.image_eq ▸ hInvLip, hFMass, hFD, hDerivativeOff⟩

end MathLibrary.Analysis
