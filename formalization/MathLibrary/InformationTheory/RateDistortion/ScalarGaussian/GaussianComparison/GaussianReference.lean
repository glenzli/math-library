import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.CoordinateChanges.GaussianConstants

/-!
# The independent Gaussian residual as a genuine joint reference measure
-/

open scoped ENNReal NNReal
open MeasureTheory InformationTheory ProbabilityTheory Filter Set

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

/-- The coordinates are residual and reconstruction before the map, and source
and reconstruction after it. -/
def residualShear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun w := (w.1+w.2,w.2)
  invFun w := (w.1-w.2,w.2)
  left_inv w := by simp
  right_inv w := by simp
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

def gaussianResidualReference (q : Measure ℝ) (D : ℝ≥0) : RealJointLaw :=
  ((gaussianReal 0 D).prod q).map residualShear

instance gaussianResidualReference_probability (q : Measure ℝ) [IsProbabilityMeasure q] (D : ℝ≥0) :
    IsProbabilityMeasure (gaussianResidualReference q D) :=
  ((gaussianReal 0 D).prod q).isProbabilityMeasure_map residualShear.measurable.aemeasurable

theorem gaussianResidualReference_output (q : Measure ℝ) [IsProbabilityMeasure q] (D : ℝ≥0) :
    outputLaw (gaussianResidualReference q D) = q := by
  rw [outputLaw, gaussianResidualReference, Measure.map_map measurable_snd residualShear.measurable]
  change ((gaussianReal 0 D).prod q).map Prod.snd = q
  simp

theorem gaussianResidualReference_inverse (q : Measure ℝ) (D : ℝ≥0) :
    (gaussianResidualReference q D).map residualShear.symm = (gaussianReal 0 D).prod q := by
  exact residualShear.map_symm_map

theorem eq_gaussianResidualReference_iff (μ : RealJointLaw) (q : Measure ℝ) (D : ℝ≥0) :
    μ = gaussianResidualReference q D ↔ μ.map residualShear.symm = (gaussianReal 0 D).prod q := by
  constructor
  · rintro rfl
    exact gaussianResidualReference_inverse q D
  · intro h
    rw [gaussianResidualReference, ← h, residualShear.map_map_symm]

def gaussianReferenceDensity (D : ℝ≥0) (w : ℝ × ℝ) : ℝ≥0∞ :=
  gaussianPDF 0 D (w.1-w.2)

theorem measurable_gaussianReferenceDensity (D : ℝ≥0) : Measurable (gaussianReferenceDensity D) :=
  (measurable_gaussianPDF 0 D).comp (by fun_prop)

theorem gaussianReferenceDensity_pos {D : ℝ≥0} (hD : D ≠ 0) (w : ℝ × ℝ) :
    0 < gaussianReferenceDensity D w := gaussianPDF_pos _ hD _

theorem gaussianResidualReference_apply (q : Measure ℝ) [SFinite q] (D : ℝ≥0)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    gaussianResidualReference q D s =
      ∫⁻ y, gaussianReal y D ((fun x => (x,y)) ⁻¹' s) ∂q := by
  rw [gaussianResidualReference, Measure.map_apply residualShear.measurable hs,
    Measure.prod_apply_symm (residualShear.measurable hs)]
  refine lintegral_congr fun y => ?_
  calc
    _ = ((gaussianReal 0 D).map (fun x => x+y)) ((fun x => (x,y)) ⁻¹' s) := by
      rw [Measure.map_apply (by fun_prop) (measurable_prodMk_right hs)]
      rfl
    _ = _ := by rw [gaussianReal_map_add_const, zero_add]

theorem gaussianResidualReference_withDensity (q : Measure ℝ) [SFinite q] (D : ℝ≥0) (hD : D ≠ 0) :
    gaussianResidualReference q D = ((volume : Measure ℝ).prod q).withDensity (gaussianReferenceDensity D) := by
  ext s hs
  rw [gaussianResidualReference_apply q D s hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod_symm' _ ((measurable_gaussianReferenceDensity D).indicator hs)]
  refine lintegral_congr fun y => ?_
  rw [gaussianReal_apply y hD, ← lintegral_indicator (measurable_prodMk_right hs)]
  refine lintegral_congr fun x => ?_
  by_cases hx : (x,y) ∈ s
  · simp only [Set.indicator_of_mem (show x ∈ (fun x => (x,y)) ⁻¹' s from hx),
      Set.indicator_of_mem hx, gaussianReferenceDensity]
    simp only [gaussianPDF, gaussianPDFReal, sub_zero]
  · simp only [Set.indicator_of_notMem (show x ∉ (fun x => (x,y)) ⁻¹' s from hx),
      Set.indicator_of_notMem hx]

theorem gaussianReference_ac_base (q : Measure ℝ) [SFinite q] (D : ℝ≥0) (hD : D ≠ 0) :
    gaussianResidualReference q D ≪ (volume : Measure ℝ).prod q := by
  rw [gaussianResidualReference_withDensity q D hD]
  exact withDensity_absolutelyContinuous _ _

theorem base_ac_gaussianReference (q : Measure ℝ) [SFinite q] (D : ℝ≥0) (hD : D ≠ 0) :
    (volume : Measure ℝ).prod q ≪ gaussianResidualReference q D := by
  rw [gaussianResidualReference_withDensity q D hD]
  exact withDensity_absolutelyContinuous' (measurable_gaussianReferenceDensity D).aemeasurable
    (.of_forall fun w => (gaussianReferenceDensity_pos hD w).ne')

theorem gaussianReference_positive_interval (q : Measure ℝ) [IsProbabilityMeasure q]
    (D : ℝ≥0) (hD : D ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < inputLaw (gaussianResidualReference q D) (Ioo a b) := by
  by_contra! h
  have hzero := le_antisymm h bot_le
  rw [inputLaw, Measure.map_apply measurable_fst measurableSet_Ioo] at hzero
  have hb := base_ac_gaussianReference q D hD hzero
  have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioo a b = Ioo a b ×ˢ (univ : Set ℝ) := by
    ext w
    simp
  rw [hpre] at hb
  rw [Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioo] at hb
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hb

theorem gaussian_logPDF {D : ℝ≥0} (hD : D ≠ 0) (m x : ℝ) :
    Real.log (gaussianPDF m D x).toReal =
      - Real.log (2*Real.pi*(D:ℝ))/2 - (x-m)^2/(2*(D:ℝ)) := by
  have hconst : 0 < 2*Real.pi*(D:ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hD))
  rw [toReal_gaussianPDF, gaussianPDFReal_def,
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr hconst).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt hconst.le, Real.log_exp]
  ring

theorem gaussianReference_logDensity (D : ℝ≥0) (hD : D ≠ 0) (w : ℝ × ℝ) :
    Real.log (gaussianReferenceDensity D w).toReal =
      - Real.log (2*Real.pi*(D:ℝ))/2 - squareLoss w/(2*(D:ℝ)) := by
  simpa only [gaussianReferenceDensity, squareLoss, sub_zero] using
    gaussian_logPDF hD 0 (w.1-w.2)

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
