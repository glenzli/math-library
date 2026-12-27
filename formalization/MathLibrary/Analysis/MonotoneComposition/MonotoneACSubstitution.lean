import MathLibrary.Analysis.MonotoneInverse.PositiveDerivativeArea

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

private theorem restrict_volume_image_positive_deriv_eq
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval f a b) (hMono : MonotoneOn f (Icc a b)) :
    volume.restrict (f '' {x ∈ Ioo a b | 0 < deriv f x}) = volume.restrict (Icc (f a) (f b)) := by
  let G := {x ∈ Ioo a b | 0 < deriv f x}
  let J := Icc (f a) (f b)
  have hGMeas : MeasurableSet G :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_deriv f))
  have hGMono : MonotoneOn f G := hMono.mono fun _ hx ↦ Ioo_subset_Icc_self hx.1
  have hImgMeas : MeasurableSet (f '' G) := hGMeas.image_of_monotoneOn hGMono
  have hSub : f '' G ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    exact hMono.mapsTo_Icc (Ioo_subset_Icc_self hx.1)
  have hFin : volume (f '' G) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono hSub)
  have hLen : (volume (f '' G)).toReal = f b - f a :=
    (integral_deriv_eq_real_volume_image_positive_interior hab hMono).symm.trans
      hAC.integral_deriv_eq_sub
  have hVolume : volume (f '' G) = volume J := by
    rw [← ENNReal.ofReal_toReal hFin, hLen]
    exact Real.volume_Icc.symm
  apply Measure.restrict_congr_set
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [diff_eq_empty.2 hSub, measure_empty]
  · rw [measure_diff hSub hImgMeas.nullMeasurableSet hFin, hVolume, tsub_self]

private theorem deriv_eq_zero_at_interior_of_not_pos {f : ℝ → ℝ} {a b x : ℝ}
    (hMono : MonotoneOn f (Icc a b)) (hx : x ∈ Ioo a b) (hNotPos : ¬ 0 < deriv f x) :
    deriv f x = 0 := by
  have hNonneg : 0 ≤ deriv f x := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hMono.derivWithin_nonneg
  exact le_antisymm (not_lt.mp hNotPos) hNonneg

/-- Nonnegative one-dimensional substitution for an absolutely continuous nondecreasing
map. Flat segments are included in the source interval and have zero derivative weight.

Math Workspace anchor: h-ad07579b9b5603ea
-/
theorem lintegral_comp_deriv_eq_of_monotone_absolutelyContinuousOnInterval
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval f a b) (hMono : MonotoneOn f (Icc a b))
    (w : ℝ → ℝ≥0∞) :
    (∫⁻ x in Icc a b, w (f x) * ENNReal.ofReal (deriv f x)) =
      ∫⁻ y in Icc (f a) (f b), w y := by
  let G := {x ∈ Ioo a b | 0 < deriv f x}
  let W := fun x ↦ w (f x) * ENNReal.ofReal (deriv f x)
  have hGMeas : MeasurableSet G :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_deriv f))
  have hGSub : G ⊆ Ioo a b := fun _ hx ↦ hx.1
  have hGDeriv (x : ℝ) (hx : x ∈ G) : HasDerivWithinAt f (deriv f x) G x :=
    (differentiableAt_of_deriv_ne_zero hx.2.ne').hasDerivAt.hasDerivWithinAt
  have hGMono : MonotoneOn f G := hMono.mono (hGSub.trans Ioo_subset_Icc_self)
  have hOff (x : ℝ) (hx : x ∈ Ioo a b) (hxG : x ∉ G) : deriv f x = 0 :=
    deriv_eq_zero_at_interior_of_not_pos hMono hx (fun hPos ↦ hxG ⟨hx, hPos⟩)
  have hInd :
      (∫⁻ x in Ioo a b, G.indicator W x) = ∫⁻ x in G, W x := by
    rw [lintegral_indicator hGMeas, Measure.restrict_restrict hGMeas, inter_eq_left.2 hGSub]
  change (∫⁻ x in Icc a b, W x) = _
  rw [← restrict_Ioo_eq_restrict_Icc]
  calc
    _ = ∫⁻ x in Ioo a b, G.indicator W x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases hxG : x ∈ G
      · exact (indicator_of_mem hxG W).symm
      · have hz : W x = 0 := by simp [W, hOff x hx hxG]
        rw [indicator_of_notMem hxG, hz]
    _ = ∫⁻ x in G, W x := hInd
    _ = ∫⁻ y in f '' G, w y := by
      simpa only [W, mul_comm] using
        (lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hGMeas hGDeriv hGMono w).symm
    _ = _ := by
      rw [restrict_volume_image_positive_deriv_eq hab hAC hMono]

/-- A real integrable weight on the target interval pulls back to an integrable
derivative-weighted function on the source interval, with the same signed integral.

Math Workspace anchor: h-ad07579b9b5603ea
-/
theorem intervalIntegrable_comp_mul_deriv_and_integral_eq_of_monotone_absolutelyContinuousOnInterval
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval f a b) (hMono : MonotoneOn f (Icc a b))
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume (f a) (f b)) :
    IntervalIntegrable (fun x ↦ w (f x) * deriv f x) volume a b ∧
      (∫ x in a..b, w (f x) * deriv f x) = ∫ y in f a..f b, w y := by
  let G := {x ∈ Ioo a b | 0 < deriv f x}
  let W := fun x ↦ w (f x) * deriv f x
  have hcd : f a ≤ f b := hMono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hGMeas : MeasurableSet G :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_deriv f))
  have hGSub : G ⊆ Ioo a b := fun _ hx ↦ hx.1
  have hGDeriv (x : ℝ) (hx : x ∈ G) : HasDerivWithinAt f (deriv f x) G x :=
    (differentiableAt_of_deriv_ne_zero hx.2.ne').hasDerivAt.hasDerivWithinAt
  have hGMono : MonotoneOn f G := hMono.mono (hGSub.trans Ioo_subset_Icc_self)
  have hTarget := restrict_volume_image_positive_deriv_eq hab hAC hMono
  have hWI : IntegrableOn w (f '' G) := by
    change Integrable w (volume.restrict (f '' G))
    rw [hTarget]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).1 hw
  have hWG : IntegrableOn W G := by
    simpa only [W, smul_eq_mul, mul_comm] using
      (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hGMeas hGDeriv hGMono w).1 hWI
  have hZero : EqOn W (fun _ ↦ 0) (Ioo a b \ G) := by
    intro x hx
    have hz := deriv_eq_zero_at_interior_of_not_pos hMono hx.1 (fun hPos ↦ hx.2 ⟨hx.1, hPos⟩)
    simp [W, hz]
  have hWIoo : IntegrableOn W (Ioo a b) := by
    have hConst : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo a b \ G) := by simp
    rw [← union_diff_cancel hGSub, integrableOn_union]
    exact ⟨hWG, hConst.congr_fun hZero.symm (measurableSet_Ioo.diff hGMeas)⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hWIoo, ?_⟩
  change (∫ x in a..b, W x) = _
  calc
    _ = ∫ x in Ioo a b, W x := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    _ = ∫ x in G, W x :=
      setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo hGSub hZero
    _ = ∫ y in f '' G, w y := by
      simpa only [W, smul_eq_mul, mul_comm] using
        (integral_image_eq_integral_deriv_smul_of_monotoneOn hGMeas hGDeriv hGMono w).symm
    _ = ∫ y in Icc (f a) (f b), w y := by rw [hTarget]
    _ = _ := by rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]

end MathLibrary.Analysis
