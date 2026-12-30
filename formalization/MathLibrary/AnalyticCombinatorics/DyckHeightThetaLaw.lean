import MathLibrary.AnalyticCombinatorics.DyckHeightPowerRoofExercise
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace MathLibrary.AnalyticCombinatorics
open Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckThetaHeightSeries_nonneg (x : ℝ) : 0≤dyckThetaHeightSeries x := by
  by_cases hx : 0<x
  · exact (dyckThetaHeightSeries_small_bound x hx).1
  · simp [dyckThetaHeightSeries,hx]

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckThetaHeightSeries_le_one (x : ℝ) : dyckThetaHeightSeries x≤1 := by
  by_cases hx : 0<x
  · apply le_of_tendsto_of_tendsto' (dyckHeightFiniteCDF_tendsto x hx) tendsto_const_nhds
    intro n
    exact (dyckRoofProbability_bounds n (dyckHeightRoof n x)).2
  · simp [dyckThetaHeightSeries,hx]

/-- Genuine monotonicity follows from the exact finite cap events and
their proved pointwise limits; it is not assumed of the theta series. Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckThetaHeightSeries_mono : Monotone dyckThetaHeightSeries := by
  intro x y hxy
  by_cases hx : 0<x
  · have hy : 0<y:=lt_of_lt_of_le hx hxy
    apply le_of_tendsto_of_tendsto' (dyckHeightFiniteCDF_tendsto x hx)
      (dyckHeightFiniteCDF_tendsto y hy)
    intro n
    apply dyckRoofProbability_mono
    unfold dyckHeightRoof
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hxy (Real.sqrt_nonneg _))
  · simpa [dyckThetaHeightSeries,hx] using dyckThetaHeightSeries_nonneg y

/-- Locally uniform summability on each strictly positive Gaussian
parameter interval gives genuine continuity of the weighted sum. Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckThetaWeightedSum_continuousAt (a : ℝ) (ha:0<a) :
    ContinuousAt (fun b:ℝ=>∑' n,dyckThetaGaussianTerm b n) a := by
  let s : Set ℝ:=Ioi (a/2)
  have hf : ∀ n:ℕ, ContinuousOn (fun b:ℝ=>dyckThetaGaussianTerm b n) s:=by
    intro n
    unfold dyckThetaGaussianTerm
    fun_prop
  have hu := dyckThetaGaussianTerm_summable (a/2) (by positivity)
  have hbound : ∀ n b, b∈s→‖dyckThetaGaussianTerm b n‖≤dyckThetaGaussianTerm (a/2) n:=by
    intro n b hb
    change a/2<b at hb
    rw [Real.norm_eq_abs,abs_of_pos (dyckThetaGaussianTerm_pos _ _)]
    unfold dyckThetaGaussianTerm
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb.le) (sq_nonneg _)
  have hc := continuousOn_tsum hf hu hbound
  have hmem : s∈𝓝 a:=Ioi_mem_nhds (by linarith)
  exact (hc a (by change a/2<a; linarith)).continuousAt hmem

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckThetaHeightSeries_continuous : Continuous dyckThetaHeightSeries := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0<x
  · have harg : ContinuousAt (fun y:ℝ=>Real.pi^2/y^2) x:=
      continuousAt_const.div (continuousAt_id.pow 2) (by positivity)
    have hsum : ContinuousAt (fun y:ℝ=>∑' n,dyckThetaGaussianTerm (Real.pi^2/y^2) n) x:=
      ContinuousAt.comp (f:=fun y:ℝ=>Real.pi^2/y^2) (x:=x)
        (dyckThetaWeightedSum_continuousAt (Real.pi^2/x^2) (by positivity)) harg
    have hcoef : ContinuousAt (fun y:ℝ=>4*Real.pi^(5/2:ℝ)/y^3) x:=
      continuousAt_const.div (continuousAt_id.pow 3) (by positivity)
    have h := hcoef.mul hsum
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact if_pos hy
  · have hglob (y:ℝ) : dyckThetaHeightSeries y≤dyckThetaSmallBoundConstant*max y 0:=by
      by_cases hy : 0<y
      · rw [max_eq_left hy.le]
        exact (dyckThetaHeightSeries_small_bound y hy).2
      · simp [dyckThetaHeightSeries,hy,max_eq_right (le_of_not_gt hy)]
    have hcont : Continuous (fun y:ℝ=>dyckThetaSmallBoundConstant*max y 0):=
      continuous_const.mul (continuous_id.max continuous_const)
    have hlim := hcont.continuousAt (x:=x) |>.tendsto
    rw [show dyckThetaSmallBoundConstant*max x 0=0 by simp [max_eq_right (le_of_not_gt hx)]] at hlim
    change Tendsto dyckThetaHeightSeries (𝓝 x) (𝓝 (dyckThetaHeightSeries x))
    rw [dyckThetaHeightSeries,if_neg hx]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      dyckThetaHeightSeries_nonneg hglob

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckThetaHeightSeries_tendsto_zero_atBot :
    Tendsto dyckThetaHeightSeries atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  simp [dyckThetaHeightSeries,not_lt.mpr hx]

/-- The actual distribution function, bundled for Mathlib's
Lebesgue–Stieltjes measure. Math Workspace anchor: h-3ffccadb8690c04b -/
def dyckHeightStieltjes : StieltjesFunction ℝ where
  toFun:=dyckThetaHeightSeries
  mono':=dyckThetaHeightSeries_mono
  right_continuous':=fun _=>dyckThetaHeightSeries_continuous.continuousAt.continuousWithinAt

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
def dyckHeightLimitMeasure : Measure ℝ := dyckHeightStieltjes.measure

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
instance dyckHeightLimitMeasure_probability : IsProbabilityMeasure dyckHeightLimitMeasure :=
  dyckHeightStieltjes.isProbabilityMeasure dyckThetaHeightSeries_tendsto_zero_atBot
    dyckThetaHeightSeries_tendsto_one

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckHeightLimitMeasure_Iic (x : ℝ) :
    dyckHeightLimitMeasure (Iic x)=ENNReal.ofReal (dyckThetaHeightSeries x) := by
  unfold dyckHeightLimitMeasure
  rw [dyckHeightStieltjes.measure_Iic dyckThetaHeightSeries_tendsto_zero_atBot]
  change ENNReal.ofReal (dyckThetaHeightSeries x-0)=_
  simp

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckHeightLimitMeasure_Ioi (x : ℝ) :
    dyckHeightLimitMeasure (Ioi x)=ENNReal.ofReal (1-dyckThetaHeightSeries x) :=
  dyckHeightStieltjes.measure_Ioi dyckThetaHeightSeries_tendsto_one x

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckHeightLimitMeasure_ae_nonneg : ∀ᵐ x ∂dyckHeightLimitMeasure, 0≤x := by
  rw [ae_iff]
  have hzero : dyckHeightLimitMeasure (Iic 0)=0:=by
    rw [dyckHeightLimitMeasure_Iic]
    simp [dyckThetaHeightSeries]
  exact measure_mono_null (fun x hx=>le_of_lt (lt_of_not_ge hx)) hzero

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckHeightTail_nonneg (x : ℝ) : 0≤1-dyckThetaHeightSeries x :=
  sub_nonneg.mpr (dyckThetaHeightSeries_le_one x)

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckHeightTail_integrable : IntegrableOn (fun x:ℝ=>1-dyckThetaHeightSeries x) (Ioi 0) := by
  have hc : Continuous (fun x:ℝ=>1-dyckThetaHeightSeries x):=
    continuous_const.sub dyckThetaHeightSeries_continuous
  have hsmall : IntegrableOn (fun x:ℝ=>1-dyckThetaHeightSeries x) (Ioc 0 1):=
    (hc.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioc_subset_Icc_self
  have hbase : IntegrableOn (fun x:ℝ=>(16*dyckInverseSquareSum)*x^(-2:ℝ)) (Ioi 1):=
    (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num)
    (show (0:ℝ)<1 by norm_num)).const_mul (16*dyckInverseSquareSum)
  have hbase' : IntegrableOn (fun x:ℝ=>16*dyckInverseSquareSum/x^2) (Ioi 1):=by
    apply hbase.congr_fun _ measurableSet_Ioi
    intro x hx
    change (16*dyckInverseSquareSum)*x^(-2:ℝ)=16*dyckInverseSquareSum/x^2
    rw [Real.rpow_neg (show 0≤x by exact le_of_lt (lt_trans zero_lt_one hx)),Real.rpow_two,div_eq_mul_inv]
  have hlarge : IntegrableOn (fun x:ℝ=>1-dyckThetaHeightSeries x) (Ioi 1):=by
    apply hbase'.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs] using dyckThetaHeightSeries_large_bound x (lt_trans zero_lt_one hx)
  have he : Ioc (0:ℝ) 1∪Ioi 1=Ioi 0:=by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨hx,_⟩|hx)
      · exact hx
      · linarith
    · intro hx
      by_cases h:x≤1
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [←he]
  exact hsmall.union hlarge

/-- The identity random variable genuinely has finite expectation
under the exact theta law. This is proved via nonnegative layer cake
and the integrable tail, not assumed in the calculation. Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckHeightLimitMeasure_integrable : Integrable (fun x:ℝ=>x) dyckHeightLimitMeasure := by
  apply (lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable
    dyckHeightLimitMeasure_ae_nonneg).1
  change (∫⁻ a:ℝ,ENNReal.ofReal a ∂dyckHeightLimitMeasure)≠∞
  rw [lintegral_eq_lintegral_meas_lt dyckHeightLimitMeasure dyckHeightLimitMeasure_ae_nonneg
    measurable_id.aemeasurable]
  change (∫⁻ t in Ioi (0:ℝ),dyckHeightLimitMeasure (Ioi t))≠∞
  simp_rw [dyckHeightLimitMeasure_Ioi]
  exact (dyckHeightTail_integrable.lintegral_lt_top).ne

/-- Math Workspace anchor: h-3ffccadb8690c04b -/
theorem dyckHeightLimitMeasure_mean_eq_tail :
    (∫ x:ℝ,x ∂dyckHeightLimitMeasure)=∫ t in Ioi (0:ℝ),1-dyckThetaHeightSeries t := by
  rw [dyckHeightLimitMeasure_integrable.integral_eq_integral_meas_lt dyckHeightLimitMeasure_ae_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change (dyckHeightLimitMeasure (Ioi t)).toReal=1-dyckThetaHeightSeries t
  rw [dyckHeightLimitMeasure_Ioi,ENNReal.toReal_ofReal (dyckHeightTail_nonneg t)]

end
end MathLibrary.AnalyticCombinatorics
