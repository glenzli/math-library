import MathLibrary.OpticalCoherence.GeometricModeEnergy
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 800000
noncomputable section
namespace MathLibrary.OpticalCoherence

theorem geometric_mode_le_scale (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1) (j : ℕ) :
    geometricModeWeight L b j ≤ L := by
  unfold geometricModeWeight
  exact mul_le_of_le_one_right hL.le (pow_le_one₀ hb.le hb1.le)

theorem geometric_mode_abs_parameter (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) (j : ℕ) :
    |t*geometricModeWeight L b j| < 1 := by
  rw [abs_mul,abs_of_pos (geometric_mode_positive L b hL hb j)]
  exact (mul_le_mul_of_nonneg_left (geometric_mode_le_scale L b hL hb hb1 j) (abs_nonneg t)).trans_lt ht

theorem geometric_mode_log_summable (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) :
    Summable (fun j => -Real.log (1-t*geometricModeWeight L b j)) := by
  let w := geometricModeWeight L b
  have hw := geometric_mode_positive L b hL hb
  have hws := geometric_mode_summable L b hb hb1
  apply ((hws.mul_left |t|).div_const (1-|t| *L)).of_norm_bounded
  intro j
  have hj := geometric_mode_abs_parameter L b hL hb hb1 t ht j
  have ha := Real.abs_log_sub_add_sum_range_le hj 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,zero_add,pow_one] at ha
  rw [Real.norm_eq_abs,abs_neg]
  have hden : (1-|t| *L) ≤ 1-|t*w j| := by
    rw [abs_mul,abs_of_pos (hw j)]
    have h := mul_le_mul_of_nonneg_left (geometric_mode_le_scale L b hL hb hb1 j) (abs_nonneg t)
    linarith
  calc
    _ ≤ |t*w j|/(1-|t*w j|) := ha
    _ ≤ |t*w j|/(1-|t| *L) := div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hden
    _ = _ := by rw [abs_mul,abs_of_pos (hw j)]

theorem geometric_mode_parameter (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) (j : ℕ) :
    t < 1/geometricModeWeight L b j := by
  apply (lt_div_iff₀ (geometric_mode_positive L b hL hb j)).mpr
  exact (le_abs_self _).trans_lt (geometric_mode_abs_parameter L b hL hb hb1 t ht j)

theorem geometric_mode_partial_mgf_tendsto (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) :
    let w := geometricModeWeight L b
    Tendsto (fun J => mgf (countableModePartial J) (countableModeMeasure w) t) atTop
      (𝓝 (Real.exp (∑' j, -Real.log (1-t*w j)))) := by
  dsimp only
  let w := geometricModeWeight L b
  have hJ (J : ℕ) : mgf (countableModePartial J) (countableModeMeasure w) t =
      Real.exp (∑ j ∈ Finset.range J,-Real.log (1-t*w j)) := by
    rw [countable_mode_partial_mgf w (geometric_mode_positive L b hL hb) J t
      (geometric_mode_parameter L b hL hb hb1 t ht),Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    have hj := geometric_mode_abs_parameter L b hL hb hb1 t ht j
    have hp : 0 < 1-t*w j := by linarith [le_abs_self (t*w j)]
    rw [Real.exp_neg,Real.exp_log hp,mul_comm t (w j)]
  change Tendsto (fun J => mgf (countableModePartial J) (countableModeMeasure w) t) atTop _
  simp_rw [hJ]
  exact (Real.continuous_exp.tendsto _).comp (geometric_mode_log_summable L b hL hb hb1 t ht).hasSum.tendsto_sum_nat

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。实际全量 MGF 由单调及控制收敛求得。 -/
theorem geometric_mode_actual_mgf (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) :
    let w := geometricModeWeight L b
    mgf countableModeTotal (countableModeMeasure w) t = Real.exp (∑' j,-Real.log (1-t*w j)) := by
  dsimp only
  let w := geometricModeWeight L b
  let μ := countableModeMeasure w
  have hw := geometric_mode_positive L b hL hb
  have hws := geometric_mode_summable L b hb hb1
  have hlim := geometric_mode_partial_mgf_tendsto L b hL hb hb1 t ht
  dsimp only at hlim
  by_cases htn : t ≤ 0
  · have h := countable_mode_laplace_tendsto w hw hws (-t) (neg_nonneg.mpr htn)
    rw [neg_neg] at h
    exact tendsto_nhds_unique h hlim
  · have htp : 0 ≤ t := le_of_lt (lt_of_not_ge htn)
    let F := fun J (p:CountableModeSample) => ENNReal.ofReal (Real.exp (t*countableModePartial J p))
    let G := fun p:CountableModeSample => ENNReal.ofReal (Real.exp (t*countableModeTotal p))
    have hFm : ∀ J, AEMeasurable (F J) μ := by
      intro J
      exact (Real.measurable_exp.comp (measurable_const.mul (countable_mode_partial_measurable J))).aemeasurable.ennreal_ofReal
    have hmon : ∀ᵐ p ∂μ, Monotone (fun J => F J p) := by
      filter_upwards with p
      intro J K hJK
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ htp
      unfold countableModePartial
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJK)
        (fun j _ _ => countable_mode_coordinate_nonneg j p)
    have hconv : ∀ᵐ p ∂μ, Tendsto (fun J => F J p) atTop (𝓝 (G p)) := by
      filter_upwards [countable_mode_partial_tendsto w hw hws] with p hp
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (hp.const_mul t))
    have hlin := lintegral_tendsto_of_tendsto_of_monotone hFm hmon hconv
    have hlink (J : ℕ) : (∫⁻ p,F J p ∂μ) = ENNReal.ofReal (mgf (countableModePartial J) μ t) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal
        (countable_mode_partial_exp_integrable w hw J t (geometric_mode_parameter L b hL hb hb1 t ht))
        (Eventually.of_forall fun p => (Real.exp_pos _).le)
    simp_rw [hlink] at hlin
    have htarget : (∫⁻ p,G p ∂μ) = ENNReal.ofReal (Real.exp (∑' j,-Real.log (1-t*w j))) :=
      tendsto_nhds_unique hlin ((ENNReal.continuous_ofReal.tendsto _).comp hlim)
    unfold mgf
    have hmeas : AEStronglyMeasurable (fun p => Real.exp (t*countableModeTotal p)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul (countable_mode_total_aemeasurable w hw hws).aestronglyMeasurable)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => (Real.exp_pos _).le) hmeas]
    change (∫⁻ p,G p ∂μ).toReal = _
    rw [htarget,ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。实际全量指数函数可积。 -/
theorem geometric_mode_exp_integrable (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| * L < 1) :
    Integrable (fun p => Real.exp (t*countableModeTotal p)) (countableModeMeasure (geometricModeWeight L b)) := by
  apply mgf_pos_iff.mp
  rw [geometric_mode_actual_mgf L b hL hb hb1 t ht]
  exact Real.exp_pos _

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。真实 cgf 对数和。 -/
theorem geometric_mode_actual_cgf (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) :
    cgf countableModeTotal (countableModeMeasure (geometricModeWeight L b)) t =
      ∑' j, -Real.log (1-t*geometricModeWeight L b j) := by
  unfold cgf
  rw [geometric_mode_actual_mgf L b hL hb hb1 t ht,Real.log_exp]


def geometricModeCoeff (L b : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => L^(m+1)/((m+1)*(1-b^(m+1)))

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。真实双重级数的绝对可和。 -/
theorem geometric_mode_double_summable (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) :
    Summable (fun z:ℕ×ℕ => (t*geometricModeWeight L b z.2)^(z.1+1)/(z.1+1)) := by
  let r := |t| *L
  have hr : 0 ≤ r := mul_nonneg (abs_nonneg _) hL.le
  have hbgeom := summable_geometric_of_lt_one hb.le hb1
  have hrgeom := summable_geometric_of_lt_one hr ht
  have hbound : Summable (fun z:ℕ×ℕ => r^(z.1+1)*b^z.2) := by
    have hpos : 0 ≤ (fun z:ℕ×ℕ => r^(z.1+1)*b^z.2) :=
      fun z => mul_nonneg (pow_nonneg hr _) (pow_nonneg hb.le _)
    apply (summable_prod_of_nonneg hpos).mpr
    refine ⟨fun k => hbgeom.mul_left (r^(k+1)),?_⟩
    simp_rw [tsum_mul_left]
    exact ((summable_nat_add_iff 1).mpr hrgeom).mul_right _
  apply hbound.of_norm_bounded
  intro z
  have hz : 1 ≤ (z.1:ℝ)+1 := by have hn : 0 ≤ (z.1:ℝ) := Nat.cast_nonneg _; linarith
  have hbj : 0 ≤ b^z.2 := pow_nonneg hb.le _
  have hb1j : b^z.2 ≤ 1 := pow_le_one₀ hb.le hb1.le
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_mul,abs_of_pos (geometric_mode_positive L b hL hb _),
    abs_of_nonneg (by linarith : 0 ≤ (z.1:ℝ)+1)]
  unfold geometricModeWeight
  change (|t| *(L*b^z.2))^(z.1+1)/((z.1:ℝ)+1) ≤ r^(z.1+1)*b^z.2
  rw [← mul_assoc,mul_pow]
  calc
    _ ≤ r^(z.1+1)*(b^z.2)^(z.1+1) :=
      div_le_self (mul_nonneg (pow_nonneg hr _) (pow_nonneg hbj _)) hz
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      rw [pow_succ]
      exact mul_le_of_le_one_left hbj (pow_le_one₀ hbj hb1j)

theorem geometric_mode_inner_power_sum (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (k : ℕ) :
    (∑' j, (t*geometricModeWeight L b j)^(k+1)/(k+1)) =
      geometricModeCoeff L b (k+1)*t^(k+1) := by
  simp only [mul_pow,div_eq_mul_inv,geometricModeCoeff]
  rw [show (fun j:ℕ => t^(k+1)*(geometricModeWeight L b j)^(k+1)*((k:ℝ)+1)⁻¹) =
    fun j => (t^(k+1)*((k:ℝ)+1)⁻¹)*(geometricModeWeight L b j)^(k+1) by
      funext j;ring]
  rw [tsum_mul_left,geometric_mode_power_sum L b hL hb hb1 (k+1) (by omega)]
  field_simp [show (k:ℝ)+1 ≠ 0 by positivity,
    (sub_pos.mpr (pow_lt_one₀ hb.le hb1 (by omega : k+1 ≠ 0))).ne']

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。真实 cgf 交换求和所得收敛幂级数。 -/
theorem geometric_mode_cgf_series (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) (ht : |t| *L < 1) :
    HasSum (fun m => geometricModeCoeff L b m * t^m)
      (cgf countableModeTotal (countableModeMeasure (geometricModeWeight L b)) t) := by
  let f : ℕ → ℕ → ℝ := fun k j => (t*geometricModeWeight L b j)^(k+1)/((k:ℝ)+1)
  have hf : Summable (Function.uncurry f) := geometric_mode_double_summable L b hL hb hb1 t ht
  have hinner (k : ℕ) : (∑' j, f k j) = geometricModeCoeff L b (k+1)*t^(k+1) :=
    geometric_mode_inner_power_sum L b hL hb hb1 t k
  have hout (j : ℕ) : (∑' k, f k j) = -Real.log (1-t*geometricModeWeight L b j) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (geometric_mode_abs_parameter L b hL hb hb1 t ht j)).tsum_eq
  have hfs : Summable (fun k => ∑' j, f k j) := hf.prod
  have hs : Summable (fun k => geometricModeCoeff L b (k+1)*t^(k+1)) :=
    hfs.congr hinner
  have heq : (∑' k, geometricModeCoeff L b (k+1)*t^(k+1)) =
      cgf countableModeTotal (countableModeMeasure (geometricModeWeight L b)) t := calc
    _ = ∑' k, ∑' j, f k j := tsum_congr fun k => (hinner k).symm
    _ = ∑' j, ∑' k, f k j := hf.tsum_comm.symm
    _ = ∑' j,-Real.log (1-t*geometricModeWeight L b j) := tsum_congr hout
    _ = _ := (geometric_mode_actual_cgf L b hL hb hb1 t ht).symm
  have hsum : HasSum (fun k => geometricModeCoeff L b (k+1)*t^(k+1))
      (cgf countableModeTotal (countableModeMeasure (geometricModeWeight L b)) t) := heq ▸ hs.hasSum
  have hh := (hasSum_nat_add_iff (f := fun m => geometricModeCoeff L b m * t^m) 1).mp hsum
  simpa [geometricModeCoeff] using hh

theorem geometric_mode_coeff_nonneg (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (m : ℕ) : 0 ≤ geometricModeCoeff L b m := by
  cases m with
  | zero => simp [geometricModeCoeff]
  | succ k =>
    unfold geometricModeCoeff
    apply div_nonneg (pow_nonneg hL.le _) (mul_nonneg (by positivity) _)
    exact sub_nonneg.mpr (pow_le_one₀ hb.le hb1.le)

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。真实解析幂级数邻域。 -/
theorem geometric_mode_cgf_analytic (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1) :
    HasFPowerSeriesOnBall (cgf countableModeTotal (countableModeMeasure (geometricModeWeight L b)))
      (FormalMultilinearSeries.ofScalars ℝ (geometricModeCoeff L b)) 0
      (ENNReal.ofReal (1/(2*L))) := by
  let R : NNReal := ⟨1/(2*L),by positivity⟩
  have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
  have hRlt : |(R:ℝ)| *L < 1 := by
    rw [abs_of_pos hR]
    dsimp [R]
    field_simp [hL.ne']
    norm_num
  have hsum := (geometric_mode_cgf_series L b hL hb hb1 (R:ℝ) hRlt).summable
  have hrad : (R:ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ (geometricModeCoeff L b)).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    simpa only [FormalMultilinearSeries.ofScalars_norm,Real.norm_of_nonneg
      (geometric_mode_coeff_nonneg L b hL hb hb1 _)] using hsum
  refine ⟨?_,?_,?_⟩
  · rw [show ENNReal.ofReal (1/(2*L)) = (R:ℝ≥0∞) by
      change ENNReal.ofReal ((R:NNReal):ℝ) = _
      exact ENNReal.ofReal_coe_nnreal]
    exact hrad
  · exact ENNReal.ofReal_pos.mpr (by positivity)
  · intro y hy
    have hy' : |y| < 1/(2*L) := by
      rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hy
      exact hy
    have hyt : |y| *L < 1 := by
      have h := (lt_div_iff₀ (show 0 < 2*L by positivity)).mp hy'
      linarith
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using
      geometric_mode_cgf_series L b hL hb hb1 y hyt

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。任意正阶实际迭代导数公式。 -/
theorem geometric_mode_actual_cumulant (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (m : ℕ) (hm : 0 < m) :
    iteratedDeriv m (cgf countableModeTotal (countableModeMeasure (geometricModeWeight L b))) 0 =
      ((m-1).factorial:ℝ)*L^m/(1-b^m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [iteratedDeriv_eq_iteratedFDeriv,← (geometric_mode_cgf_analytic L b hL hb hb1).factorial_smul 1]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one,
    geometricModeCoeff,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.succ_sub_one]
  field_simp [show (k:ℝ)+1 ≠ 0 by positivity,
    (sub_pos.mpr (pow_lt_one₀ hb.le hb1 (by omega : k+1 ≠ 0))).ne']

end MathLibrary.OpticalCoherence
