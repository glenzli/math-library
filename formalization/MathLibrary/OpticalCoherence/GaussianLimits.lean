import MathLibrary.OpticalCoherence.GaussianSpectrum
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Filter Asymptotics
open scoped Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def modeD_ratio (e : ℝ) : ℝ := Real.sqrt (1+4*e^2)
def modeShare_ratio (e : ℝ) : ℝ := 2/(1+modeD_ratio e)

theorem modeD_ratio_sq (e : ℝ) : (modeD_ratio e)^2 = 1+4*e^2 :=
  Real.sq_sqrt (by positivity)

theorem modeD_ratio_ge_one (e : ℝ) : 1 ≤ modeD_ratio e := by
  unfold modeD_ratio
  calc
    1 = Real.sqrt (1:ℝ) := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg e])

/-- Math Workspace anchor: h-a7bef91806073b9f。小尺度有效谱数的精确余项。 -/
theorem modeD_ratio_remainder (e : ℝ) :
    modeD_ratio e - (1+2*e^2) = -8*e^4/(1+modeD_ratio e)^2 := by
  let D := modeD_ratio e
  have hD := modeD_ratio_ge_one e
  have hs := modeD_ratio_sq e
  have hp : 0 < 1+D := by dsimp [D]; linarith
  have hmul : (D-1)*(D+1)=4*e^2 := by linarith [show D^2=1+4*e^2 from hs]
  have hh : D - 1 = 4*e^2/(D+1) := (eq_div_iff (by positivity : D+1 ≠ 0)).2 hmul
  change D-(1+2*e^2) = _
  rw [show D-(1+2*e^2) = (D-1)-2*e^2 by ring,hh]
  have he : 4*e^2/(D+1)-2*e^2 = -2*e^2*(D-1)/(D+1) := by
    field_simp [show D+1 ≠ 0 by positivity]; ring
  rw [he,hh]
  change -2*e^2*(4*e^2/(D+1))/(D+1) = -8*e^4/(1+D)^2
  field_simp [hp.ne',show D+1 ≠ 0 by linarith]; ring

/-- Math Workspace anchor: h-a7bef91806073b9f。真实高斯有效谱数的四阶渐近余项。 -/
theorem modeD_ratio_bigO :
    (fun e : ℝ => modeD_ratio e - (1+2*e^2)) =O[𝓝 0] (fun e => e^4) := by
  apply IsBigO.of_bound 2
  apply Eventually.of_forall
  intro e
  have hD := modeD_ratio_ge_one e
  have hp : 0 < (1+modeD_ratio e)^2 := by positivity
  rw [modeD_ratio_remainder,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_div,abs_of_nonpos (show -8*e^4 ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)),abs_of_pos hp,
    abs_of_nonneg (by positivity : 0 ≤ e^4)]
  apply (div_le_iff₀ hp).2
  have hmin : 4 ≤ (1+modeD_ratio e)^2 := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ e^4 by positivity) (sub_nonneg.mpr hmin)]

/-- Math Workspace anchor: h-a7bef91806073b9f。小尺度最大谱份额的精确余项。 -/
theorem modeShare_ratio_remainder (e : ℝ) :
    modeShare_ratio e - (1-e^2) =
      4*e^4*(modeD_ratio e+3)/(1+modeD_ratio e)^3 := by
  let D := modeD_ratio e
  have hD := modeD_ratio_ge_one e
  have hs : D^2 = 1+4*e^2 := modeD_ratio_sq e
  have hh : D-1 = 4*e^2/(D+1) := by
    apply (eq_div_iff (by positivity : D+1 ≠ 0)).2
    nlinarith [hs]
  change 2/(1+D)-(1-e^2) = 4*e^4*(D+3)/(1+D)^3
  have hd : 1+D ≠ 0 := by positivity
  have h : 2/(1+D)-(1-e^2) = e^2*(D-1)*(D+3)/(1+D)^2 := by
    field_simp [hd]
    nlinarith [congrArg (fun t : ℝ => t*(D+1)) hs]
  rw [h,hh]
  field_simp [hd,show D+1 ≠ 0 by linarith]; ring

/-- Math Workspace anchor: h-a7bef91806073b9f。真实最大谱份额的四阶渐近余项。 -/
theorem modeShare_ratio_bigO :
    (fun e : ℝ => modeShare_ratio e - (1-e^2)) =O[𝓝 0] (fun e => e^4) := by
  apply IsBigO.of_bound 2
  apply Eventually.of_forall
  intro e
  let D := modeD_ratio e
  have hD : 1 ≤ D := modeD_ratio_ge_one e
  have hp : 0 < 1+D := by linarith
  have he : 0 ≤ e^4 := by positivity
  rw [modeShare_ratio_remainder,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg he]
  change 4*e^4*(D+3)/(1+D)^3 ≤ 2*e^4
  apply (div_le_iff₀ (pow_pos hp _)).2
  have h1 : D+3 ≤ 2*(1+D) := by linarith
  have h2 : 4 ≤ (1+D)^2 := by nlinarith
  have h3 : 4*(D+3) ≤ 2*(1+D)^3 := by
    calc
      _ ≤ 8*(1+D) := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h2)]
  nlinarith [mul_nonneg he (sub_nonneg.mpr h3)]

theorem modeD_ratio_tendsto_one : Tendsto modeD_ratio (𝓝 0) (𝓝 1) := by
  have h : Continuous modeD_ratio := by unfold modeD_ratio; fun_prop
  simpa [modeD_ratio] using (h.continuousAt (x:=0)).tendsto

theorem modeShare_ratio_tendsto_one : Tendsto modeShare_ratio (𝓝 0) (𝓝 1) := by
  have h : Continuous modeShare_ratio := by
    unfold modeShare_ratio
    apply continuous_const.div (continuous_const.add (by unfold modeD_ratio; fun_prop))
    intro e
    have hh := modeD_ratio_ge_one e
    change 1+modeD_ratio e ≠ 0
    linarith
  convert (h.continuousAt (x:=0)).tendsto using 1
  norm_num [modeShare_ratio,modeD_ratio]

theorem modeD_reciprocal_exact (e : ℝ) (he : 0 < e) :
    modeD_ratio e⁻¹ = Real.sqrt (e^2+4)/e := by
  unfold modeD_ratio
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp [he.ne']

/-- Math Workspace anchor: h-a7bef91806073b9f。反向尺度有效模态数的真实渐近等价。 -/
theorem modeD_reciprocal_equivalent :
    (fun e : ℝ => modeD_ratio e⁻¹) ~[𝓝[>] (0:ℝ)] (fun e => 2/e) := by
  apply isEquivalent_of_tendsto_one
  have h : Continuous (fun e : ℝ => Real.sqrt (e^2+4)/2) := by fun_prop
  have hs4 : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have h0 : Tendsto (fun e : ℝ => Real.sqrt (e^2+4)/2) (𝓝 0) (𝓝 1) := by
    simpa [hs4] using (h.continuousAt (x:=0)).tendsto
  apply (tendsto_nhdsWithin_of_tendsto_nhds h0).congr'
  filter_upwards [eventually_mem_nhdsWithin (a:=0) (s:=Set.Ioi (0:ℝ))] with e he
  have he' : 0 < e := he
  change Real.sqrt (e^2+4)/2 = modeD_ratio e⁻¹ / (2/e)
  rw [modeD_reciprocal_exact e he']
  field_simp [he'.ne']

/-- Math Workspace anchor: h-a7bef91806073b9f。反向尺度有效谱数趋无穷大。 -/
theorem modeD_reciprocal_tendsto_atTop :
    Tendsto (fun e : ℝ => modeD_ratio e⁻¹) (𝓝[>] (0:ℝ)) atTop := by
  have h : Tendsto (fun e : ℝ => 2/e) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : 0 < (2:ℝ))
  exact modeD_reciprocal_equivalent.symm.tendsto_atTop h

/-- Math Workspace anchor: h-a7bef91806073b9f。反向尺度最大谱份额的真实渐近等价。 -/
theorem modeShare_reciprocal_equivalent :
    (fun e : ℝ => modeShare_ratio e⁻¹) ~[𝓝[>] (0:ℝ)] (fun e => e) := by
  apply isEquivalent_of_tendsto_one
  have hden : ContinuousAt (fun e : ℝ => e+Real.sqrt (e^2+4)) 0 := by fun_prop
  have h0 : Tendsto (fun e : ℝ => 2/(e+Real.sqrt (e^2+4))) (𝓝 0) (𝓝 1) := by
    have hc := (tendsto_const_nhds (x:=(2:ℝ)) (f:=𝓝 (0:ℝ))).div hden.tendsto (by norm_num)
    have hs4 : Real.sqrt 4 = 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    simpa [hs4] using hc
  apply (tendsto_nhdsWithin_of_tendsto_nhds h0).congr'
  filter_upwards [eventually_mem_nhdsWithin (a:=0) (s:=Set.Ioi (0:ℝ))] with e he
  have he' : 0 < e := he
  change (2/(e+Real.sqrt (e^2+4))) = modeShare_ratio e⁻¹ / e
  unfold modeShare_ratio
  rw [modeD_reciprocal_exact e he']
  have hp : 0 < Real.sqrt (e^2+4) := by positivity
  have h1 : 1 + Real.sqrt (e^2+4)/e ≠ 0 := by positivity
  field_simp [he'.ne',h1,show e+Real.sqrt (e^2+4) ≠ 0 by positivity]

/-- Math Workspace anchor: h-a7bef91806073b9f。反向尺度归一化最大谱份额趋零。 -/
theorem modeShare_reciprocal_tendsto_zero :
    Tendsto (fun e : ℝ => modeShare_ratio e⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  modeShare_reciprocal_equivalent.symm.tendsto_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto)

/-- Math Workspace anchor: h-a7bef91806073b9f。与原真实高斯谱量的精确比值对应。 -/
theorem mode_ratios_actual (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 < I0) :
    gaussianCoherenceD s l = modeD_ratio (s/l) ∧
      gaussianCoherenceD s l = modeD_ratio (l/s)⁻¹ ∧
      gaussianModeLambda s l I0 / gaussianCoherenceTrace s I0 = modeShare_ratio (s/l) ∧
      gaussianModeLambda s l I0 / gaussianCoherenceTrace s I0 = modeShare_ratio (l/s)⁻¹ := by
  have h : gaussianCoherenceD s l = modeD_ratio (s/l) := by
    unfold gaussianCoherenceD modeD_ratio
    congr 1
    ring
  have h' : gaussianCoherenceD s l = modeD_ratio (l/s)⁻¹ := by
    rw [h,inv_div]
  refine ⟨h,h',?_,?_⟩
  · rw [gaussian_mode_lambda_fraction s l I0 hs hl hI,h,modeShare_ratio]
  · rw [gaussian_mode_lambda_fraction s l I0 hs hl hI,h',modeShare_ratio]

end MathLibrary.OpticalCoherence
