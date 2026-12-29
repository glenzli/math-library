import MathLibrary.OpticalCoherence.ModeEnergyLaw
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.ConditionalProbability

open MeasureTheory Filter ProbabilityTheory Set InnerProductSpace
open scoped ENNReal MeasureTheory Topology InnerProductSpace ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def twoModeEnergyMeasure (a b : ℝ) : Measure ℝ :=
  Measure.map (fun p:ℝ×ℝ => p.1+p.2) ((modeEnergyMeasure a).prod (modeEnergyMeasure b))

instance twoModeEnergyProbability (a b : ℝ) : IsProbabilityMeasure (twoModeEnergyMeasure a b) := by
  unfold twoModeEnergyMeasure
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- Math Workspace anchor: h-94ee555e535d150e。真实独立 Gaussian 双模态平方能量和。 -/
theorem two_mode_actual_gaussian_pair (a b : ℝ) :
    twoModeEnergyMeasure a b =
      Measure.map (fun p:(ℝ×ℝ)×(ℝ×ℝ) => modeSquaredRadius p.1+modeSquaredRadius p.2)
        ((modeGaussianPair a).prod (modeGaussianPair b)) := by
  unfold twoModeEnergyMeasure modeEnergyMeasure
  rw [Measure.map_prod_map _ _ mode_squared_radius_measurable mode_squared_radius_measurable,
    Measure.map_map (by fun_prop) (mode_squared_radius_measurable.prodMap mode_squared_radius_measurable)]
  rfl

/-- Math Workspace anchor: h-94ee555e535d150e。真实能量和的指数概率卷积。 -/
theorem two_mode_exponential_convolution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    twoModeEnergyMeasure a b = (expMeasure (1/a)).conv (expMeasure (1/b)) := by
  unfold twoModeEnergyMeasure
  rw [mode_energy_exponential a ha,mode_energy_exponential b hb]
  rfl

/-- Math Workspace anchor: h-94ee555e535d150e。真实双模态矩生成函数。 -/
theorem two_mode_actual_mgf (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hta : t < 1/a) (htb : t < 1/b) :
    mgf id (twoModeEnergyMeasure a b) t = 1/((1-a*t)*(1-b*t)) := by
  rw [mgf,twoModeEnergyMeasure,
    integral_map (by fun_prop : AEMeasurable (fun p:ℝ×ℝ => p.1+p.2) _)
      (by fun_prop)]
  have hi (p : ℝ×ℝ) : Real.exp (t*id (p.1+p.2)) = Real.exp (t*p.1)*Real.exp (t*p.2) := by
    rw [id,mul_add,Real.exp_add]
  simp_rw [hi]
  have h : (∫ p:ℝ×ℝ, Real.exp (t*p.1)*Real.exp (t*p.2) ∂(modeEnergyMeasure a).prod (modeEnergyMeasure b)) =
      (∫ x:ℝ, Real.exp (t*x) ∂modeEnergyMeasure a) *
        (∫ x:ℝ, Real.exp (t*x) ∂modeEnergyMeasure b) :=
    integral_prod_mul (μ:=modeEnergyMeasure a) (ν:=modeEnergyMeasure b) (fun x:ℝ => Real.exp (t*x)) (fun y:ℝ => Real.exp (t*y))
  rw [h,mode_energy_exponential a ha,mode_energy_exponential b hb,
    exponential_actual_mgf (1/a) t (by positivity) hta,
    exponential_actual_mgf (1/b) t (by positivity) htb]
  have h1 : 0 < 1-a*t := by
    apply sub_pos.mpr
    have h := (lt_div_iff₀ ha).mp hta
    linarith
  have h2 : 0 < 1-b*t := by
    apply sub_pos.mpr
    have h := (lt_div_iff₀ hb).mp htb
    linarith
  have h3 : 0 < 1/a-t := sub_pos.mpr hta
  have h4 : 0 < 1/b-t := sub_pos.mpr htb
  field_simp [ha.ne',hb.ne',h1.ne',h2.ne',h3.ne',h4.ne']

def twoModeLogMGF (a b t : ℝ) : ℝ :=
  -Real.log (1-a*t)-Real.log (1-b*t)

def twoModeFirstDerivative (a b t : ℝ) : ℝ :=
  a/(1-a*t)+b/(1-b*t)

def twoModeSecondDerivative (a b t : ℝ) : ℝ :=
  a^2/(1-a*t)^2+b^2/(1-b*t)^2

def twoModeThirdDerivative (a b t : ℝ) : ℝ :=
  2*a^3/(1-a*t)^3+2*b^3/(1-b*t)^3

theorem two_mode_cgf_near_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    cgf id (twoModeEnergyMeasure a b) =ᶠ[𝓝 0] twoModeLogMGF a b := by
  have hta : ∀ᶠ t:ℝ in 𝓝 0, t < 1/a := gt_mem_nhds (by positivity)
  have htb : ∀ᶠ t:ℝ in 𝓝 0, t < 1/b := gt_mem_nhds (by positivity)
  filter_upwards [hta,htb] with t hta htb
  have h1 : 0 < 1-a*t := by
    have h := (lt_div_iff₀ ha).mp hta
    linarith
  have h2 : 0 < 1-b*t := by
    have h := (lt_div_iff₀ hb).mp htb
    linarith
  unfold cgf twoModeLogMGF
  rw [two_mode_actual_mgf a b t ha hb hta htb,one_div,Real.log_inv,
    Real.log_mul h1.ne' h2.ne']
  ring

theorem two_mode_log_first_deriv (a b t : ℝ) (h1 : 1-a*t ≠ 0) (h2 : 1-b*t ≠ 0) :
    HasDerivAt (twoModeLogMGF a b) (twoModeFirstDerivative a b t) t := by
  have ha : HasDerivAt (fun x:ℝ => 1-a*x) (-a) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul a) using 1; ring
  have hb : HasDerivAt (fun x:ℝ => 1-b*x) (-b) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul b) using 1; ring
  have h := (ha.log h1).neg.sub (hb.log h2)
  convert h using 1
  unfold twoModeFirstDerivative
  ring

theorem two_mode_first_second_deriv (a b t : ℝ) (h1 : 1-a*t ≠ 0) (h2 : 1-b*t ≠ 0) :
    HasDerivAt (twoModeFirstDerivative a b) (twoModeSecondDerivative a b t) t := by
  have ha : HasDerivAt (fun x:ℝ => 1-a*x) (-a) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul a) using 1; ring
  have hb : HasDerivAt (fun x:ℝ => 1-b*x) (-b) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul b) using 1; ring
  have h := ((hasDerivAt_const t a).div ha h1).add ((hasDerivAt_const t b).div hb h2)
  convert h using 1
  unfold twoModeSecondDerivative
  ring

theorem two_mode_second_third_deriv (a b t : ℝ) (h1 : 1-a*t ≠ 0) (h2 : 1-b*t ≠ 0) :
    HasDerivAt (twoModeSecondDerivative a b) (twoModeThirdDerivative a b t) t := by
  have ha : HasDerivAt (fun x:ℝ => 1-a*x) (-a) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul a) using 1; ring
  have hb : HasDerivAt (fun x:ℝ => 1-b*x) (-b) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul b) using 1; ring
  have h := ((hasDerivAt_const t (a^2)).div (ha.pow 2) (pow_ne_zero 2 h1)).add
    ((hasDerivAt_const t (b^2)).div (hb.pow 2) (pow_ne_zero 2 h2))
  convert h using 1
  unfold twoModeThirdDerivative
  simp only [Pi.pow_apply]
  norm_num
  field_simp [h1,h2]

/-- Math Workspace anchor: h-94ee555e535d150e。真实累积生成函数的一二三阶导数。 -/
theorem two_mode_cumulants (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let f := cgf id (twoModeEnergyMeasure a b)
    iteratedDeriv 1 f 0 = a+b ∧ iteratedDeriv 2 f 0 = a^2+b^2 ∧
      iteratedDeriv 3 f 0 = 2*a^3+2*b^3 := by
  let f := cgf id (twoModeEnergyMeasure a b)
  have hf := two_mode_cgf_near_zero a b ha hb
  have hne1 : ∀ᶠ t:ℝ in 𝓝 0, 1-a*t ≠ 0 := by
    apply ContinuousAt.eventually_ne (by fun_prop : ContinuousAt (fun t:ℝ => 1-a*t) 0)
    simp
  have hne2 : ∀ᶠ t:ℝ in 𝓝 0, 1-b*t ≠ 0 := by
    apply ContinuousAt.eventually_ne (by fun_prop : ContinuousAt (fun t:ℝ => 1-b*t) 0)
    simp
  have h1 : deriv (twoModeLogMGF a b) =ᶠ[𝓝 0] twoModeFirstDerivative a b := by
    filter_upwards [hne1,hne2] with t h1 h2
    exact (two_mode_log_first_deriv a b t h1 h2).deriv
  have h2 : deriv (twoModeFirstDerivative a b) =ᶠ[𝓝 0] twoModeSecondDerivative a b := by
    filter_upwards [hne1,hne2] with t h1 h2
    exact (two_mode_first_second_deriv a b t h1 h2).deriv
  have h3 : deriv (twoModeSecondDerivative a b) =ᶠ[𝓝 0] twoModeThirdDerivative a b := by
    filter_upwards [hne1,hne2] with t h1 h2
    exact (two_mode_second_third_deriv a b t h1 h2).deriv
  have e1 : iteratedDeriv 1 f =ᶠ[𝓝 0] twoModeFirstDerivative a b := by
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact hf.deriv.trans h1
  have e2 : iteratedDeriv 2 f =ᶠ[𝓝 0] twoModeSecondDerivative a b := by
    rw [iteratedDeriv_succ]
    exact e1.deriv.trans h2
  have e3 : iteratedDeriv 3 f =ᶠ[𝓝 0] twoModeThirdDerivative a b := by
    rw [iteratedDeriv_succ]
    exact e2.deriv.trans h3
  dsimp only
  rw [e1.eq_of_nhds,e2.eq_of_nhds,e3.eq_of_nhds]
  simp [twoModeFirstDerivative,twoModeSecondDerivative,twoModeThirdDerivative]

def concreteTwoModePDF (q : ℝ) : ℝ :=
  if 0 ≤ q then (Real.exp (-q/3)-Real.exp (-q))/2 else 0

theorem concrete_two_mode_pdf_nonneg (q : ℝ) : 0 ≤ concreteTwoModePDF q := by
  unfold concreteTwoModePDF
  split_ifs with h
  · apply div_nonneg
    · apply sub_nonneg.mpr
      rw [Real.exp_le_exp]
      linarith
    · norm_num
  · rfl

theorem concrete_two_mode_convolution_integrand (q y : ℝ) :
    exponentialPDF (1/3) y * exponentialPDF 1 (-y+q) =
      (Icc (0:ℝ) q).indicator (fun y:ℝ =>
        ENNReal.ofReal ((1/3)*Real.exp (-q+2*y/3))) y := by
  unfold exponentialPDF
  rw [exponential_pdf_real_exact,exponential_pdf_real_exact]
  by_cases hy : 0 ≤ y <;> by_cases hq : y ≤ q
  · have hq' : 0 ≤ -y+q := by linarith
    rw [if_pos hy,if_pos hq',indicator_of_mem (show y ∈ Icc (0:ℝ) q from ⟨hy,hq⟩),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_mul,one_mul,mul_assoc,← Real.exp_add]
    congr 2
    ring
  · have hq' : ¬0 ≤ -y+q := by linarith
    simp [hy,hq,hq']
  · simp [hy,hq]
  · simp [hy,hq]

/-- Math Workspace anchor: h-94ee555e535d150e。真实指数卷积积分解析计算。 -/
theorem concrete_two_mode_interval_integral (q : ℝ) (hq : 0 ≤ q) :
    (∫ y:ℝ in Icc 0 q,(1/3)*Real.exp (-q+2*y/3)) =
      (Real.exp (-q/3)-Real.exp (-q))/2 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hq]
  have hd (y : ℝ) :
      HasDerivAt (fun x:ℝ => Real.exp (-q+2*x/3)/2)
        ((1/3)*Real.exp (-q+2*y/3)) y := by
    have h : HasDerivAt (fun x:ℝ => -q+2*x/3) (2/3) y := by
      convert (hasDerivAt_const y (-q)).add
        (((hasDerivAt_id y).const_mul (2:ℝ)).div_const 3) using 1; ring
    convert h.exp.div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ => Real.exp (-q+2*x/3)/2)
    (fun x _ => hd x) ((by fun_prop : Continuous (fun x:ℝ => (1/3)*Real.exp (-q+2*x/3))).intervalIntegrable _ _)]
  rw [show -q+2*q/3 = -q/3 by ring,show -q+2*0/3 = -q by ring]
  ring

/-- Math Workspace anchor: h-94ee555e535d150e。实际卷积密度非负半轴与闭式。 -/
theorem concrete_two_mode_convolution_density (q : ℝ) :
    (∫⁻ y:ℝ, exponentialPDF (1/3) y * exponentialPDF 1 (-y+q)) =
      ENNReal.ofReal (concreteTwoModePDF q) := by
  simp_rw [concrete_two_mode_convolution_integrand]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hq : 0 ≤ q
  · have hi : IntegrableOn (fun y:ℝ => (1/3)*Real.exp (-q+2*y/3)) (Icc 0 q) :=
      Continuous.integrableOn_Icc (by fun_prop)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity),
      concrete_two_mode_interval_integral q hq,concreteTwoModePDF,if_pos hq]
  · have h : Icc (0:ℝ) q = ∅ := Set.Icc_eq_empty_of_lt (lt_of_not_ge hq)
    rw [h]
    simp [concreteTwoModePDF,hq]

/-- Math Workspace anchor: h-94ee555e535d150e。真实双模态概率密度测度。 -/
theorem concrete_two_mode_density_measure :
    twoModeEnergyMeasure 3 1 = volume.withDensity (fun q => ENNReal.ofReal (concreteTwoModePDF q)) := by
  have hm (r:ℝ) : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [two_mode_exponential_convolution 3 1 (by norm_num) (by norm_num),one_div_one,
    exponential_measure_density,exponential_measure_density,
    conv_withDensity_eq_lconvolution (hm _) (hm _)]
  congr 1
  funext q
  rw [lconvolution_def,concrete_two_mode_convolution_density]

/-- Math Workspace anchor: h-94ee555e535d150e。完整具体 Laplace 与三个累积量。 -/
theorem concrete_two_mode_laplace_cumulants (s : ℝ) (hs : 0 ≤ s) :
    let μ := twoModeEnergyMeasure 3 1
    (∫ x:ℝ, Real.exp (-s*x) ∂μ) = 1/((1+3*s)*(1+s)) ∧
    iteratedDeriv 1 (cgf id μ) 0 = 4 ∧
    iteratedDeriv 2 (cgf id μ) 0 = 10 ∧
    iteratedDeriv 3 (cgf id μ) 0 = 56 := by
  have h := two_mode_actual_mgf 3 1 (-s) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  have hc := two_mode_cumulants 3 1 (by norm_num) (by norm_num)
  dsimp only at hc ⊢
  refine ⟨?_,?_,?_,?_⟩
  · unfold mgf at h
    simpa only [id_eq,mul_neg,sub_neg_eq_add,one_mul] using h
  · norm_num at hc ⊢
    exact hc.1
  · norm_num at hc ⊢
    exact hc.2.1
  · norm_num at hc ⊢
    exact hc.2.2

def spectrumTwoSmall : Fin 3 → ℝ := ![4,1,1]

def spectrumPowerSum (m : ℕ) : ℝ := ∑ j, (spectrumTwoSmall j)^m

/-- Math Workspace anchor: h-045314b9b1688348。真实三元谱幂和。 -/
theorem concrete_spectrum_power_sum (m : ℕ) : spectrumPowerSum m = (4:ℝ)^m+2 := by
  unfold spectrumPowerSum spectrumTwoSmall
  rw [Fin.sum_univ_three]
  simp
  ring

/-- Math Workspace anchor: h-045314b9b1688348。真实次数根极限恢复最大谱。 -/
theorem concrete_spectrum_top_root :
    Tendsto (fun m:ℕ => (spectrumPowerSum m)^(1/(m:ℝ))) atTop (𝓝 4) := by
  have h1 : Tendsto (fun m:ℕ => (3:ℝ)^(1/(m:ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow (a:=3) (b:=0) (by norm_num)).tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
    simpa only [Function.comp_apply,Real.rpow_zero] using h
  have h2 : Tendsto (fun m:ℕ => 4*(3:ℝ)^(1/(m:ℝ))) atTop (𝓝 4) := by
    simpa using h1.const_mul (4:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hr : ((4:ℝ)^m : ℝ)^(1/(m:ℝ)) = 4 := by
      rw [← Real.rpow_natCast_mul (by norm_num),mul_one_div,div_self hm0,Real.rpow_one]
    rw [← hr,concrete_spectrum_power_sum]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hr : ((4:ℝ)^m : ℝ)^(1/(m:ℝ)) = 4 := by
      rw [← Real.rpow_natCast_mul (by norm_num),mul_one_div,div_self hm0,Real.rpow_one]
    have hp : 1 ≤ (4:ℝ)^m := one_le_pow₀ (by norm_num)
    have h : spectrumPowerSum m ≤ (4:ℝ)^m*3 := by rw [concrete_spectrum_power_sum];linarith
    calc
      _ ≤ ((4:ℝ)^m*3)^(1/(m:ℝ)) :=
        Real.rpow_le_rpow (by rw [concrete_spectrum_power_sum];positivity) h (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by norm_num),hr]

/-- Math Workspace anchor: h-045314b9b1688348。真实归一化极限恢复最大谱重数。 -/
theorem concrete_spectrum_top_multiplicity :
    Tendsto (fun m:ℕ => spectrumPowerSum m/(4:ℝ)^m) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).const_mul 2
  have h' := h.const_add (1:ℝ)
  simp only [mul_zero,add_zero] at h'
  apply h'.congr
  intro m
  rw [concrete_spectrum_power_sum,add_div,div_self (by positivity : (4:ℝ)^m ≠ 0)]
  simp [div_eq_mul_inv,inv_pow]

/-- Math Workspace anchor: h-045314b9b1688348。扣除最大谱后真实残余次数根。 -/
theorem concrete_spectrum_residual_root :
    Tendsto (fun m:ℕ => (spectrumPowerSum m-(4:ℝ)^m)^(1/(m:ℝ))) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow (a:=2) (b:=0) (by norm_num)).tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  simp only [Real.rpow_zero] at h
  apply h.congr
  intro m
  rw [concrete_spectrum_power_sum,add_sub_cancel_left]
  rfl

/-- Math Workspace anchor: h-045314b9b1688348。残余重数及精确扣除零值。 -/
theorem concrete_spectrum_residual_multiplicity (m : ℕ) :
    (spectrumPowerSum m-(4:ℝ)^m)/(1:ℝ)^m = 2 ∧
      spectrumPowerSum m-(4:ℝ)^m-2*(1:ℝ)^m = 0 := by
  rw [concrete_spectrum_power_sum]
  norm_num

/-- Math Workspace anchor: h-045314b9b1688348。实际有限谱重数。 -/
theorem concrete_spectrum_counts :
    (Finset.univ.filter (fun i:Fin 3 => spectrumTwoSmall i = 4)).card = 1 ∧
    (Finset.univ.filter (fun i:Fin 3 => spectrumTwoSmall i = 1)).card = 2 ∧
    (∀ i : Fin 3, spectrumTwoSmall i = 4 ∨ spectrumTwoSmall i = 1) := by
  constructor
  · have h : Finset.univ.filter (fun i:Fin 3 => spectrumTwoSmall i = 4) = {0} := by
      ext i; fin_cases i <;> simp [spectrumTwoSmall]
    rw [h,Finset.card_singleton]
  constructor
  · have h : Finset.univ.filter (fun i:Fin 3 => spectrumTwoSmall i = 1) = {1,2} := by
      ext i; fin_cases i <;> simp [spectrumTwoSmall]
    rw [h]
    decide
  · intro i
    fin_cases i <;> simp [spectrumTwoSmall]

def uniformPhaseMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc (0:ℝ) (2*Real.pi))

instance uniformPhaseProb : IsProbabilityMeasure uniformPhaseMeasure := by
  unfold uniformPhaseMeasure
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc,sub_zero]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- Math Workspace anchor: h-515a38d5d9e0c415。均匀真实相位 Fourier 矩为零。 -/
theorem uniform_phase_fourier_zero (n : ℕ) (hn : n ≠ 0) :
    (∫ θ:ℝ, phase ((n:ℝ)*θ) ∂uniformPhaseMeasure)=0 := by
  unfold uniformPhaseMeasure ProbabilityTheory.cond
  rw [integral_smul_measure]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have h : (∫ θ:ℝ in Icc 0 (2*Real.pi),phase ((n:ℝ)*θ)) = 0 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi)]
    have he : (fun θ:ℝ => phase ((n:ℝ)*θ)) =
        (fun θ:ℝ => Complex.exp (((n:ℂ)*Complex.I)*(θ:ℂ))) := by
      funext θ
      unfold phase
      rw [Complex.ofReal_mul]
      congr 1
      push_cast
      ring
    rw [he,integral_exp_mul_complex (mul_ne_zero hn' Complex.I_ne_zero)]
    push_cast
    have h1 : Complex.exp ((n:ℂ)*Complex.I*(2*Real.pi:ℝ)) = 1 := by
      rw [show (n:ℂ)*Complex.I*((2*Real.pi:ℝ):ℂ) = (n:ℂ)*(2*Real.pi*Complex.I) by push_cast;ring,
        Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
    push_cast at h1
    rw [h1]
    simp
  rw [h,smul_zero]

def constantRadiusAmplitude (lam : ℝ) (θ : ℝ) : ℂ :=
  (Real.sqrt lam:ℝ) * phase θ

def gaussianRadiusAmplitude (p : ℝ×ℝ) : ℂ :=
  (p.1:ℂ)+Complex.I*(p.2:ℂ)

theorem constant_radius_amplitude_norm_sq (lam : ℝ) (hlam : 0 ≤ lam) (θ : ℝ) :
    ‖constantRadiusAmplitude lam θ‖^2 = lam := by
  unfold constantRadiusAmplitude
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Real.sq_sqrt hlam]

theorem gaussian_radius_amplitude_norm_sq (p : ℝ×ℝ) :
    ‖gaussianRadiusAmplitude p‖^2 = modeSquaredRadius p := by
  unfold gaussianRadiusAmplitude modeSquaredRadius
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem mode_gaussian_pair_moments (lam : ℝ) (hlam : 0 < lam) :
    let μ := modeGaussianPair lam
    (∫ p:ℝ×ℝ,p.1 ∂μ)=0 ∧ (∫ p:ℝ×ℝ,p.2 ∂μ)=0 ∧
    (∫ p:ℝ×ℝ,p.1^2 ∂μ)=lam/2 ∧ (∫ p:ℝ×ℝ,p.1*p.2 ∂μ)=0 ∧
    (∫ p:ℝ×ℝ,p.2^2 ∂μ)=lam/2 := by
  let v := modeNormalVariance lam
  have hv := (mode_normal_variance_exact lam hlam).1
  have h := normal_pair_actual_moments 0 v v
  dsimp only at h
  have hmap : normalPairMeasure 0 v v = modeGaussianPair lam := by
    unfold normalPairMeasure normalPairBase modeGaussianPair
    rw [show gaussianPhaseShear 0 = (id : ℝ×ℝ → ℝ×ℝ) by
      funext p; simp [gaussianPhaseShear]]
    rw [Measure.map_id]
  rw [hmap] at h
  change (v:ℝ) = lam/2 at hv
  rw [hv] at h
  simpa using h

theorem mode_gaussian_square_integrable (lam : ℝ) :
    Integrable modeSquaredRadius (modeGaussianPair lam) := by
  let v := modeNormalVariance lam
  have hU : MemLp (fun z:ℝ×ℝ => z.1) 2 (modeGaussianPair lam) :=
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2).comp_fst (gaussianReal 0 v)
  have hV : MemLp (fun z:ℝ×ℝ => z.2) 2 (modeGaussianPair lam) :=
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2).comp_snd (gaussianReal 0 v)
  exact ((memLp_two_iff_integrable_sq hU.aestronglyMeasurable).1 hU).add
    ((memLp_two_iff_integrable_sq hV.aestronglyMeasurable).1 hV)

theorem mode_energy_mean (lam : ℝ) (hlam : 0 < lam) :
    (∫ p:ℝ×ℝ, modeSquaredRadius p ∂modeGaussianPair lam) = lam := by
  obtain ⟨_,_,hu,_,hv⟩ := mode_gaussian_pair_moments lam hlam
  let v := modeNormalVariance lam
  have hU : MemLp (fun z:ℝ×ℝ => z.1) 2 (modeGaussianPair lam) :=
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2).comp_fst (gaussianReal 0 v)
  have hV : MemLp (fun z:ℝ×ℝ => z.2) 2 (modeGaussianPair lam) :=
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2).comp_snd (gaussianReal 0 v)
  unfold modeSquaredRadius
  rw [integral_add ((memLp_two_iff_integrable_sq hU.aestronglyMeasurable).1 hU)
    ((memLp_two_iff_integrable_sq hV.aestronglyMeasurable).1 hV),hu,hv]
  ring

/-- Math Workspace anchor: h-515a38d5d9e0c415。固定模真实相位中心与正则配对。 -/
theorem constant_radius_regular (lam : ℝ) :
    (∫ θ:ℝ, constantRadiusAmplitude lam θ ∂uniformPhaseMeasure) = 0 ∧
    (∫ θ:ℝ, (constantRadiusAmplitude lam θ)^2 ∂uniformPhaseMeasure) = 0 := by
  have h1 := uniform_phase_fourier_zero 1 (by decide)
  have h2 := uniform_phase_fourier_zero 2 (by decide)
  unfold constantRadiusAmplitude
  refine ⟨?_,?_⟩
  · have h : (∫ θ:ℝ, phase θ ∂uniformPhaseMeasure)=0 := by simpa using h1
    calc
      _ = (Real.sqrt lam:ℂ)*(∫ θ:ℝ, phase θ ∂uniformPhaseMeasure) := integral_const_mul _ _
      _ = _ := by rw [h,mul_zero]
  · simp_rw [mul_pow]
    have h (θ : ℝ) : phase θ ^ 2 = phase (2*θ) := by
      unfold phase
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [h]
    norm_num at h2
    calc
      _ = (Real.sqrt lam:ℂ)^2*(∫ θ:ℝ, phase (2*θ) ∂uniformPhaseMeasure) := integral_const_mul _ _
      _ = _ := by rw [h2,mul_zero]

/-- Math Workspace anchor: h-515a38d5d9e0c415。Gaussian 场真实中心与正则配对。 -/
theorem gaussian_radius_regular (lam : ℝ) (hlam : 0 < lam) :
    (∫ p:ℝ×ℝ, gaussianRadiusAmplitude p ∂modeGaussianPair lam)=0 ∧
    (∫ p:ℝ×ℝ,(gaussianRadiusAmplitude p)^2 ∂modeGaussianPair lam)=0 := by
  obtain ⟨hu,hv,hu2,huv,hv2⟩ := mode_gaussian_pair_moments lam hlam
  let v := modeNormalVariance lam
  let μ := modeGaussianPair lam
  have hU : MemLp (fun z:ℝ×ℝ => z.1) 2 μ :=
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2).comp_fst (gaussianReal 0 v)
  have hV : MemLp (fun z:ℝ×ℝ => z.2) 2 μ :=
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2).comp_snd (gaussianReal 0 v)
  have hU1 := hU.integrable (by norm_num)
  have hV1 := hV.integrable (by norm_num)
  have hU2 := (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).1 hU
  have hV2 := (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).1 hV
  have hUV : Integrable (fun p:ℝ×ℝ => p.1*p.2) μ := hU.integrable_mul hV
  unfold gaussianRadiusAmplitude
  constructor
  · change (∫ p:ℝ×ℝ,(p.1:ℂ)+Complex.I*(p.2:ℂ) ∂μ) = 0
    have hU0 : (∫ p:ℝ×ℝ,(p.1:ℂ) ∂μ)=0 := by
      calc
        _ = ((∫ p:ℝ×ℝ,p.1 ∂μ : ℝ):ℂ) := integral_complex_ofReal
        _ = _ := by rw [show (∫ p:ℝ×ℝ,p.1 ∂μ)=0 from hu,Complex.ofReal_zero]
    have hV0 : (∫ p:ℝ×ℝ,(p.2:ℂ) ∂μ)=0 := by
      calc
        _ = ((∫ p:ℝ×ℝ,p.2 ∂μ : ℝ):ℂ) := integral_complex_ofReal
        _ = _ := by rw [show (∫ p:ℝ×ℝ,p.2 ∂μ)=0 from hv,Complex.ofReal_zero]
    calc
      _ = (∫ p:ℝ×ℝ,(p.1:ℂ) ∂μ) + ∫ p:ℝ×ℝ, Complex.I*(p.2:ℂ) ∂μ :=
        integral_add hU1.ofReal (hV1.ofReal.const_mul Complex.I)
      _ = (∫ p:ℝ×ℝ,(p.1:ℂ) ∂μ) + Complex.I*(∫ p:ℝ×ℝ,(p.2:ℂ) ∂μ) := by
        exact congrArg (fun x:ℂ => (∫ p:ℝ×ℝ,(p.1:ℂ) ∂μ)+x) (integral_const_mul _ _)
      _ = _ := by rw [hU0,hV0];simp
  · have h (p : ℝ×ℝ) :
        ((p.1:ℂ)+Complex.I*(p.2:ℂ))^2 =
          ((p.1^2:ℝ):ℂ)+(2*Complex.I)*((p.1*p.2:ℝ):ℂ)-((p.2^2:ℝ):ℂ) := by
      push_cast
      rw [add_sq,mul_pow,Complex.I_sq]
      ring
    simp_rw [h]
    change (∫ p:ℝ×ℝ, ((p.1^2:ℝ):ℂ)+(2*Complex.I)*((p.1*p.2:ℝ):ℂ)-((p.2^2:ℝ):ℂ) ∂μ) = 0
    have hi : Integrable (fun p:ℝ×ℝ => ((p.1^2:ℝ):ℂ)+(2*Complex.I)*((p.1*p.2:ℝ):ℂ)) μ :=
      hU2.ofReal.add (hUV.ofReal.const_mul (2*Complex.I))
    have hj : Integrable (fun p:ℝ×ℝ => ((p.2^2:ℝ):ℂ)) μ := hV2.ofReal
    have h1 : (∫ p:ℝ×ℝ,((p.1^2:ℝ):ℂ) ∂μ) = (lam/2:ℝ) := by
      calc
        _ = ((∫ p:ℝ×ℝ,p.1^2 ∂μ : ℝ):ℂ) := integral_complex_ofReal
        _ = _ := by rw [show (∫ p:ℝ×ℝ,p.1^2 ∂μ)=lam/2 from hu2]
    have h2 : (∫ p:ℝ×ℝ,((p.2^2:ℝ):ℂ) ∂μ) = (lam/2:ℝ) := by
      calc
        _ = ((∫ p:ℝ×ℝ,p.2^2 ∂μ : ℝ):ℂ) := integral_complex_ofReal
        _ = _ := by rw [show (∫ p:ℝ×ℝ,p.2^2 ∂μ)=lam/2 from hv2]
    have h3 : (∫ p:ℝ×ℝ,((p.1*p.2:ℝ):ℂ) ∂μ) = 0 := by
      calc
        _ = ((∫ p:ℝ×ℝ,p.1*p.2 ∂μ : ℝ):ℂ) := integral_complex_ofReal
        _ = _ := by rw [show (∫ p:ℝ×ℝ,p.1*p.2 ∂μ)=0 from huv,Complex.ofReal_zero]
    calc
      _ = (∫ p:ℝ×ℝ, ((p.1^2:ℝ):ℂ)+(2*Complex.I)*((p.1*p.2:ℝ):ℂ) ∂μ) -
          ∫ p:ℝ×ℝ, ((p.2^2:ℝ):ℂ) ∂μ := integral_sub hi hj
      _ = ((∫ p:ℝ×ℝ, ((p.1^2:ℝ):ℂ) ∂μ) + ∫ p:ℝ×ℝ, (2*Complex.I)*((p.1*p.2:ℝ):ℂ) ∂μ) -
          ∫ p:ℝ×ℝ, ((p.2^2:ℝ):ℂ) ∂μ := by
        congr 1
        exact integral_add hU2.ofReal (hUV.ofReal.const_mul (2*Complex.I))
      _ = ((∫ p:ℝ×ℝ, ((p.1^2:ℝ):ℂ) ∂μ) + (2*Complex.I)*(∫ p:ℝ×ℝ, ((p.1*p.2:ℝ):ℂ) ∂μ)) -
          ∫ p:ℝ×ℝ, ((p.2^2:ℝ):ℂ) ∂μ := by
        have hI : (∫ p:ℝ×ℝ,(2*Complex.I)*((p.1*p.2:ℝ):ℂ) ∂μ) =
            (2*Complex.I)*(∫ p:ℝ×ℝ,((p.1*p.2:ℝ):ℂ) ∂μ) := integral_const_mul _ _
        rw [hI]
      _ = _ := by rw [h1,h2,h3];simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem rankOne_scalar_energy (z : ℂ) (ψ : H) :
    rankOne ℂ (z • ψ) (z • ψ) = ((‖z‖^2:ℝ):ℂ) • rankOne ℂ ψ ψ := by
  ext1 u
  simp only [rankOne_apply,ContinuousLinearMap.smul_apply,inner_smul_left,smul_smul]
  have h : conj z*z = ((‖z‖^2:ℝ):ℂ) := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rw [show conj z*inner ℂ ψ u*z = (conj z*z)*inner ℂ ψ u by ring,h]

theorem mode_radius_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℂ) (ψ : H) :
    covariance μ (fun t => F t • ψ) =
      ((∫ t, ‖F t‖^2 ∂μ : ℝ):ℂ) • rankOne ℂ ψ ψ := by
  unfold covariance
  simp_rw [rankOne_scalar_energy]
  rw [integral_smul_const]
  congr 1
  exact integral_complex_ofReal

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-515a38d5d9e0c415。实际单位向量 rank-one 正交投影。 -/
theorem mode_radius_projection (ψ : H) (hψ : ‖ψ‖=1) :
    rankOne ℂ ψ ψ = (Submodule.span ℂ {ψ}).starProjection := by
  ext1 u
  rw [rankOne_apply,Submodule.starProjection_unit_singleton ℂ hψ]

def constantRadiusField (lam : ℝ) (ψ : H) (θ : ℝ) := constantRadiusAmplitude lam θ • ψ

def gaussianRadiusField (ψ : H) (p : ℝ×ℝ) := gaussianRadiusAmplitude p • ψ

omit [CompleteSpace H] in
theorem constant_radius_field_energy (lam : ℝ) (hlam : 0 ≤ lam) (ψ : H) (hψ : ‖ψ‖=1) (θ : ℝ) :
    ‖constantRadiusField lam ψ θ‖^2 = lam := by
  rw [constantRadiusField,norm_smul,hψ,mul_one,constant_radius_amplitude_norm_sq lam hlam]

omit [CompleteSpace H] in
theorem gaussian_radius_field_energy (ψ : H) (hψ : ‖ψ‖=1) (p : ℝ×ℝ) :
    ‖gaussianRadiusField ψ p‖^2 = modeSquaredRadius p := by
  rw [gaussianRadiusField,norm_smul,hψ,mul_one,gaussian_radius_amplitude_norm_sq]

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-515a38d5d9e0c415。固定模真实能量 Dirac 概率律。 -/
theorem constant_radius_actual_law (lam : ℝ) (hlam : 0 ≤ lam) (ψ : H) (hψ : ‖ψ‖=1) :
    Measure.map (fun θ => ‖constantRadiusField lam ψ θ‖^2) uniformPhaseMeasure = Measure.dirac lam := by
  simp_rw [constant_radius_field_energy lam hlam ψ hψ]
  rw [Measure.map_const,measure_univ,one_smul]

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-515a38d5d9e0c415。Gaussian 模真实能量指数概率律。 -/
theorem gaussian_radius_actual_law (lam : ℝ) (hlam : 0 < lam) (ψ : H) (hψ : ‖ψ‖=1) :
    Measure.map (fun p => ‖gaussianRadiusField ψ p‖^2) (modeGaussianPair lam) = expMeasure (1/lam) := by
  simp_rw [gaussian_radius_field_energy ψ hψ]
  exact mode_energy_exponential lam hlam

/-- Math Workspace anchor: h-515a38d5d9e0c415。两个真实协方差算子完全相同。 -/
theorem constant_and_gaussian_radius_same_covariance (lam : ℝ) (hlam : 0 < lam) (ψ : H) (hψ : ‖ψ‖=1) :
    covariance uniformPhaseMeasure (constantRadiusField lam ψ) =
      (lam:ℂ) • (Submodule.span ℂ {ψ}).starProjection ∧
    covariance (modeGaussianPair lam) (gaussianRadiusField ψ) =
      (lam:ℂ) • (Submodule.span ℂ {ψ}).starProjection := by
  rw [← mode_radius_projection ψ hψ]
  constructor
  · unfold constantRadiusField
    rw [mode_radius_covariance uniformPhaseMeasure (constantRadiusAmplitude lam) ψ]
    simp [constant_radius_amplitude_norm_sq lam hlam.le]
  · unfold gaussianRadiusField
    rw [mode_radius_covariance (modeGaussianPair lam) gaussianRadiusAmplitude ψ]
    simp_rw [gaussian_radius_amplitude_norm_sq]
    rw [mode_energy_mean lam hlam]

/-- Math Workspace anchor: h-515a38d5d9e0c415。两个真实能量概率律严格不同。 -/
theorem constant_and_gaussian_radius_distinct_laws (lam : ℝ) :
    Measure.dirac lam ≠ expMeasure (1/lam) := by
  intro h
  have h0 : expMeasure (1/lam) {lam} = 0 := by
    rw [exponential_measure_density]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton lam)
  have h1 := congrArg (fun μ:Measure ℝ => μ {lam}) h
  change Measure.dirac lam {lam}=expMeasure (1/lam) {lam} at h1
  rw [Measure.dirac_apply_of_mem (by simp),h0] at h1
  exact one_ne_zero h1

instance mode_gaussian_pair_isGaussian (lam : ℝ) : IsGaussian (modeGaussianPair lam) := by
  unfold modeGaussianPair
  infer_instance

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-515a38d5d9e0c415。固定相位实际平方可积 Hilbert 场。 -/
theorem constant_radius_field_memLp (lam : ℝ) (hlam : 0 ≤ lam) (ψ : H) (hψ : ‖ψ‖=1) :
    MemLp (constantRadiusField lam ψ) 2 uniformPhaseMeasure := by
  have hm : AEStronglyMeasurable (constantRadiusField lam ψ) uniformPhaseMeasure := by
    unfold constantRadiusField constantRadiusAmplitude phase
    exact (by fun_prop : Continuous (fun θ:ℝ => (((Real.sqrt lam:ℝ):ℂ) *
      Complex.exp ((θ:ℂ)*Complex.I)) • ψ)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simp_rw [constant_radius_field_energy lam hlam ψ hψ]
  exact integrable_const _

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-515a38d5d9e0c415。真实平方可积 Gaussian Hilbert 场。 -/
theorem gaussian_radius_field_memLp (lam : ℝ) (ψ : H) (hψ : ‖ψ‖=1) :
    MemLp (gaussianRadiusField ψ) 2 (modeGaussianPair lam) := by
  have hm : AEStronglyMeasurable (gaussianRadiusField ψ) (modeGaussianPair lam) := by
    unfold gaussianRadiusField gaussianRadiusAmplitude
    exact (by fun_prop : Continuous (fun p:ℝ×ℝ => ((p.1:ℂ)+Complex.I*(p.2:ℂ)) • ψ)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simp_rw [gaussian_radius_field_energy ψ hψ]
  exact mode_gaussian_square_integrable lam

theorem constant_gaussian_field_centered (lam : ℝ) (hlam : 0 < lam) (ψ : H) :
    (∫ θ:ℝ,constantRadiusField lam ψ θ ∂uniformPhaseMeasure)=0 ∧
    (∫ p:ℝ×ℝ,gaussianRadiusField ψ p ∂modeGaussianPair lam)=0 := by
  unfold constantRadiusField gaussianRadiusField
  constructor
  · rw [integral_smul_const]
    exact (congrArg (fun z:ℂ => z • ψ) (constant_radius_regular lam).1).trans (zero_smul _ _)
  · rw [integral_smul_const]
    exact (congrArg (fun z:ℂ => z • ψ) (gaussian_radius_regular lam hlam).1).trans (zero_smul _ _)

/-- Math Workspace anchor: h-515a38d5d9e0c415。真实指数律均值。 -/
theorem gaussian_mode_energy_mean_actual (lam : ℝ) (hlam : 0 < lam) :
    (∫ x:ℝ,x ∂expMeasure (1/lam))=lam := by
  rw [← mode_energy_exponential lam hlam,modeEnergyMeasure,
    integral_map mode_squared_radius_measurable.aemeasurable (by fun_prop)]
  exact mode_energy_mean lam hlam

/-- Math Workspace anchor: h-515a38d5d9e0c415。完整真实同协方差异分布反例。 -/
theorem same_covariance_not_same_energy_law (lam : ℝ) (hlam : 0 < lam) (ψ : H) (hψ : ‖ψ‖=1) :
    let F := constantRadiusField lam ψ
    let G := gaussianRadiusField ψ
    let μ := uniformPhaseMeasure
    let ν := modeGaussianPair lam
    MemLp F 2 μ ∧ MemLp G 2 ν ∧
    (∫ θ,F θ ∂μ)=0 ∧ (∫ p,G p ∂ν)=0 ∧
    (∫ θ,(constantRadiusAmplitude lam θ)^2 ∂μ)=0 ∧
    (∫ p,(gaussianRadiusAmplitude p)^2 ∂ν)=0 ∧
    covariance μ F = covariance ν G ∧
    covariance μ F = (lam:ℂ) • (Submodule.span ℂ {ψ}).starProjection ∧
    Measure.map (fun θ => ‖F θ‖^2) μ = Measure.dirac lam ∧
    Measure.map (fun p => ‖G p‖^2) ν = expMeasure (1/lam) ∧
    (∫ x:ℝ,x ∂expMeasure (1/lam))=lam ∧
    Measure.map (fun θ => ‖F θ‖^2) μ ≠ Measure.map (fun p => ‖G p‖^2) ν := by
  dsimp only
  obtain ⟨hc,hg⟩ := constant_and_gaussian_radius_same_covariance lam hlam ψ hψ
  obtain ⟨h0,h0'⟩ := constant_gaussian_field_centered lam hlam ψ
  have hF := constant_radius_actual_law lam hlam.le ψ hψ
  have hG := gaussian_radius_actual_law lam hlam ψ hψ
  refine ⟨constant_radius_field_memLp lam hlam.le ψ hψ,gaussian_radius_field_memLp lam ψ hψ,
    h0,h0',(constant_radius_regular lam).2,(gaussian_radius_regular lam hlam).2,hc.trans hg.symm,
    hc,hF,hG,gaussian_mode_energy_mean_actual lam hlam,?_⟩
  rw [hF,hG]
  exact constant_and_gaussian_radius_distinct_laws lam

/-- Math Workspace anchor: h-94ee555e535d150e。同均值等亮双模分布严格不同。 -/
theorem concrete_two_mode_unequal_vs_equal :
    twoModeEnergyMeasure 3 1 ≠ twoModeEnergyMeasure 2 2 := by
  intro h
  have h31 := (two_mode_cumulants 3 1 (by norm_num) (by norm_num)).2.1
  have h22 := (two_mode_cumulants 2 2 (by norm_num) (by norm_num)).2.1
  rw [h] at h31
  rw [h22] at h31
  norm_num at h31

end MathLibrary.OpticalCoherence
