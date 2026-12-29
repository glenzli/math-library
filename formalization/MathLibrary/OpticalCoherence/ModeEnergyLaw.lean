import MathLibrary.OpticalCoherence.GaussianInverse
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter InnerProductSpace ProbabilityTheory Set
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

theorem exponential_pdf_real_exact (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r*x)) else 0 := by
  unfold exponentialPDFReal gammaPDFReal
  split_ifs <;> simp [Real.Gamma_one]

theorem exponential_measure_density (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

theorem exponential_actual_complex_transform (r : ℝ) (z : ℂ) (hr : 0 < r)
    (hz : z.re < r) :
    (∫ x : ℝ, Complex.exp (z*(x:ℂ)) ∂expMeasure r) = (r:ℂ)/((r:ℂ)-z) := by
  rw [exponential_measure_density]
  change (∫ x:ℝ, Complex.exp (z*(x:ℂ)) ∂(volume.withDensity (fun x => ENNReal.ofReal (exponentialPDFReal r x)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      ((measurable_exponentialPDFReal r).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp_rw [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr _),exponential_pdf_real_exact]
  have he : (fun x:ℝ => (if 0 ≤ x then r*Real.exp (-(r*x)) else 0) • Complex.exp (z*(x:ℂ))) =
      (Ici 0).indicator (fun x:ℝ => (r:ℂ)*Complex.exp ((z-(r:ℂ))*(x:ℂ))) := by
    funext x
    by_cases hx : 0 ≤ x
    · simp only [hx,if_true,mem_Ici,indicator_of_mem,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp]
      rw [mul_assoc,← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [hx]
  calc
    _ = ∫ x:ℝ, (Ici (0:ℝ)).indicator (fun x:ℝ => (r:ℂ)*Complex.exp ((z-(r:ℂ))*(x:ℂ))) x := by
      exact integral_congr_ae (Eventually.of_forall (congrFun he))
    _ = _ := by
      rw [integral_indicator measurableSet_Ici]
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
      calc
        _ = (r:ℂ)*(∫ x:ℝ in Ioi 0, Complex.exp ((z-(r:ℂ))*(x:ℂ))) := integral_const_mul _ _
        _ = _ := by
          have hneg : (z-(r:ℂ)).re < 0 := by simp; linarith
          rw [integral_exp_mul_complex_Ioi hneg]
          simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
          have hn : (r:ℂ)-z ≠ 0 := by
            intro h
            have q := congrArg Complex.re h
            simp at q
            linarith
          have hn' : z-(r:ℂ) ≠ 0 := by exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn))
          field_simp [hn,hn']
          ring

theorem exponential_actual_mgf (r t : ℝ) (hr : 0 < r) (ht : t < r) :
    (∫ x : ℝ, Real.exp (t*x) ∂expMeasure r)=r/(r-t) := by
  have h := exponential_actual_complex_transform r (t:ℂ) hr (by simpa using ht)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,Complex.ofReal_sub,← integral_complex_ofReal]
  simp_rw [Complex.ofReal_exp,Complex.ofReal_mul]
  exact h

def modeNormalVariance (lam : ℝ) : NNReal := Real.toNNReal (lam/2)

def modeGaussianPair (lam : ℝ) : Measure (ℝ×ℝ) :=
  (gaussianReal 0 (modeNormalVariance lam)).prod (gaussianReal 0 (modeNormalVariance lam))

instance modeGaussianPairProb (lam : ℝ) : IsProbabilityMeasure (modeGaussianPair lam) := by
  unfold modeGaussianPair
  infer_instance

def modeSquaredRadius (p : ℝ×ℝ) : ℝ := p.1^2+p.2^2

theorem mode_squared_radius_measurable : Measurable modeSquaredRadius := by
  unfold modeSquaredRadius
  fun_prop

def modeEnergyMeasure (lam : ℝ) : Measure ℝ :=
  Measure.map modeSquaredRadius (modeGaussianPair lam)

instance modeEnergyMeasureProb (lam : ℝ) : IsProbabilityMeasure (modeEnergyMeasure lam) := by
  unfold modeEnergyMeasure
  exact Measure.isProbabilityMeasure_map mode_squared_radius_measurable.aemeasurable

theorem mode_normal_variance_exact (lam : ℝ) (hlam : 0 < lam) :
    (modeNormalVariance lam:ℝ) = lam/2 ∧ modeNormalVariance lam ≠ 0 := by
  have h : (modeNormalVariance lam:ℝ) = lam/2 := Real.coe_toNNReal _ (by positivity)
  refine ⟨h,?_⟩
  intro h0
  have h' := h.symm.trans (congrArg NNReal.toReal h0)
  simp at h'
  linarith

theorem mode_real_gaussian_square_transform (lam : ℝ) (z : ℂ) (hlam : 0 < lam)
    (_hz : z.re < 1/lam) :
    (∫ x : ℝ, Complex.exp (z*(x:ℂ)^2) ∂gaussianReal 0 (modeNormalVariance lam)) =
      (((Real.sqrt (Real.pi*lam))⁻¹:ℝ):ℂ) *
        (∫ x : ℝ, Complex.exp (-((1/(lam:ℂ))-z)*(x:ℂ)^2)) := by
  obtain ⟨hv,hv0⟩ := mode_normal_variance_exact lam hlam
  rw [integral_gaussianReal_eq_integral_smul hv0]
  simp_rw [gaussianPDFReal_def,hv]
  have hnorm : 2*Real.pi*(lam/2) = Real.pi*lam := by ring
  have he (x : ℝ) :
      ((Real.sqrt (2*Real.pi*(lam/2)))⁻¹ * Real.exp (-(x-0)^2/(2*(lam/2)))) •
        Complex.exp (z*(x:ℂ)^2) =
      (((Real.sqrt (Real.pi*lam))⁻¹:ℝ):ℂ) * Complex.exp (-((1/(lam:ℂ))-z)*(x:ℂ)^2) := by
    rw [hnorm,sub_zero]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp]
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  calc
    _ = ∫ x:ℝ, (((Real.sqrt (Real.pi*lam))⁻¹:ℝ):ℂ) *
        Complex.exp (-((1/(lam:ℂ))-z)*(x:ℂ)^2) := by
      exact integral_congr_ae (Eventually.of_forall he)
    _ = _ := integral_const_mul _ _

/-- Math Workspace anchor: h-94ee555e535d150e。真实独立 Gaussian 平方半径复变换。 -/
theorem mode_energy_actual_transform (lam : ℝ) (z : ℂ) (hlam : 0 < lam)
    (hz : z.re < 1/lam) :
    (∫ x : ℝ, Complex.exp (z*(x:ℂ)) ∂modeEnergyMeasure lam) =
      1/(1-(lam:ℂ)*z) := by
  unfold modeEnergyMeasure
  rw [integral_map mode_squared_radius_measurable.aemeasurable (by fun_prop)]
  have h : (∫ p : ℝ×ℝ, Complex.exp (z*(modeSquaredRadius p:ℂ)) ∂modeGaussianPair lam) =
      (∫ x : ℝ, Complex.exp (z*(x:ℂ)^2) ∂gaussianReal 0 (modeNormalVariance lam))^2 := by
    calc
      _ = ∫ p : ℝ×ℝ, Complex.exp (z*(p.1:ℂ)^2)*Complex.exp (z*(p.2:ℂ)^2) ∂modeGaussianPair lam := by
        apply integral_congr_ae
        filter_upwards with p
        unfold modeSquaredRadius
        push_cast
        rw [mul_add,Complex.exp_add]
      _ = _ := by
        unfold modeGaussianPair
        calc
          _ = (∫ x:ℝ, Complex.exp (z*(x:ℂ)^2) ∂gaussianReal 0 (modeNormalVariance lam)) *
              (∫ x:ℝ, Complex.exp (z*(x:ℂ)^2) ∂gaussianReal 0 (modeNormalVariance lam)) :=
            integral_prod_mul _ _
          _ = _ := (pow_two _).symm
  rw [h,mode_real_gaussian_square_transform lam z hlam hz,mul_pow]
  let b : ℂ := 1/(lam:ℂ)-z
  have hb : 0 < b.re := by
    unfold b
    rw [Complex.sub_re,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
    linarith
  rw [integral_gaussian_sq_complex hb]
  have hp : 0 < Real.pi*lam := by positivity
  have hsq : (((Real.sqrt (Real.pi*lam))⁻¹:ℝ):ℂ)^2 = 1/((Real.pi:ℂ)*(lam:ℂ)) := by
    rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt hp.le]
    push_cast
    ring
  rw [hsq]
  unfold b
  have hlam' : (lam:ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hπ' : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb' : 1/(lam:ℂ)-z ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    change b.re = 0 at hh
    exact hb.ne' hh
  have hn : 1-(lam:ℂ)*z ≠ 0 := by
    intro he
    apply hb'
    calc
      _ = (1-(lam:ℂ)*z)/(lam:ℂ) := by field_simp [hlam']
      _ = 0 := by rw [he,zero_div]
  field_simp [hlam',hπ',hb',hn]

/-- Math Workspace anchor: h-94ee555e535d150e。真实 Gaussian 模态能量的完整指数概率律。 -/
theorem mode_energy_exponential (lam : ℝ) (hlam : 0 < lam) :
    modeEnergyMeasure lam = expMeasure (1/lam) := by
  have hr : 0 < 1/lam := by positivity
  haveI : IsProbabilityMeasure (expMeasure (1/lam)) := isProbabilityMeasure_expMeasure hr
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,charFun_apply_real]
  have hm (x : ℝ) : Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I) =
      Complex.exp (((t:ℂ)*Complex.I)*(x:ℂ)) := by congr 1;ring
  simp_rw [hm]
  have hz : (((t:ℂ)*Complex.I)).re < 1/lam := by simpa using hr
  rw [mode_energy_actual_transform lam _ hlam hz,exponential_actual_complex_transform (1/lam) _ hr hz]
  push_cast
  have hlam' : (lam:ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hb : 1/(lam:ℂ)-(t:ℂ)*Complex.I ≠ 0 := by
    intro he
    have hc := congrArg Complex.re he
    rw [Complex.sub_re,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re] at hc
    simp at hc
    exact hlam.ne' hc
  have hn : 1-(lam:ℂ)*((t:ℂ)*Complex.I) ≠ 0 := by
    intro he
    apply hb
    calc
      _ = (1-(lam:ℂ)*((t:ℂ)*Complex.I))/(lam:ℂ) := by field_simp [hlam']
      _ = 0 := by rw [he,zero_div]
  field_simp [hlam',hb,hn]

/-- Math Workspace anchor: h-94ee555e535d150e。标准率一指数的真实尺度推前。 -/
theorem exponential_scaled_standard (lam : ℝ) (hlam : 0 < lam) :
    Measure.map (fun x:ℝ => lam*x) (expMeasure 1) = expMeasure (1/lam) := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  haveI : IsProbabilityMeasure (expMeasure (1/lam)) := isProbabilityMeasure_expMeasure (by positivity)
  have hm : Measurable (fun x:ℝ => lam*x) := by fun_prop
  haveI : IsProbabilityMeasure (Measure.map (fun x:ℝ => lam*x) (expMeasure 1)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  rw [← mode_energy_exponential lam hlam]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,charFun_apply_real,integral_map hm.aemeasurable (by fun_prop)]
  have he (x : ℝ) : Complex.exp ((t:ℂ)*((lam*x:ℝ):ℂ)*Complex.I) =
      Complex.exp (((lam:ℂ)*(t:ℂ)*Complex.I)*(x:ℂ)) := by congr 1;push_cast;ring
  have he' (x : ℝ) : Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I) =
      Complex.exp (((t:ℂ)*Complex.I)*(x:ℂ)) := by congr 1;ring
  simp_rw [he,he']
  have hz1 : ((lam:ℂ)*(t:ℂ)*Complex.I).re < 1 := by norm_num
  have hz2 : ((t:ℂ)*Complex.I).re < 1/lam := by simpa using (by positivity : 0 < 1/lam)
  rw [exponential_actual_complex_transform 1 _ (by norm_num) hz1,
    mode_energy_actual_transform lam _ hlam hz2]
  push_cast
  rw [mul_assoc]

end MathLibrary.OpticalCoherence
