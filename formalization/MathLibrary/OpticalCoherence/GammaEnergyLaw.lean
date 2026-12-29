import MathLibrary.OpticalCoherence.ModeEnergyLaw
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def integerGammaDensity (n : ℕ) (r q : ℝ) : ℝ :=
  if 0 ≤ q then r^(n+1)/(n.factorial:ℝ)*q^n*Real.exp (-(r*q)) else 0

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。整数形状的实际 Gamma PDF 与阶乘。 -/
theorem integer_gamma_pdf_exact (n : ℕ) (r q : ℝ) :
    gammaPDFReal ((n:ℝ)+1) r q = integerGammaDensity n r q := by
  unfold gammaPDFReal integerGammaDensity
  split_ifs
  · rw [Real.Gamma_nat_eq_factorial,
      show (n:ℝ)+1-1 = (n:ℝ) by ring,
      show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_natCast,Real.rpow_natCast]
  · rfl

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。真实卷积被积函数正半轴支撑及指数因子。 -/
theorem integer_gamma_convolution_integrand (n : ℕ) (r q y : ℝ) (hr : 0 < r) :
    gammaPDF ((n:ℝ)+1) r y * exponentialPDF r (-y+q) =
      (Icc (0:ℝ) q).indicator (fun x:ℝ =>
        ENNReal.ofReal (r^(n+2)/(n.factorial:ℝ)*Real.exp (-(r*q))*x^n)) y := by
  unfold gammaPDF exponentialPDF
  rw [integer_gamma_pdf_exact,exponential_pdf_real_exact]
  unfold integerGammaDensity
  by_cases hy : 0 ≤ y <;> by_cases hq : y ≤ q
  · have hq' : 0 ≤ -y+q := by linarith
    rw [if_pos hy,if_pos hq',indicator_of_mem (show y∈Icc (0:ℝ) q from ⟨hy,hq⟩),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have he : Real.exp (-(r*y))*Real.exp (-(r*(-y+q))) = Real.exp (-(r*q)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show r^(n+2) = r^(n+1)*r by rw [pow_succ]]
    calc
      _ = (r^(n+1)*r/(n.factorial:ℝ))*y^n*
          (Real.exp (-(r*y))*Real.exp (-(r*(-y+q)))) := by ring
      _ = _ := by rw [he];ring
  · have hq' : ¬0 ≤ -y+q := by linarith
    simp [hy,hq,hq']
  · simp [hy,hq]
  · simp [hy,hq]

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。真实剩余幂积分解析式。 -/
theorem integer_gamma_power_integral (n : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    (∫ x:ℝ in Icc 0 q,x^n) = q^(n+1)/((n:ℝ)+1) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hq,integral_pow]
  simp

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。实际卷积密度归纳步。 -/
theorem integer_gamma_convolution_density (n : ℕ) (r q : ℝ) (hr : 0 < r) :
    (∫⁻ y:ℝ, gammaPDF ((n:ℝ)+1) r y * exponentialPDF r (-y+q)) =
      gammaPDF ((n:ℝ)+2) r q := by
  simp_rw [integer_gamma_convolution_integrand n r q _ hr]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hq : 0 ≤ q
  · let c := r^(n+2)/(n.factorial:ℝ)*Real.exp (-(r*q))
    have hc : 0 ≤ c := by unfold c;positivity
    have hi : IntegrableOn (fun y:ℝ => c*y^n) (Icc 0 q) :=
      Continuous.integrableOn_Icc (by fun_prop)
    have hn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) q)] (fun y:ℝ => c*y^n) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_nonneg hc (pow_nonneg hy.1 n)
    change (∫⁻ y:ℝ in Icc 0 q, ENNReal.ofReal (c*y^n)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    have he : (∫ y:ℝ in Icc 0 q,c*y^n) = c*q^(n+1)/((n:ℝ)+1) := by
      calc
        _ = c*(∫ y:ℝ in Icc 0 q,y^n) := integral_const_mul _ _
        _ = _ := by rw [integer_gamma_power_integral n q hq];ring
    rw [he,show (n:ℝ)+2 = ((n+1:ℕ):ℝ)+1 by push_cast;ring]
    unfold gammaPDF
    rw [integer_gamma_pdf_exact,integerGammaDensity,if_pos hq]
    congr 1
    unfold c
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hn0 : ((n:ℝ)+1) ≠ 0 := by positivity
    have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hf,hn0]
  · have h : Icc (0:ℝ) q = ∅ := Set.Icc_eq_empty_of_lt (lt_of_not_ge hq)
    rw [h, gammaPDF_of_neg (lt_of_not_ge hq)]
    simp

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。真实概率测度卷积归纳步。 -/
theorem integer_gamma_convolve_exp (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (gammaMeasure ((n:ℝ)+1) r).conv (expMeasure r) =
      gammaMeasure ((n:ℝ)+2) r := by
  have hg : Measurable (gammaPDF ((n:ℝ)+1) r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have he : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal _).ennreal_ofReal
  rw [exponential_measure_density,gammaMeasure,gammaMeasure,
    conv_withDensity_eq_lconvolution hg he]
  congr 1
  funext q
  rw [lconvolution_def,integer_gamma_convolution_density n r q hr]

-- Number n is one less than the positive number of independent modes. Each step is
-- the pushforward of the actual product probability measure through addition.
def equalModeEnergyMeasure (lam : ℝ) : ℕ → Measure ℝ
  | 0 => modeEnergyMeasure lam
  | n+1 => (equalModeEnergyMeasure lam n).conv (modeEnergyMeasure lam)

theorem equal_mode_energy_succ_actual (lam : ℝ) (n : ℕ) :
    equalModeEnergyMeasure lam (n+1) =
      Measure.map (fun p:ℝ×ℝ => p.1+p.2)
        ((equalModeEnergyMeasure lam n).prod (modeEnergyMeasure lam)) := rfl

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。实际递归卷积所得 Gamma 律。 -/
theorem equal_mode_energy_gamma (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    equalModeEnergyMeasure lam n = gammaMeasure ((n:ℝ)+1) (1/lam) := by
  induction n with
  | zero =>
    rw [equalModeEnergyMeasure,mode_energy_exponential lam hlam]
    simp [expMeasure]
  | succ n ih =>
    rw [equalModeEnergyMeasure,ih,mode_energy_exponential lam hlam,
      integer_gamma_convolve_exp n (1/lam) (by positivity)]
    congr 1
    push_cast
    ring

theorem equal_mode_energy_probability (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    IsProbabilityMeasure (equalModeEnergyMeasure lam n) := by
  rw [equal_mode_energy_gamma lam hlam n]
  exact isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)

def equalModePdf (n : ℕ) (lam q : ℝ) : ℝ :=
  if 0 ≤ q then q^n * Real.exp (-q/lam)/(lam^(n+1)*(n.factorial:ℝ)) else 0

theorem equal_mode_pdf_exact (n : ℕ) (lam q : ℝ) (hlam : 0 < lam) :
    integerGammaDensity n (1/lam) q = equalModePdf n lam q := by
  unfold integerGammaDensity equalModePdf
  split_ifs
  · rw [show -((1/lam)*q) = -q/lam by ring]
    simp_rw [one_div_pow]
    have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hlam.ne',hf]
  · rfl

theorem equal_mode_energy_density (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    equalModeEnergyMeasure lam n = volume.withDensity (fun q => ENNReal.ofReal (equalModePdf n lam q)) := by
  rw [equal_mode_energy_gamma lam hlam n]
  unfold gammaMeasure gammaPDF
  simp_rw [integer_gamma_pdf_exact,equal_mode_pdf_exact n lam _ hlam]

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。实际显式正半轴密度与零质量端点。 -/
theorem equal_mode_energy_density_positive_support (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    equalModeEnergyMeasure lam n = volume.withDensity
      (fun q => ENNReal.ofReal (if 0 < q then q^n * Real.exp (-q/lam)/(lam^(n+1)*(n.factorial:ℝ)) else 0)) := by
  rw [equal_mode_energy_density lam hlam n]
  apply withDensity_congr_ae
  have h0 : ∀ᵐ q:ℝ ∂volume, q ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with q hq
  unfold equalModePdf
  by_cases h : 0 < q
  · simp [h,h.le]
  · have hn : ¬0 ≤ q := by intro he;exact h (lt_of_le_of_ne he hq.symm)
    simp [h,hn]

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。任意正整数的完整卷积源结论。 -/
theorem equal_mode_energy_source (lam : ℝ) (hlam : 0 < lam) (r : ℕ) (hr : 0 < r) :
    equalModeEnergyMeasure lam (r-1) = gammaMeasure (r:ℝ) (1/lam) ∧
    equalModeEnergyMeasure lam (r-1) = volume.withDensity
      (fun q => ENNReal.ofReal (if 0 < q then
        q^(r-1) * Real.exp (-q/lam)/(lam^r*((r-1).factorial:ℝ)) else 0)) := by
  have hr' : r-1+1=r := Nat.sub_add_cancel (by omega)
  have hcast : (((r-1:ℕ):ℝ)+1) = (r:ℝ) := by exact_mod_cast hr'
  refine ⟨?_,?_⟩
  · rw [equal_mode_energy_gamma lam hlam (r-1),hcast]
  · rw [equal_mode_energy_density_positive_support lam hlam (r-1)]
    simp_rw [hr']

def finiteGaussianEnergyLaw (lam : ℝ) (r : ℕ) : Measure ℝ :=
  Measure.map (fun p:Fin r → ℝ×ℝ => ∑ i, modeSquaredRadius (p i))
    (Measure.pi (fun _ : Fin r => modeGaussianPair lam))

instance finiteGaussianEnergyLawProb (lam : ℝ) (r : ℕ) :
    IsProbabilityMeasure (finiteGaussianEnergyLaw lam r) := by
  unfold finiteGaussianEnergyLaw
  exact Measure.isProbabilityMeasure_map (by unfold modeSquaredRadius;fun_prop)

theorem finite_gaussian_energy_zero (lam : ℝ) :
    finiteGaussianEnergyLaw lam 0 = Measure.dirac 0 := by
  unfold finiteGaussianEnergyLaw
  simp only [Finset.univ_eq_empty,Finset.sum_empty]
  rw [Measure.map_const,measure_univ,one_smul]

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。真实有限 Gaussian 产品空间测度分解。 -/
theorem finite_gaussian_energy_succ (lam : ℝ) (n : ℕ) :
    finiteGaussianEnergyLaw lam (n+1) = (modeEnergyMeasure lam).conv
      (finiteGaussianEnergyLaw lam n) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ×ℝ) (0 : Fin (n+1))
  have he : Measure.map e (Measure.pi (fun _ : Fin (n+1) => modeGaussianPair lam)) =
      (modeGaussianPair lam).prod (Measure.pi (fun _ : Fin n => modeGaussianPair lam)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => modeGaussianPair lam)
      (0 : Fin (n+1))).map_eq
  let S : (ℝ×ℝ) × (Fin n → ℝ×ℝ) → ℝ :=
    fun p => modeSquaredRadius p.1 + ∑ i, modeSquaredRadius (p.2 i)
  have hS : Measurable S := by unfold S modeSquaredRadius;fun_prop
  unfold finiteGaussianEnergyLaw
  calc
    _ = Measure.map S (Measure.map e (Measure.pi (fun _ : Fin (n+1) => modeGaussianPair lam))) := by
      rw [Measure.map_map hS e.measurable]
      congr 1
      funext p
      rw [Fin.sum_univ_succ]
      rfl
    _ = Measure.map S ((modeGaussianPair lam).prod (Measure.pi (fun _ : Fin n => modeGaussianPair lam))) := by rw [he]
    _ = _ := by
      unfold modeEnergyMeasure Measure.conv
      have hm : Measurable (fun p:Fin n → ℝ×ℝ => ∑ i, modeSquaredRadius (p i)) := by
        unfold modeSquaredRadius
        fun_prop
      rw [Measure.map_prod_map _ _ mode_squared_radius_measurable hm,
        Measure.map_map (by fun_prop) (mode_squared_radius_measurable.prodMap hm)]
      rfl

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。真实有限 Gaussian 能量和与递归概率卷积等价。 -/
theorem finite_gaussian_energy_equals_recursive (lam : ℝ) (n : ℕ) :
    finiteGaussianEnergyLaw lam (n+1) = equalModeEnergyMeasure lam n := by
  induction n with
  | zero =>
    rw [finite_gaussian_energy_succ,finite_gaussian_energy_zero,equalModeEnergyMeasure]
    exact Measure.conv_dirac_zero _
  | succ n ih =>
    haveI : IsProbabilityMeasure (equalModeEnergyMeasure lam n) := by rw [← ih];infer_instance
    rw [finite_gaussian_energy_succ,ih,equalModeEnergyMeasure]
    rw [Measure.conv_comm]

/-- Math Workspace anchor: h-e3f39cfe1feb64a1。实际任意正数模态 Gamma 概率律及显式密度。 -/
theorem finite_gaussian_gamma_source (lam : ℝ) (hlam : 0 < lam) (r : ℕ) (hr : 0 < r) :
    finiteGaussianEnergyLaw lam r = gammaMeasure (r:ℝ) (1/lam) ∧
    finiteGaussianEnergyLaw lam r = volume.withDensity
      (fun q => ENNReal.ofReal (if 0 < q then
        q^(r-1) * Real.exp (-q/lam)/(lam^r*((r-1).factorial:ℝ)) else 0)) := by
  have h : r-1+1=r := Nat.sub_add_cancel (by omega)
  have he := finite_gaussian_energy_equals_recursive lam (r-1)
  rw [h] at he
  rw [he]
  exact equal_mode_energy_source lam hlam r hr

end MathLibrary.OpticalCoherence
