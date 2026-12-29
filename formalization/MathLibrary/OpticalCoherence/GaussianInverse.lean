import MathLibrary.OpticalCoherence.GaussianJointDensity
import Mathlib.Probability.Distributions.Gaussian.CharFun

open MeasureTheory Filter InnerProductSpace ProbabilityTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

theorem gaussian_shifted_phase_integral (m t : ℝ) (a : NNReal) :
    (∫ p, phase (p*t) ∂gaussianReal m a) =
      (Real.exp (-(a:ℝ)*t^2/2):ℝ) * phase (m*t) := by
  have h := charFun_gaussianReal (μ:=m) (v:=a) t
  rw [charFun_apply_real] at h
  have h1 : (∫ p, phase (p*t) ∂gaussianReal m a) =
      Complex.exp ((t:ℂ)*(m:ℂ)*Complex.I-(a:ℂ)*(t:ℂ)^2/2) := by
    simpa [phase,Complex.ofReal_mul,mul_comm] using h
  rw [h1,Complex.ofReal_exp,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-1e44036e4dfa7c79。真实 Gaussian PDF 角频率特征函数积分。 -/
theorem gaussian_shifted_pdf_phase_integral (m t : ℝ) (a : NNReal) (ha : a ≠ 0) :
    (∫ p : ℝ, (gaussianPDFReal m a p : ℂ) * phase (p*t)) =
      (Real.exp (-(a:ℝ)*t^2/2):ℝ) * phase (m*t) := by
  have h := integral_gaussianReal_eq_integral_smul (μ:=m) (v:=a)
    (f:=fun p:ℝ => phase (p*t)) ha
  rw [gaussian_shifted_phase_integral] at h
  simpa only [Complex.real_smul] using h.symm

def gaussianInversePhaseIntegral (s β T : ℝ) (r : NNReal) (u v : ℝ) : ℂ :=
  (T:ℂ) * ∫ p : ℝ, (gaussianJointDensity s β r (u,p):ℂ) * phase (p*v)

/-- Math Workspace anchor: h-1e44036e4dfa7c79。实际初始相空间密度的逆 Fourier 积分。 -/
theorem gaussian_inverse_phase_integral (s β T : ℝ) (r : NNReal) (hs : 0 < s)
    (u v : ℝ) :
    gaussianInversePhaseIntegral s β T r u v =
      (T / Real.sqrt (2*Real.pi*s^2) : ℝ) *
        (Real.exp (-u^2/(2*s^2)) : ℝ) *
        (Real.exp (-gaussianPhaseAlpha s r*v^2/2) : ℝ) * phase (β*u*v) := by
  let a := gaussianPhaseConditionalVar s r
  have ha : a ≠ 0 := by
    intro h
    exact (gaussian_phase_alpha_pos s r hs).ne' (congrArg NNReal.toReal h)
  unfold gaussianInversePhaseIntegral
  have h : (∫ p : ℝ, (gaussianJointDensity s β r (u,p):ℂ) * phase (p*v)) =
      (gaussianPDFReal 0 (gaussianPhaseVar s) u : ℂ) *
        (∫ p : ℝ, (gaussianPDFReal (β*u) a p : ℂ) * phase (p*v)) := by
    calc
      _ = ∫ p : ℝ, (gaussianPDFReal 0 (gaussianPhaseVar s) u : ℂ) *
          ((gaussianPDFReal (β*u) a p : ℂ) * phase (p*v)) := by
        apply integral_congr_ae
        filter_upwards with p
        unfold gaussianJointDensity
        rw [Complex.ofReal_mul]
        ring
      _ = _ := integral_const_mul _ _
  rw [h,gaussian_shifted_pdf_phase_integral (β*u) v a ha,gaussianPDFReal_def]
  change (T:ℂ) * (((Real.sqrt (2*Real.pi*s^2))⁻¹ *
        Real.exp (-(u-0)^2/(2*s^2)):ℝ) *
        ((Real.exp (-gaussianPhaseAlpha s r*v^2/2):ℝ) * phase (β*u*v))) = _
  push_cast
  simp only [sub_zero]
  ring

/-- Math Workspace anchor: h-1e44036e4dfa7c79。真实逆积分还原实际连续二阶核。 -/
theorem gaussian_inverse_recovers_actual_kernel (s β I0 : ℝ) (r : NNReal)
    (hs : 0 < s) (hI : 0 < I0) (u v : ℝ) :
    gaussianInversePhaseIntegral s β (gaussianCoherenceTrace s I0) r u v =
      continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β I0) (u+v/2,u-v/2) := by
  rw [gaussian_inverse_phase_integral s β _ r hs u v,
    gaussian_phase_midpoint_kernel s β I0 r hs hI.le]
  have hT : gaussianCoherenceTrace s I0 / Real.sqrt (2*Real.pi*s^2) = I0 := by
    have hS : Real.sqrt (2*Real.pi*s^2) = Real.sqrt (2*Real.pi)*s := by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hs.le]
    rw [gaussianCoherenceTrace,hS]
    have hπ : 0 < Real.sqrt (2*Real.pi) := by positivity
    field_simp [hs.ne',hπ.ne']
  rw [hT,Complex.ofReal_mul]

def gaussianCovarianceDelta (A B C : ℝ) := A*C-B^2

def gaussianInverseScale (A : ℝ) := Real.sqrt A

def gaussianInverseChirp (A B : ℝ) := B/A

def gaussianInverseRate (A B C : ℝ) : NNReal :=
  Real.toNNReal ((gaussianCovarianceDelta A B C-1/4)/A)

theorem gaussian_inverse_rate_exact (A B C : ℝ) (hA : 0 < A)
    (hD : 1/4 ≤ gaussianCovarianceDelta A B C) :
    (gaussianInverseRate A B C : ℝ) = (gaussianCovarianceDelta A B C-1/4)/A := by
  unfold gaussianInverseRate
  rw [Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hD) hA.le)]

theorem gaussian_inverse_alpha (A B C : ℝ) (hA : 0 < A)
    (hD : 1/4 ≤ gaussianCovarianceDelta A B C) :
    gaussianPhaseAlpha (gaussianInverseScale A) (gaussianInverseRate A B C) =
      gaussianCovarianceDelta A B C/A := by
  unfold gaussianPhaseAlpha gaussianInverseScale
  rw [Real.sq_sqrt hA.le,gaussian_inverse_rate_exact A B C hA hD]
  field_simp [hA.ne']
  ring

/-- Math Workspace anchor: h-1e44036e4dfa7c79。实际输入协方差重建。 -/
theorem gaussian_inverse_covariance (A B C : ℝ) (hA : 0 < A)
    (hD : 1/4 ≤ gaussianCovarianceDelta A B C) :
    gaussianPhasePairCovariance (gaussianInverseScale A) (gaussianInverseChirp A B)
      (gaussianInverseRate A B C) = !![A,B;B,C] := by
  rw [gaussian_phase_pair_covariance,gaussian_inverse_alpha A B C hA hD]
  unfold gaussianInverseScale gaussianInverseChirp
  rw [Real.sq_sqrt hA.le]
  have h1 : B/A*A = B := by field_simp [hA.ne']
  have h2 : (B/A)^2*A+gaussianCovarianceDelta A B C/A = C := by
    unfold gaussianCovarianceDelta
    field_simp [hA.ne']
    ring
  rw [h1,h2]

/-- Math Workspace anchor: h-1e44036e4dfa7c79。真实相干范围内的数学逆 Fourier 源式。 -/
theorem gaussian_inverse_general_kernel (A B C T : ℝ) (hA : 0 < A)
    (hD : 1/4 ≤ gaussianCovarianceDelta A B C) (u v : ℝ) :
    gaussianInversePhaseIntegral (gaussianInverseScale A) (gaussianInverseChirp A B) T
      (gaussianInverseRate A B C) u v =
      (T / Real.sqrt (2*Real.pi*A) : ℝ) *
        Complex.exp (-(u:ℂ)^2/(2*(A:ℂ)) -
          (gaussianCovarianceDelta A B C:ℂ)*(v:ℂ)^2/(2*(A:ℂ)) +
            Complex.I*(B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ)) := by
  have hs : 0 < gaussianInverseScale A := Real.sqrt_pos.mpr hA
  rw [gaussian_inverse_phase_integral _ _ _ _ hs u v,
    gaussian_inverse_alpha A B C hA hD]
  unfold gaussianInverseScale gaussianInverseChirp
  rw [Real.sq_sqrt hA.le]
  push_cast
  rw [phase,Complex.exp_add,show -(u:ℂ)^2/(2*(A:ℂ)) -
      (gaussianCovarianceDelta A B C:ℂ)*(v:ℂ)^2/(2*(A:ℂ)) =
      -(u:ℂ)^2/(2*(A:ℂ)) +
        (-((gaussianCovarianceDelta A B C:ℂ)/(A:ℂ))*(v:ℂ)^2/2) by ring,
    Complex.exp_add]
  have h : ((B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ))*Complex.I =
      Complex.I*(B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ) := by ring
  push_cast
  rw [h]
  ring

/-- Math Workspace anchor: h-1524d5e15b3b3720。题目具体重建参数。 -/
theorem gaussian_inverse_concrete_parameters :
    gaussianCovarianceDelta 4 2 2 = 4 ∧
    gaussianInverseScale 4 = 2 ∧ gaussianInverseChirp 4 2 = 1/2 ∧
    gaussianInverseRate 4 2 2 = (15/16:NNReal) := by
  refine ⟨by norm_num [gaussianCovarianceDelta],?_,by norm_num [gaussianInverseChirp],?_⟩
  · unfold gaussianInverseScale
    norm_num
  · apply NNReal.eq
    rw [gaussian_inverse_rate_exact]
    · norm_num [gaussianCovarianceDelta]
    · norm_num
    · norm_num [gaussianCovarianceDelta]

/-- Math Workspace anchor: h-1524d5e15b3b3720。实际输入密度的具体逆 Fourier 积分。 -/
theorem gaussian_inverse_concrete_kernel (T u v : ℝ) :
    gaussianInversePhaseIntegral (gaussianInverseScale 4) (gaussianInverseChirp 4 2) T
      (gaussianInverseRate 4 2 2) u v =
      (T/Real.sqrt (8*Real.pi):ℝ) *
        Complex.exp (-(u:ℂ)^2/8-(v:ℂ)^2/2+Complex.I*(u:ℂ)*(v:ℂ)/2) := by
  rw [gaussian_inverse_general_kernel 4 2 2 T (by norm_num)
    (by norm_num [gaussianCovarianceDelta]) u v]
  rw [show 2*Real.pi*4 = 8*Real.pi by ring]
  norm_num [gaussianCovarianceDelta]
  ring_nf
  simp

/-- Math Workspace anchor: h-1524d5e15b3b3720。具体差变量系数与相干尺度。 -/
theorem gaussian_inverse_concrete_widths :
    (8*(4:ℝ))⁻¹ = 1/32 ∧
    (1/2:ℝ)-(8*(4:ℝ))⁻¹ = 15/32 ∧
    Real.sqrt (4/(gaussianCovarianceDelta 4 2 2-1/4)) = Real.sqrt (16/15) ∧
    1/(Real.sqrt (16/15))^2 = (gaussianInverseRate 4 2 2:ℝ) ∧
    gaussianInverseChirp 4 2 = 1/2 := by
  obtain ⟨hD,_,hB,hr⟩ := gaussian_inverse_concrete_parameters
  rw [hD,hr,hB,Real.sq_sqrt (by norm_num : 0 ≤ (16/15:ℝ))]
  norm_num

def gaussianInversePeak (A T : ℝ) := T/Real.sqrt (2*Real.pi*A)

/-- Math Workspace anchor: h-1e44036e4dfa7c79。实际重建场的总能量一致。 -/
theorem gaussian_inverse_trace_exact (A T : ℝ) (hA : 0 < A) :
    gaussianCoherenceTrace (gaussianInverseScale A) (gaussianInversePeak A T) = T := by
  have hs : 0 < Real.sqrt A := by positivity
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  unfold gaussianCoherenceTrace gaussianInverseScale gaussianInversePeak
  rw [show Real.sqrt (2*Real.pi*A) = Real.sqrt (2*Real.pi)*Real.sqrt A by rw [Real.sqrt_mul (by positivity)]]
  field_simp [hs.ne',hp.ne']

/-- Math Workspace anchor: h-1e44036e4dfa7c79。真实相干核和输入概率密度双向一致。 -/
theorem gaussian_inverse_actual_source_kernel (A B C T : ℝ) (hA : 0 < A)
    (hD : 1/4 ≤ gaussianCovarianceDelta A B C) (hT : 0 < T) (u v : ℝ) :
    let s := gaussianInverseScale A
    let β := gaussianInverseChirp A B
    let r := gaussianInverseRate A B C
    let I0 := gaussianInversePeak A T
    let K := continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β I0)
    gaussianPhasePairCovariance s β r = !![A,B;B,C] ∧
    K (u+v/2,u-v/2) = (T/Real.sqrt (2*Real.pi*A):ℝ) *
        Complex.exp (-(u:ℂ)^2/(2*(A:ℂ)) -
          (gaussianCovarianceDelta A B C:ℂ)*(v:ℂ)^2/(2*(A:ℂ)) +
            Complex.I*(B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ)) ∧
    (∀ u p, gaussianPhaseWigner s β I0 r u p = (gaussianJointDensity s β r (u,p):ℂ)) := by
  dsimp only
  let s := gaussianInverseScale A
  let β := gaussianInverseChirp A B
  let r := gaussianInverseRate A B C
  let I0 := gaussianInversePeak A T
  have hs : 0 < s := Real.sqrt_pos.mpr hA
  have hI : 0 < I0 := by unfold I0 gaussianInversePeak; positivity
  have ht : gaussianCoherenceTrace s I0 = T := gaussian_inverse_trace_exact A T hA
  refine ⟨gaussian_inverse_covariance A B C hA hD,?_,?_⟩
  · rw [← gaussian_inverse_recovers_actual_kernel s β I0 r hs hI u v,ht]
    exact gaussian_inverse_general_kernel A B C T hA hD u v
  · exact gaussian_phase_fourier_density s β I0 r hs hI

def normalPairPDF (β : ℝ) (V a : NNReal) (z : ℝ×ℝ) : ℝ :=
  gaussianPDFReal 0 V z.1 * gaussianPDFReal (β*z.1) a z.2

def normalPairBase (V a : NNReal) : Measure (ℝ×ℝ) :=
  (gaussianReal 0 V).prod (gaussianReal 0 a)

def normalPairMeasure (β : ℝ) (V a : NNReal) : Measure (ℝ×ℝ) :=
  Measure.map (gaussianPhaseShear β) (normalPairBase V a)

instance normalPairBaseProb (V a : NNReal) :
    IsProbabilityMeasure (normalPairBase V a) := by
  unfold normalPairBase
  infer_instance

instance normalPairMeasureProb (β : ℝ) (V a : NNReal) :
    IsProbabilityMeasure (normalPairMeasure β V a) := by
  unfold normalPairMeasure
  exact Measure.isProbabilityMeasure_map (gaussian_phase_shear_measurable β).aemeasurable

theorem normal_pair_pdf_measurable (β : ℝ) (V a : NNReal) :
    Measurable (normalPairPDF β V a) := by
  unfold normalPairPDF
  simp only [gaussianPDFReal_def]
  fun_prop

theorem normal_pair_pdf_nonneg (β : ℝ) (V a : NNReal) (z : ℝ×ℝ) :
    0 ≤ normalPairPDF β V a z :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..)

set_option maxHeartbeats 250000 in
theorem normal_pair_lintegral (β : ℝ) (V A : NNReal)
    (hV : V ≠ 0) (hA : A ≠ 0) (f : ℝ×ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ z, f z ∂normalPairMeasure β V A) =
      ∫⁻ z, ENNReal.ofReal (normalPairPDF β V A z) * f z ∂(volume.prod volume) := by
  unfold normalPairMeasure normalPairBase
  rw [lintegral_map hf (gaussian_phase_shear_measurable β)]
  rw [lintegral_prod (fun z => f (gaussianPhaseShear β z)) (hf.comp (gaussian_phase_shear_measurable β)).aemeasurable]
  change (∫⁻ u, ∫⁻ x, f (u,β*u+x) ∂gaussianReal 0 A ∂gaussianReal 0 V) = _
  have hinner (u : ℝ) : (∫⁻ x, f (u,β*u+x) ∂gaussianReal 0 A) =
      ∫⁻ p, f (u,p) ∂gaussianReal (β*u) A := by
    have h := gaussianReal_map_const_add (μ:=0) (v:=A) (β*u)
    rw [zero_add] at h
    rw [← h,lintegral_map (by fun_prop : Measurable (fun p:ℝ => f (u,p))) (by fun_prop)]
  simp_rw [hinner]
  have hm (u : ℝ) : (∫⁻ p, f (u,p) ∂gaussianReal (β*u) A) =
      ∫⁻ p, gaussianPDF (β*u) A p * f (u,p) := by
    rw [gaussianReal_of_var_ne_zero _ hA,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    rfl
  simp_rw [hm]
  have hpdf : Measurable (fun z:ℝ×ℝ => gaussianPDF (β*z.1) A z.2 * f z) := by
    simp only [gaussianPDF_def, gaussianPDFReal_def]
    fun_prop
  have hmo : Measurable (fun u:ℝ => ∫⁻ p, gaussianPDF (β*u) A p * f (u,p)) :=
    hpdf.lintegral_prod_right'
  rw [gaussianReal_of_var_ne_zero _ hV,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hmo,
    lintegral_prod _ ((normal_pair_pdf_measurable β V A).ennreal_ofReal.mul hf).aemeasurable]
  apply lintegral_congr
  intro u
  change gaussianPDF 0 V u * (∫⁻ p, gaussianPDF (β*u) A p * f (u,p)) = _
  have hfu : Measurable (fun p:ℝ => f (u,p)) := by fun_prop
  have hpdf' : Measurable (fun p:ℝ => gaussianPDF (β*u) A p * f (u,p)) :=
    (measurable_gaussianPDF (β*u) A).mul hfu
  calc
    _ = ∫⁻ p:ℝ, gaussianPDF 0 V u * (gaussianPDF (β*u) A p * f (u,p)) :=
      (lintegral_const_mul (μ:=volume) (gaussianPDF 0 V u) hpdf').symm
    _ = _ := by
      apply lintegral_congr
      intro p
      change gaussianPDF 0 V u * (gaussianPDF (β*u) A p * f (u,p)) =
        ENNReal.ofReal (gaussianPDFReal 0 V u * gaussianPDFReal (β*u) A p) * f (u,p)
      rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 V u)]
      change _ = (gaussianPDF 0 V u * gaussianPDF (β*u) A p) * f (u,p)
      exact (mul_assoc _ _ _).symm

/-- Math Workspace anchor: h-1e44036e4dfa7c79。一般独立 Gaussian 剪切的真实概率矩。 -/
theorem normal_pair_actual_moments (β : ℝ) (V A : NNReal) :
    let μ := normalPairMeasure β V A
    (∫ z : ℝ×ℝ, z.1 ∂μ) = 0 ∧
    (∫ z : ℝ×ℝ, z.2 ∂μ) = 0 ∧
    (∫ z : ℝ×ℝ, z.1^2 ∂μ) = (V:ℝ) ∧
    (∫ z : ℝ×ℝ, z.1*z.2 ∂μ) = β*(V:ℝ) ∧
    (∫ z : ℝ×ℝ, z.2^2 ∂μ) = β^2*(V:ℝ)+(A:ℝ) := by
  let μ := normalPairBase V A
  have hU : MemLp (fun z:ℝ×ℝ => z.1) 2 μ := by
    exact (memLp_id_gaussianReal (μ:=0) (v:=V) 2).comp_fst (gaussianReal 0 A)
  have hZ : MemLp (fun z:ℝ×ℝ => z.2) 2 μ := by
    exact (memLp_id_gaussianReal (μ:=0) (v:=A) 2).comp_snd (gaussianReal 0 V)
  have hU1 : Integrable (fun z:ℝ×ℝ => z.1) μ := hU.integrable (by norm_num)
  have hZ1 : Integrable (fun z:ℝ×ℝ => z.2) μ := hZ.integrable (by norm_num)
  have hU2 : Integrable (fun z:ℝ×ℝ => z.1^2) μ :=
    (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).1 hU
  have hZ2 : Integrable (fun z:ℝ×ℝ => z.2^2) μ :=
    (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).1 hZ
  have hUZ : Integrable (fun z:ℝ×ℝ => z.1*z.2) μ := hU.integrable_mul hZ
  have eU : (∫ z : ℝ×ℝ, z.1 ∂μ) = 0 := by
    change (∫ z:ℝ×ℝ, z.1 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    simpa only [mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
      (integral_prod_mul (μ:=gaussianReal 0 V) (ν:=gaussianReal 0 A)
        (fun x:ℝ => x) (fun _ => (1:ℝ))).trans (by rw [integral_id_gaussianReal,zero_mul])
  have eZ : (∫ z : ℝ×ℝ, z.2 ∂μ) = 0 := by
    change (∫ z:ℝ×ℝ, z.2 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    simpa only [mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
      (integral_prod_mul (μ:=gaussianReal 0 V) (ν:=gaussianReal 0 A)
        (fun _ => (1:ℝ)) (fun x:ℝ => x)).trans (by rw [integral_id_gaussianReal,mul_zero])
  have eU2 : (∫ z : ℝ×ℝ, z.1^2 ∂μ) = (V:ℝ) := by
    change (∫ z:ℝ×ℝ, z.1^2 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    simpa only [mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
      (integral_prod_mul (μ:=gaussianReal 0 V) (ν:=gaussianReal 0 A)
        (fun x:ℝ => x^2) (fun _ => (1:ℝ))).trans (by rw [gaussian_center_second_moment];simp)
  have eZ2 : (∫ z : ℝ×ℝ, z.2^2 ∂μ) = (A:ℝ) := by
    change (∫ z:ℝ×ℝ, z.2^2 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    simpa only [mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
      (integral_prod_mul (μ:=gaussianReal 0 V) (ν:=gaussianReal 0 A)
        (fun _ => (1:ℝ)) (fun x:ℝ => x^2)).trans (by rw [gaussian_center_second_moment];simp)
  have eUZ : (∫ z : ℝ×ℝ, z.1*z.2 ∂μ) = 0 := by
    change (∫ z:ℝ×ℝ, z.1*z.2 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    calc
      _ = (∫ x:ℝ,x ∂gaussianReal 0 V) * (∫ y:ℝ,y ∂gaussianReal 0 A) :=
        integral_prod_mul (fun x:ℝ => x) (fun y:ℝ => y)
      _ = _ := by rw [integral_id_gaussianReal,zero_mul]
  dsimp only
  rw [normalPairMeasure]
  have hmap (f : ℝ×ℝ → ℝ) (hf : Measurable f) :
      (∫ z, f z ∂Measure.map (gaussianPhaseShear β) μ) =
        ∫ z, f (gaussianPhaseShear β z) ∂μ :=
    integral_map (gaussian_phase_shear_measurable β).aemeasurable hf.aestronglyMeasurable
  rw [hmap _ (by fun_prop : Measurable (fun z:ℝ×ℝ => z.1)),
    hmap _ (by fun_prop : Measurable (fun z:ℝ×ℝ => z.2)),
    hmap _ (by fun_prop : Measurable (fun z:ℝ×ℝ => z.1^2)),
    hmap _ (by fun_prop : Measurable (fun z:ℝ×ℝ => z.1*z.2)),
    hmap _ (by fun_prop : Measurable (fun z:ℝ×ℝ => z.2^2))]
  change (∫ z:ℝ×ℝ,z.1 ∂μ) = 0 ∧ (∫ z:ℝ×ℝ, β*z.1+z.2 ∂μ) = 0 ∧
    (∫ z:ℝ×ℝ,z.1^2 ∂μ) = (V:ℝ) ∧ (∫ z:ℝ×ℝ, z.1*(β*z.1+z.2) ∂μ) = β*(V:ℝ) ∧
    (∫ z:ℝ×ℝ,(β*z.1+z.2)^2 ∂μ) = β^2*(V:ℝ)+(A:ℝ)
  refine ⟨eU,?_,eU2,?_,?_⟩
  · rw [integral_add (hU1.const_mul β) hZ1,integral_const_mul,eU,eZ,mul_zero,add_zero]
  · simp_rw [show ∀ z:ℝ×ℝ, z.1*(β*z.1+z.2) = β*z.1^2+z.1*z.2 by intro z;ring]
    rw [integral_add (hU2.const_mul β) hUZ,integral_const_mul,eU2,eUZ,add_zero]
  · simp_rw [show ∀ z:ℝ×ℝ, (β*z.1+z.2)^2 = (β^2*z.1^2+2*β*(z.1*z.2))+z.2^2 by intro z;ring]
    have hi : Integrable (fun z:ℝ×ℝ => β^2*z.1^2+2*β*(z.1*z.2)) μ :=
      (hU2.const_mul (β^2)).add (hUZ.const_mul (2*β))
    rw [integral_add hi hZ2,
      integral_add (hU2.const_mul (β^2)) (hUZ.const_mul (2*β)),integral_const_mul,
      integral_const_mul,eU2,eUZ,eZ2,mul_zero,add_zero]


/-- Math Workspace anchor: h-1e44036e4dfa7c79。真实条件 Gaussian PDF 与推前概率测度相同。 -/
theorem normal_pair_density_measure (β : ℝ) (V a : NNReal) (hV : V ≠ 0) (ha : a ≠ 0) :
    normalPairMeasure β V a = (volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (normalPairPDF β V a z)) := by
  apply (Measure.ext_iff_lintegral _).2
  intro f hf
  rw [normal_pair_lintegral β V a hV ha f hf]
  exact (lintegral_withDensity_eq_lintegral_mul _
    (normal_pair_pdf_measurable β V a).ennreal_ofReal hf).symm

def normalPairLinear (β : ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (β • (ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem normalPairLinear_eq (β : ℝ) (z : ℝ×ℝ) :
    normalPairLinear β z = gaussianPhaseShear β z := by
  rfl

/-- Math Workspace anchor: h-1e44036e4dfa7c79。实际联合 Gaussian 测度。 -/
instance normalPairGaussian (β : ℝ) (V a : NNReal) :
    IsGaussian (normalPairMeasure β V a) := by
  haveI : IsGaussian (normalPairBase V a) := by unfold normalPairBase; infer_instance
  change IsGaussian (Measure.map (gaussianPhaseShear β) (normalPairBase V a))
  rw [show gaussianPhaseShear β = (normalPairLinear β : ℝ×ℝ → ℝ×ℝ) by
    funext z; exact (normalPairLinear_eq β z).symm]
  infer_instance

theorem normal_pair_inverse_integral (β T : ℝ) (V a : NNReal) (ha : a ≠ 0) (u v : ℝ) :
    (T:ℂ) * (∫ p : ℝ, (normalPairPDF β V a (u,p):ℂ) * phase (p*v)) =
      (T/Real.sqrt (2*Real.pi*(V:ℝ)):ℝ) *
        (Real.exp (-u^2/(2*(V:ℝ))):ℝ) *
        (Real.exp (-(a:ℝ)*v^2/2):ℝ) * phase (β*u*v) := by
  have h : (∫ p : ℝ, (normalPairPDF β V a (u,p):ℂ) * phase (p*v)) =
      (gaussianPDFReal 0 V u : ℂ) *
        (∫ p : ℝ, (gaussianPDFReal (β*u) a p : ℂ) * phase (p*v)) := by
    calc
      _ = ∫ p : ℝ, (gaussianPDFReal 0 V u : ℂ) *
          ((gaussianPDFReal (β*u) a p : ℂ) * phase (p*v)) := by
        apply integral_congr_ae
        filter_upwards with p
        unfold normalPairPDF
        rw [Complex.ofReal_mul]
        ring
      _ = _ := integral_const_mul _ _
  rw [h,gaussian_shifted_pdf_phase_integral (β*u) v a ha,gaussianPDFReal_def]
  dsimp only
  push_cast
  simp only [sub_zero]
  ring

def generalGaussianV (A : ℝ) : NNReal := Real.toNNReal A

def generalGaussianConditionalVar (A B C : ℝ) : NNReal :=
  Real.toNNReal (gaussianCovarianceDelta A B C/A)

def generalGaussianDensity (A B C : ℝ) :=
  normalPairPDF (B/A) (generalGaussianV A) (generalGaussianConditionalVar A B C)

def generalGaussianMeasure (A B C : ℝ) :=
  normalPairMeasure (B/A) (generalGaussianV A) (generalGaussianConditionalVar A B C)

instance generalGaussianIsGaussian (A B C : ℝ) : IsGaussian (generalGaussianMeasure A B C) := by
  unfold generalGaussianMeasure
  infer_instance

theorem general_gaussian_parameters (A B C : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) :
    (generalGaussianV A:ℝ) = A ∧
    (generalGaussianConditionalVar A B C:ℝ) = gaussianCovarianceDelta A B C/A ∧
    generalGaussianV A ≠ 0 ∧ generalGaussianConditionalVar A B C ≠ 0 := by
  have h1 : (generalGaussianV A:ℝ) = A := Real.coe_toNNReal _ hA.le
  have h2 : (generalGaussianConditionalVar A B C:ℝ) = gaussianCovarianceDelta A B C/A :=
    Real.coe_toNNReal _ (div_nonneg hD.le hA.le)
  refine ⟨h1,h2,?_,?_⟩
  · intro h; exact hA.ne' (h1.symm.trans (congrArg NNReal.toReal h))
  · intro h; exact (div_pos hD hA).ne' (h2.symm.trans (congrArg NNReal.toReal h))

/-- Math Workspace anchor: h-1e44036e4dfa7c79。正定联合 Gaussian 概率密度。 -/
theorem general_gaussian_density_exact (A B C : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) :
    generalGaussianMeasure A B C =
      (volume.prod volume).withDensity (fun z => ENNReal.ofReal (generalGaussianDensity A B C z)) := by
  obtain ⟨_,_,hV,ha⟩ := general_gaussian_parameters A B C hA hD
  exact normal_pair_density_measure _ _ _ hV ha

/-- Math Workspace anchor: h-1e44036e4dfa7c79。实际一般中心 Gaussian 测度的矩。 -/
theorem general_gaussian_centered_moments (A B C : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) :
    let μ := generalGaussianMeasure A B C
    (∫ z : ℝ×ℝ, z.1 ∂μ) = 0 ∧
    (∫ z : ℝ×ℝ, z.2 ∂μ) = 0 ∧
    (∫ z : ℝ×ℝ, z.1^2 ∂μ) = A ∧
    (∫ z : ℝ×ℝ, z.1*z.2 ∂μ) = B ∧
    (∫ z : ℝ×ℝ, z.2^2 ∂μ) = C := by
  obtain ⟨hV,ha,_,_⟩ := general_gaussian_parameters A B C hA hD
  have h := normal_pair_actual_moments (B/A) (generalGaussianV A) (generalGaussianConditionalVar A B C)
  dsimp only at h
  rw [hV,ha,show B/A*A = B by field_simp [hA.ne'],show
    (B/A)^2*A+gaussianCovarianceDelta A B C/A = C by
      unfold gaussianCovarianceDelta; field_simp [hA.ne'];ring] at h
  exact h

/-- Math Workspace anchor: h-1e44036e4dfa7c79。任意正定协方差 Gaussian 的真实逆 Fourier。 -/
theorem general_gaussian_inverse_fourier (A B C T : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) (u v : ℝ) :
    (T:ℂ) * (∫ p : ℝ, (generalGaussianDensity A B C (u,p):ℂ) * phase (p*v)) =
      (T/Real.sqrt (2*Real.pi*A):ℝ) *
        Complex.exp (-(u:ℂ)^2/(2*(A:ℂ)) -
          (gaussianCovarianceDelta A B C:ℂ)*(v:ℂ)^2/(2*(A:ℂ)) +
            Complex.I*(B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ)) := by
  obtain ⟨hV,ha,_,ha0⟩ := general_gaussian_parameters A B C hA hD
  unfold generalGaussianDensity
  rw [normal_pair_inverse_integral _ _ _ _ ha0 u v,hV,ha]
  push_cast
  rw [phase,Complex.exp_add,show -(u:ℂ)^2/(2*(A:ℂ)) -
      (gaussianCovarianceDelta A B C:ℂ)*(v:ℂ)^2/(2*(A:ℂ)) =
      -(u:ℂ)^2/(2*(A:ℂ)) +
        (-((gaussianCovarianceDelta A B C:ℂ)/(A:ℂ))*(v:ℂ)^2/2) by ring,
    Complex.exp_add]
  push_cast
  rw [show (B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ)*Complex.I =
    Complex.I*(B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ) by ring]
  ring

def pairFirstDual : StrongDual ℝ (ℝ×ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ

def pairSecondDual : StrongDual ℝ (ℝ×ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ

theorem pair_dual_expansion (L : StrongDual ℝ (ℝ×ℝ)) :
    L = (L (1,0)) • pairFirstDual + (L (0,1)) • pairSecondDual := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = (z.1:ℝ) • ((1,0):ℝ×ℝ) + z.2 • ((0,1):ℝ×ℝ) := by
    ext <;> simp
  calc
    L z = L (z.1 • ((1,0):ℝ×ℝ) + z.2 • ((0,1):ℝ×ℝ)) := congrArg L hz
    _ = _ := by
      rw [map_add,map_smul,map_smul]
      change z.1*L (1,0)+z.2*L (0,1) = L (1,0)*z.1+L (0,1)*z.2
      ring

theorem gaussian_pair_mean_zero (μ : Measure (ℝ×ℝ)) [IsGaussian μ]
    (hu : (∫ z:ℝ×ℝ,z.1 ∂μ)=0) (hp : (∫ z:ℝ×ℝ,z.2 ∂μ)=0) :
    (∫ z:ℝ×ℝ,id z ∂μ)=0 := by
  have hi := (IsGaussian.memLp_two_id (μ:=μ)).integrable (by norm_num)
  apply Prod.ext
  · change pairFirstDual (∫ z:ℝ×ℝ,id z ∂μ) = 0
    exact (pairFirstDual.integral_comp_comm hi).symm.trans hu
  · change pairSecondDual (∫ z:ℝ×ℝ,id z ∂μ) = 0
    exact (pairSecondDual.integral_comp_comm hi).symm.trans hp

theorem gaussian_pair_covariance_dual_entries (μ : Measure (ℝ×ℝ)) [IsGaussian μ]
    (A B C : ℝ) (hu : (∫ z:ℝ×ℝ,z.1 ∂μ)=0) (hp : (∫ z:ℝ×ℝ,z.2 ∂μ)=0)
    (hA : (∫ z:ℝ×ℝ,z.1^2 ∂μ)=A) (hB : (∫ z:ℝ×ℝ,z.1*z.2 ∂μ)=B)
    (hC : (∫ z:ℝ×ℝ,z.2^2 ∂μ)=C) :
    covarianceBilinDual μ pairFirstDual pairFirstDual = A ∧
    covarianceBilinDual μ pairFirstDual pairSecondDual = B ∧
    covarianceBilinDual μ pairSecondDual pairFirstDual = B ∧
    covarianceBilinDual μ pairSecondDual pairSecondDual = C := by
  let F := pairFirstDual
  let G := pairSecondDual
  let hL := IsGaussian.memLp_two_id (μ:=μ)
  have hF : (∫ z : ℝ×ℝ,F z ∂μ) = 0 := hu
  have hG : (∫ z : ℝ×ℝ,G z ∂μ) = 0 := hp
  have hFF : covarianceBilinDual μ F F = A := by
    rw [covarianceBilinDual_apply hL,hF]
    simp only [sub_zero]
    simpa only [pow_two] using hA
  have hFG : covarianceBilinDual μ F G = B := by
    rw [covarianceBilinDual_apply hL,hF,hG]
    simp only [sub_zero]
    exact hB
  have hGF : covarianceBilinDual μ G F = B := by
    rw [covarianceBilinDual_comm]
    exact hFG
  have hGG : covarianceBilinDual μ G G = C := by
    rw [covarianceBilinDual_apply hL,hG]
    simp only [sub_zero]
    simpa only [pow_two] using hC
  exact ⟨hFF,hFG,hGF,hGG⟩

/-- Math Workspace anchor: h-1e44036e4dfa7c79。任意同均值同协方差联合 Gaussian 测度唯一。 -/
theorem general_gaussian_unique (A B C : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C)
    (μ : Measure (ℝ×ℝ)) [IsGaussian μ]
    (hu : (∫ z:ℝ×ℝ,z.1 ∂μ)=0) (hp : (∫ z:ℝ×ℝ,z.2 ∂μ)=0)
    (hAμ : (∫ z:ℝ×ℝ,z.1^2 ∂μ)=A) (hBμ : (∫ z:ℝ×ℝ,z.1*z.2 ∂μ)=B)
    (hCμ : (∫ z:ℝ×ℝ,z.2^2 ∂μ)=C) :
    μ = generalGaussianMeasure A B C := by
  let ν := generalGaussianMeasure A B C
  haveI : IsGaussian ν := generalGaussianIsGaussian A B C
  obtain ⟨hu',hp',hA',hB',hC'⟩ := general_gaussian_centered_moments A B C hA hD
  have hm := gaussian_pair_mean_zero μ hu hp
  have hn := gaussian_pair_mean_zero ν hu' hp'
  obtain ⟨h00,h01,h10,h11⟩ := gaussian_pair_covariance_dual_entries μ A B C hu hp hAμ hBμ hCμ
  obtain ⟨h00',h01',h10',h11'⟩ := gaussian_pair_covariance_dual_entries ν A B C hu' hp' hA' hB' hC'
  apply IsGaussian.ext_covarianceBilinDual (hm.trans hn.symm)
  ext1 L
  ext1 M
  rw [pair_dual_expansion L,pair_dual_expansion M]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  rw [h00,h01,h10,h11,h00',h01',h10',h11']

/-- Math Workspace anchor: h-1e44036e4dfa7c79。完整正定中心 Gaussian 源逆 Fourier 结论。 -/
theorem general_gaussian_all_laws_inverse_source (A B C T : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) (μ : Measure (ℝ×ℝ)) [IsGaussian μ]
    (hu : (∫ z:ℝ×ℝ,z.1 ∂μ)=0) (hp : (∫ z:ℝ×ℝ,z.2 ∂μ)=0)
    (hAμ : (∫ z:ℝ×ℝ,z.1^2 ∂μ)=A) (hBμ : (∫ z:ℝ×ℝ,z.1*z.2 ∂μ)=B)
    (hCμ : (∫ z:ℝ×ℝ,z.2^2 ∂μ)=C) (u v : ℝ) :
    μ = (volume.prod volume).withDensity (fun z => ENNReal.ofReal (generalGaussianDensity A B C z)) ∧
    (T:ℂ) * (∫ p:ℝ, (generalGaussianDensity A B C (u,p):ℂ)*phase (p*v)) =
      (T/Real.sqrt (2*Real.pi*A):ℝ) *
        Complex.exp (-(u:ℂ)^2/(2*(A:ℂ)) -
          (gaussianCovarianceDelta A B C:ℂ)*(v:ℂ)^2/(2*(A:ℂ)) +
            Complex.I*(B:ℂ)/(A:ℂ)*(u:ℂ)*(v:ℂ)) := by
  exact ⟨(general_gaussian_unique A B C hA hD μ hu hp hAμ hBμ hCμ).trans
    (general_gaussian_density_exact A B C hA hD),
    general_gaussian_inverse_fourier A B C T hA hD u v⟩

/-- Math Workspace anchor: h-1e44036e4dfa7c79。数学相干尺度无穷边界。 -/
theorem gaussian_inverse_rate_zero_iff (A B C : ℝ) (hA : 0 < A)
    (hD : 1/4 ≤ gaussianCovarianceDelta A B C) :
    gaussianInverseRate A B C = 0 ↔ gaussianCovarianceDelta A B C = 1/4 := by
  have h := gaussian_inverse_rate_exact A B C hA hD
  constructor
  · intro he
    rw [he] at h
    have h' : (gaussianCovarianceDelta A B C-1/4)/A = 0 := h.symm
    rcases div_eq_zero_iff.mp h' with hz|hz
    · linarith
    · exact False.elim (hA.ne' hz)
  · intro he
    apply NNReal.eq
    rw [h,he,sub_self,zero_div]
    rfl

def gaussianInverseLength (A B C : ℝ) :=
  Real.sqrt (A/(gaussianCovarianceDelta A B C-1/4))

/-- Math Workspace anchor: h-1e44036e4dfa7c79。正相干衰减及真实尺度公式。 -/
theorem gaussian_inverse_finite_length (A B C : ℝ) (hA : 0 < A)
    (hD : 1/4 < gaussianCovarianceDelta A B C) :
    0 < gaussianInverseLength A B C ∧
    1/(gaussianInverseLength A B C)^2 = (gaussianInverseRate A B C:ℝ) ∧
    gaussianInverseLength A B C/gaussianInverseScale A =
      1/Real.sqrt (gaussianCovarianceDelta A B C-1/4) := by
  have hd : 0 < gaussianCovarianceDelta A B C-1/4 := sub_pos.mpr hD
  unfold gaussianInverseLength gaussianInverseScale
  refine ⟨by positivity,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity),gaussian_inverse_rate_exact A B C hA hD.le]; field_simp [hA.ne',hd.ne']
  · rw [Real.sqrt_div hA.le]
    have hs : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hds : Real.sqrt (gaussianCovarianceDelta A B C-1/4) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    field_simp [hs,hds]

/-- Math Workspace anchor: h-1524d5e15b3b3720。具体真实生成协方差核及尺度。 -/
theorem gaussian_inverse_concrete_actual_kernel (T : ℝ) (hT : 0 < T) (u v : ℝ) :
    let I0 := gaussianInversePeak 4 T
    let s := gaussianInverseScale 4
    let β := gaussianInverseChirp 4 2
    let r := gaussianInverseRate 4 2 2
    gaussianPhasePairCovariance s β r = !![4,2;2,2] ∧
    continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β I0) (u+v/2,u-v/2) =
      (T/Real.sqrt (8*Real.pi):ℝ) *
        Complex.exp (-(u:ℂ)^2/8-(v:ℂ)^2/2+Complex.I*(u:ℂ)*(v:ℂ)/2) ∧
    gaussianInverseLength 4 2 2 = Real.sqrt (16/15) ∧ β = 1/2 := by
  dsimp only
  let I0 := gaussianInversePeak 4 T
  let s := gaussianInverseScale 4
  let β := gaussianInverseChirp 4 2
  let r := gaussianInverseRate 4 2 2
  have ha : 0 < (4:ℝ) := by norm_num
  have hd : 1/4 ≤ gaussianCovarianceDelta 4 2 2 := by norm_num [gaussianCovarianceDelta]
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hI : 0 < I0 := by unfold I0 gaussianInversePeak; positivity
  have ht : gaussianCoherenceTrace s I0 = T := gaussian_inverse_trace_exact 4 T ha
  refine ⟨gaussian_inverse_covariance 4 2 2 ha hd,?_,?_,?_⟩
  · rw [← gaussian_inverse_recovers_actual_kernel s β I0 r hs hI u v,ht]
    exact gaussian_inverse_concrete_kernel T u v
  · exact gaussian_inverse_concrete_widths.2.2.1
  · exact gaussian_inverse_concrete_parameters.2.2.1

end MathLibrary.OpticalCoherence
