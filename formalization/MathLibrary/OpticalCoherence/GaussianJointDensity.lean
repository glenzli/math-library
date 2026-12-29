import MathLibrary.OpticalCoherence.GaussianSpectrum

open MeasureTheory Filter InnerProductSpace ProbabilityTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def gaussianPhaseAlpha (s : ℝ) (r : NNReal) : ℝ := 1/(4*s^2)+(r:ℝ)

def gaussianPhaseVar (s : ℝ) : NNReal := ⟨s^2,sq_nonneg _⟩

def gaussianPhaseConditionalVar (s : ℝ) (r : NNReal) : NNReal :=
  ⟨gaussianPhaseAlpha s r,by unfold gaussianPhaseAlpha; positivity⟩

theorem gaussian_phase_alpha_pos (s : ℝ) (r : NNReal) (hs : 0 < s) :
    0 < gaussianPhaseAlpha s r := by
  unfold gaussianPhaseAlpha
  positivity

def gaussianPhaseBaseKernel (s : ℝ) (r : NNReal) (I0 : ℝ) (p : ℝ×ℝ) : ℝ :=
  I0 * Real.exp (-(p.1^2+p.2^2)/(4*s^2)) * Real.exp (-(r:ℝ)*(p.1-p.2)^2/2)

def gaussianPhaseField (s β I0 : ℝ) :=
  phaseMultiply (fun x : ℝ => β*x^2/2) (gaussianCoherenceField s I0)

/-- Math Workspace anchor: h-18577488f0e62952。真实二次相位 Gaussian 联合可测平方可积复场。 -/
theorem gaussian_phase_field_memLp (s β I0 : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 ≤ I0) :
    Measurable (gaussianPhaseField s β I0) ∧
      MemLp (gaussianPhaseField s β I0) 2 ((gaussianReal 0 r).prod volume) := by
  have hm := gaussian_coherence_field_measurable s I0
  have hL : MemLp (gaussianCoherenceField s I0) 2 ((gaussianReal 0 r).prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    simpa only [gaussian_coherence_field_norm_sq s I0 hI] using
      (gaussian_coherence_intensity_integrable s I0 hs).comp_snd (gaussianReal 0 r)
  exact ⟨phaseMultiply_measurable hm _ (by fun_prop),phaseMultiply_memLp hm hL _ (by fun_prop)⟩

/-- Math Workspace anchor: h-18577488f0e62952。任意非负方差含零的 Gaussian 特征函数。 -/
theorem gaussian_phase_charfun (r : NNReal) (z : ℝ) :
    (∫ t, phase (t*z) ∂gaussianReal 0 r) =
      (Real.exp (-(r:ℝ)*z^2/2) : ℝ) := by
  have h := charFun_gaussianReal (μ:=0) (v:=r) z
  rw [charFun_apply_real] at h
  have h1 : (∫ t, phase (t*z) ∂gaussianReal 0 r) =
      Complex.exp ((z:ℂ) * 0 * Complex.I - (r:ℂ) * (z:ℂ)^2 / 2) := by
    simpa [phase,Complex.ofReal_mul,mul_comm] using h
  rw [h1, Complex.ofReal_exp]
  congr 1
  change ↑z * (0:ℂ) * Complex.I - ((r : ℝ) : ℂ) * (z:ℂ)^2 / 2 =
    ((-(r:ℝ)*z^2/2:ℝ):ℂ)
  push_cast
  ring

/-- Math Workspace anchor: h-18577488f0e62952。真实 Gaussian 协方差积分核。 -/
theorem gaussian_phase_base_kernel_exact (s I0 : ℝ) (r : NNReal) (hI : 0 ≤ I0) (p : ℝ × ℝ) :
    continuousKernel (gaussianReal 0 r) (gaussianCoherenceField s I0) p =
      (gaussianPhaseBaseKernel s r I0 p : ℂ) := by
  unfold continuousKernel
  have hm (t : ℝ) :
      gaussianCoherenceField s I0 (t,p.1) * conj (gaussianCoherenceField s I0 (t,p.2)) =
       ((I0 * Real.exp (-(p.1^2+p.2^2)/(4*s^2))) : ℝ) * phase (t*(p.1-p.2)) := by
    unfold gaussianCoherenceField
    have hcj : conj (phase (t*p.2)) = phase (-(t*p.2)) := by
      simp [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]
    rw [map_mul, Complex.conj_ofReal, hcj]
    have hp : phase (t*p.1) * phase (-(t*p.2)) = phase (t*(p.1-p.2)) := by
      rw [phase,phase,phase,← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hc : ((Real.sqrt I0 * Real.exp (-(p.1^2)/(4*s^2)) : ℝ) : ℂ) *
        ((Real.sqrt I0 * Real.exp (-(p.2^2)/(4*s^2)) : ℝ) : ℂ) =
        ((I0 * Real.exp (-(p.1^2+p.2^2)/(4*s^2)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [show Real.exp (-(p.1^2+p.2^2)/(4*s^2)) =
          Real.exp (-(p.1^2)/(4*s^2)) * Real.exp (-(p.2^2)/(4*s^2)) by
        rw [← Real.exp_add]; congr 1; ring]
      calc
        _ = (Real.sqrt I0)^2 * (Real.exp (-(p.1^2)/(4*s^2)) * Real.exp (-(p.2^2)/(4*s^2))) := by ring
        _ = _ := by rw [Real.sq_sqrt hI]
    rw [← hp,← hc]
    ring
  simp_rw [hm]
  calc
    _ = ((I0 * Real.exp (-(p.1^2+p.2^2)/(4*s^2))) : ℝ) *
          (∫ t, phase (t*(p.1-p.2)) ∂gaussianReal 0 r) :=
        integral_const_mul _ _
    _ = _ := by
      rw [gaussian_phase_charfun, gaussianPhaseBaseKernel]
      push_cast
      ring


/-- Math Workspace anchor: h-18577488f0e62952。真实中点差距核解析等式。 -/
theorem gaussian_phase_midpoint_kernel (s β I0 : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 ≤ I0)
    (u v : ℝ) :
    continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β I0) (u+v/2,u-v/2) =
      (I0*Real.exp (-u^2/(2*s^2)) : ℝ) *
        (Real.exp (-gaussianPhaseAlpha s r*v^2/2) : ℝ) * phase (β*u*v) := by
  unfold gaussianPhaseField
  rw [phaseMultiply_kernel,gaussian_phase_base_kernel_exact s I0 r hI]
  have hp : β*(u+v/2)^2/2-β*(u-v/2)^2/2 = β*u*v := by ring
  rw [hp]
  unfold gaussianPhaseBaseKernel
  push_cast
  have h : -(((u:ℂ)+v/2)^2+((u:ℂ)-v/2)^2)/(4*(s:ℂ)^2) +
      -(r:ℂ)*(((u:ℂ)+v/2)-((u:ℂ)-v/2))^2/2 =
      -(u:ℂ)^2/(2*(s:ℂ)^2) + -(gaussianPhaseAlpha s r:ℂ)*(v:ℂ)^2/2 := by
    unfold gaussianPhaseAlpha
    push_cast
    have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hs']
    ring
  rw [mul_assoc (I0:ℂ),← Complex.exp_add, h,Complex.exp_add]
  ring

/-- Math Workspace anchor: h-18577488f0e62952。真实角频率 Gaussian Fourier 积分。 -/
theorem gaussian_fourier_angular (α t : ℝ) (hα : 0 < α) :
    (∫ v : ℝ, phase (t*v) * (Real.exp (-α*v^2/2) : ℝ)) =
      ((Real.sqrt (2*Real.pi/α) * Real.exp (-t^2/(2*α))) : ℝ) := by
  have hb : 0 < ((α/2 : ℝ):ℂ).re := by simp; positivity
  have h := fourierIntegral_gaussian hb (t:ℂ)
  have h1 : (fun v:ℝ => phase (t*v) * (Real.exp (-α*v^2/2):ℝ)) =
      fun v:ℝ => Complex.exp (Complex.I * (t:ℂ) * ↑v) * Complex.exp (-((α/2:ℝ):ℂ)*↑v^2) := by
    funext v
    unfold phase
    rw [Complex.ofReal_exp]
    congr 2 <;> push_cast <;> ring
  rw [h1,h]
  have hc : ((Real.pi:ℂ)/((α/2:ℝ):ℂ)) = ((2*Real.pi/α:ℝ):ℂ) := by
    push_cast
    ring
  have hsqrt : ((Real.sqrt (2*Real.pi/α):ℝ):ℂ) = ((2*Real.pi/α:ℝ):ℂ)^(1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0 ≤ 2*Real.pi/α)]
    norm_num
  rw [hc,← hsqrt,Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2
  push_cast
  ring

def gaussianJointDensity (s β : ℝ) (r : NNReal) (z : ℝ×ℝ) : ℝ :=
  gaussianPDFReal 0 (gaussianPhaseVar s) z.1 *
    gaussianPDFReal (β*z.1) (gaussianPhaseConditionalVar s r) z.2

def gaussianPhaseWigner (s β I0 : ℝ) (r : NNReal) (u p : ℝ) : ℂ :=
  (1/(2*Real.pi*gaussianCoherenceTrace s I0) : ℝ) *
    ∫ v : ℝ, phase (-p*v) *
      continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β I0) (u+v/2,u-v/2)

/-- Math Workspace anchor: h-18577488f0e62952。实际随机场总平均平方能量。 -/
theorem gaussian_phase_trace (s β I0 : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 ≤ I0) :
    meanEnergy (gaussianReal 0 r) (sectionField (volume : Measure ℝ) (gaussianPhaseField s β I0)) =
      gaussianCoherenceTrace s I0 := by
  rw [sectionField_meanEnergy (gaussian_phase_field_memLp s β I0 r hs hI).2]
  have he (x : ℝ) : pointIntensity (gaussianReal 0 r) (gaussianPhaseField s β I0) x =
      gaussianCoherenceIntensity s I0 x := by
    unfold gaussianPhaseField
    rw [phaseMultiply_intensity]
    unfold pointIntensity
    simp [gaussian_coherence_field_norm_sq s I0 hI]
  simp_rw [he]
  exact gaussian_trace_integral s I0 hs

/-- Math Workspace anchor: h-18577488f0e62952。归一化实际相空间积分等于联合 Gaussian PDF。 -/
theorem gaussian_phase_fourier_density (s β I0 : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 < I0)
    (u p : ℝ) :
    gaussianPhaseWigner s β I0 r u p = (gaussianJointDensity s β r (u,p) : ℂ) := by
  let α := gaussianPhaseAlpha s r
  have hα : 0 < α := gaussian_phase_alpha_pos s r hs
  have h (v : ℝ) : phase (-p*v) *
      continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β I0) (u+v/2,u-v/2) =
      ((I0*Real.exp (-u^2/(2*s^2)):ℝ):ℂ) *
        (phase ((β*u-p)*v) * (Real.exp (-α*v^2/2):ℝ)) := by
    rw [gaussian_phase_midpoint_kernel s β I0 r hs hI.le]
    have hp : phase (-p*v) * phase (β*u*v) = phase ((β*u-p)*v) := by
      unfold phase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hp]
    ring
  unfold gaussianPhaseWigner
  simp_rw [h]
  have hi : (∫ v:ℝ, ((I0*Real.exp (-u^2/(2*s^2)):ℝ):ℂ) *
        (phase ((β*u-p)*v) * (Real.exp (-α*v^2/2):ℝ))) =
      ((I0*Real.exp (-u^2/(2*s^2)):ℝ):ℂ) *
        (∫ v:ℝ, phase ((β*u-p)*v) * (Real.exp (-α*v^2/2):ℝ)) :=
    integral_const_mul _ _
  rw [hi,gaussian_fourier_angular α (β*u-p) hα]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  unfold gaussianJointDensity
  rw [gaussianPDFReal_def,gaussianPDFReal_def]
  dsimp [gaussianPhaseVar,gaussianPhaseConditionalVar]
  change 1/(2*Real.pi*gaussianCoherenceTrace s I0) *
      (I0 * Real.exp (-u^2/(2*s^2)) *
        (Real.sqrt (2*Real.pi/α)*Real.exp (-(β*u-p)^2/(2*α)))) =
      (Real.sqrt (2*Real.pi*s^2))⁻¹ * Real.exp (-(u-0)^2/(2*s^2)) *
        ((Real.sqrt (2*Real.pi*α))⁻¹ * Real.exp (-(p-β*u)^2/(2*α)))
  rw [sub_zero,show (β*u-p)^2 = (p-β*u)^2 by ring]
  have hp : 0 < Real.pi := Real.pi_pos
  have hpi : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hpa : 0 < Real.sqrt (2*Real.pi*α) := by positivity
  have hss : Real.sqrt (2*Real.pi*s^2) = Real.sqrt (2*Real.pi)*s := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hs.le]
  have hprod : Real.sqrt (2*Real.pi/α) * Real.sqrt (2*Real.pi*α) = 2*Real.pi := by
    rw [← Real.sqrt_mul (by positivity),show 2*Real.pi/α*(2*Real.pi*α) = (2*Real.pi)^2 by
      field_simp [hα.ne'],Real.sqrt_sq (by positivity)]
  rw [hss,gaussianCoherenceTrace]
  field_simp [hs.ne',hI.ne',hp.ne',hpi.ne',hpa.ne']
  nlinarith only [hprod]

def gaussianPhasePairBase (s : ℝ) (r : NNReal) : Measure (ℝ×ℝ) :=
  (gaussianReal 0 (gaussianPhaseVar s)).prod (gaussianReal 0 (gaussianPhaseConditionalVar s r))

def gaussianPhaseShear (β : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (z.1,β*z.1+z.2)

theorem gaussian_phase_shear_measurable (β : ℝ) : Measurable (gaussianPhaseShear β) := by
  unfold gaussianPhaseShear
  fun_prop

def gaussianPhasePairMeasure (s β : ℝ) (r : NNReal) : Measure (ℝ×ℝ) :=
  Measure.map (gaussianPhaseShear β) (gaussianPhasePairBase s r)

instance gaussianPhasePairBaseProb (s : ℝ) (r : NNReal) :
    IsProbabilityMeasure (gaussianPhasePairBase s r) := by
  unfold gaussianPhasePairBase
  infer_instance

instance gaussianPhasePairMeasureProb (s β : ℝ) (r : NNReal) :
    IsProbabilityMeasure (gaussianPhasePairMeasure s β r) := by
  unfold gaussianPhasePairMeasure
  exact Measure.isProbabilityMeasure_map (gaussian_phase_shear_measurable β).aemeasurable

theorem gaussian_joint_density_measurable (s β : ℝ) (r : NNReal) :
    Measurable (gaussianJointDensity s β r) := by
  unfold gaussianJointDensity
  simp only [gaussianPDFReal_def]
  fun_prop

/-- Math Workspace anchor: h-18577488f0e62952。初始 Gaussian 密度逐点非负。 -/
theorem gaussian_joint_density_nonneg (s β : ℝ) (r : NNReal) (z : ℝ×ℝ) :
    0 ≤ gaussianJointDensity s β r z :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..)

set_option maxHeartbeats 250000 in
theorem gaussian_phase_pair_lintegral (s β : ℝ) (r : NNReal) (hs : 0 < s)
    (f : ℝ×ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ z, f z ∂gaussianPhasePairMeasure s β r) =
      ∫⁻ z, ENNReal.ofReal (gaussianJointDensity s β r z) * f z ∂(volume.prod volume) := by
  let V := gaussianPhaseVar s
  let A := gaussianPhaseConditionalVar s r
  have hV : V ≠ 0 := by
    change (⟨s^2,sq_nonneg _⟩:NNReal) ≠ 0
    intro h; exact pow_ne_zero 2 hs.ne' (congrArg NNReal.toReal h)
  have hA : A ≠ 0 := by
    have h := gaussian_phase_alpha_pos s r hs
    intro h0; exact h.ne' (congrArg NNReal.toReal h0)
  unfold gaussianPhasePairMeasure gaussianPhasePairBase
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
    lintegral_prod _ ((gaussian_joint_density_measurable s β r).ennreal_ofReal.mul hf).aemeasurable]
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

theorem gaussian_center_second_moment (v : NNReal) :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = v := by
  have hv := variance_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simpa only [id_eq,integral_id_gaussianReal,sub_zero] using hv

/-- Math Workspace anchor: h-18577488f0e62952。实际联合 Gaussian 概率测度的一、二阶矩。 -/
theorem gaussian_phase_pair_actual_moments (s β : ℝ) (r : NNReal) :
    let μ := gaussianPhasePairMeasure s β r
    (∫ z : ℝ×ℝ, z.1 ∂μ) = 0 ∧
    (∫ z : ℝ×ℝ, z.2 ∂μ) = 0 ∧
    (∫ z : ℝ×ℝ, z.1^2 ∂μ) = s^2 ∧
    (∫ z : ℝ×ℝ, z.1*z.2 ∂μ) = β*s^2 ∧
    (∫ z : ℝ×ℝ, z.2^2 ∂μ) = β^2*s^2+gaussianPhaseAlpha s r := by
  let V := gaussianPhaseVar s
  let A := gaussianPhaseConditionalVar s r
  let μ := gaussianPhasePairBase s r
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
  have eU2 : (∫ z : ℝ×ℝ, z.1^2 ∂μ) = s^2 := by
    change (∫ z:ℝ×ℝ, z.1^2 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    simpa only [mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
      (integral_prod_mul (μ:=gaussianReal 0 V) (ν:=gaussianReal 0 A)
        (fun x:ℝ => x^2) (fun _ => (1:ℝ))).trans (by rw [gaussian_center_second_moment];simp [V,gaussianPhaseVar])
  have eZ2 : (∫ z : ℝ×ℝ, z.2^2 ∂μ) = gaussianPhaseAlpha s r := by
    change (∫ z:ℝ×ℝ, z.2^2 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    simpa only [mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
      (integral_prod_mul (μ:=gaussianReal 0 V) (ν:=gaussianReal 0 A)
        (fun _ => (1:ℝ)) (fun x:ℝ => x^2)).trans (by rw [gaussian_center_second_moment];simp [A,gaussianPhaseConditionalVar])
  have eUZ : (∫ z : ℝ×ℝ, z.1*z.2 ∂μ) = 0 := by
    change (∫ z:ℝ×ℝ, z.1*z.2 ∂(gaussianReal 0 V).prod (gaussianReal 0 A)) = _
    calc
      _ = (∫ x:ℝ,x ∂gaussianReal 0 V) * (∫ y:ℝ,y ∂gaussianReal 0 A) :=
        integral_prod_mul (fun x:ℝ => x) (fun y:ℝ => y)
      _ = _ := by rw [integral_id_gaussianReal,zero_mul]
  dsimp only
  rw [gaussianPhasePairMeasure]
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
    (∫ z:ℝ×ℝ,z.1^2 ∂μ) = s^2 ∧ (∫ z:ℝ×ℝ, z.1*(β*z.1+z.2) ∂μ) = β*s^2 ∧
    (∫ z:ℝ×ℝ,(β*z.1+z.2)^2 ∂μ) = β^2*s^2+gaussianPhaseAlpha s r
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

/-- Math Workspace anchor: h-18577488f0e62952。联合密度测度等于独立 Gaussian 推前。 -/
theorem gaussian_phase_pair_density_measure (s β : ℝ) (r : NNReal) (hs : 0 < s) :
    gaussianPhasePairMeasure s β r =
      (volume.prod volume).withDensity (fun z => ENNReal.ofReal (gaussianJointDensity s β r z)) := by
  apply (Measure.ext_iff_lintegral _).2
  intro f hf
  rw [gaussian_phase_pair_lintegral s β r hs f hf]
  exact (lintegral_withDensity_eq_lintegral_mul _
    (gaussian_joint_density_measurable s β r).ennreal_ofReal hf).symm

/-- Math Workspace anchor: h-18577488f0e62952。联合密度质量严格为一。 -/
theorem gaussian_phase_joint_mass (s β : ℝ) (r : NNReal) (hs : 0 < s) :
    (∫⁻ z, ENNReal.ofReal (gaussianJointDensity s β r z) ∂(volume.prod volume)) = 1 := by
  have h := gaussian_phase_pair_lintegral s β r hs (fun _ => 1) measurable_const
  simpa using h.symm

def gaussianPhasePairCovariance (s β : ℝ) (r : NNReal) : Matrix (Fin 2) (Fin 2) ℝ :=
  let μ := gaussianPhasePairMeasure s β r
  let m := ∫ z:ℝ×ℝ,z.1 ∂μ
  let n := ∫ z:ℝ×ℝ,z.2 ∂μ
  !![∫ z:ℝ×ℝ,(z.1-m)^2 ∂μ, ∫ z:ℝ×ℝ,(z.1-m)*(z.2-n) ∂μ;
    ∫ z:ℝ×ℝ,(z.2-n)*(z.1-m) ∂μ, ∫ z:ℝ×ℝ,(z.2-n)^2 ∂μ]

/-- Math Workspace anchor: h-18577488f0e62952。真实中心协方差矩阵条目。 -/
theorem gaussian_phase_pair_covariance (s β : ℝ) (r : NNReal) :
    gaussianPhasePairCovariance s β r =
      !![s^2,β*s^2;β*s^2,β^2*s^2+gaussianPhaseAlpha s r] := by
  obtain ⟨hu,hp,hu2,hup,hp2⟩ := gaussian_phase_pair_actual_moments s β r
  unfold gaussianPhasePairCovariance
  simp only [hu,hp,sub_zero,hu2,hup,hp2]
  have h : (∫ z:ℝ×ℝ,z.2*z.1 ∂gaussianPhasePairMeasure s β r) = β*s^2 := by
    simpa only [mul_comm] using hup
  rw [h]

/-- Math Workspace anchor: h-18577488f0e62952。真实中心协方差行列式。 -/
theorem gaussian_phase_pair_determinant (s β : ℝ) (r : NNReal) (hs : 0 < s) :
    Matrix.det (gaussianPhasePairCovariance s β r) = s^2*gaussianPhaseAlpha s r ∧
      Matrix.det (gaussianPhasePairCovariance s β r) = 1/4+s^2*(r:ℝ) := by
  rw [gaussian_phase_pair_covariance,Matrix.det_fin_two]
  change s^2*(β^2*s^2+gaussianPhaseAlpha s r)-(β*s^2)*(β*s^2) =
      s^2*gaussianPhaseAlpha s r ∧
    s^2*(β^2*s^2+gaussianPhaseAlpha s r)-(β*s^2)*(β*s^2) = 1/4+s^2*(r:ℝ)
  constructor
  · ring
  · unfold gaussianPhaseAlpha
    field_simp [hs.ne']
    ring

/-- Math Workspace anchor: h-18577488f0e62952。实际 x,y 核的源解析公式。 -/
theorem gaussian_phase_kernel_actual (s β I0 : ℝ) (r : NNReal) (hI : 0 ≤ I0)
    (x y : ℝ) :
    continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β I0) (x,y) =
      (I0:ℂ) * Complex.exp
        (-((x:ℂ)^2+(y:ℂ)^2)/(4*(s:ℂ)^2) -
          (r:ℂ)*((x:ℂ)-(y:ℂ))^2/2 +
          Complex.I * (β:ℂ)*((x:ℂ)^2-(y:ℂ)^2)/2) := by
  unfold gaussianPhaseField
  rw [phaseMultiply_kernel,gaussian_phase_base_kernel_exact s I0 r hI]
  unfold gaussianPhaseBaseKernel phase
  push_cast
  rw [Complex.exp_add]
  have h : (((β:ℂ)*(x:ℂ)^2/2)-(β:ℂ)*(y:ℂ)^2/2)*Complex.I =
      Complex.I*(β:ℂ)*((x:ℂ)^2-(y:ℂ)^2)/2 := by ring
  have h1 : -((x:ℂ)^2+(y:ℂ)^2)/(4*(s:ℂ)^2) -
      (r:ℂ)*((x:ℂ)-(y:ℂ))^2/2 =
      -((x:ℂ)^2+(y:ℂ)^2)/(4*(s:ℂ)^2) +
        -(r:ℂ)*((x:ℂ)-(y:ℂ))^2/2 := by ring
  rw [h,h1,Complex.exp_add]
  ring

/-- Math Workspace anchor: h-18577488f0e62952。真实点强度不改。 -/
theorem gaussian_phase_intensity_actual (s β I0 : ℝ) (r : NNReal) (hI : 0 ≤ I0) (x : ℝ) :
    pointIntensity (gaussianReal 0 r) (gaussianPhaseField s β I0) x =
      gaussianCoherenceIntensity s I0 x := by
  unfold gaussianPhaseField
  rw [phaseMultiply_intensity]
  unfold pointIntensity
  simp [gaussian_coherence_field_norm_sq s I0 hI]

/-- Math Workspace anchor: h-18577488f0e62952。实际 Hilbert 协方差迹恒等式。 -/
theorem gaussian_phase_covariance_trace_actual {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (s β I0 : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 ≤ I0) :
    let K := covariance (gaussianReal 0 r)
      (sectionField (volume : Measure ℝ) (gaussianPhaseField s β I0))
    Summable (fun i => (inner ℂ (b i) (K (b i))).re) ∧
    (∑' i, (inner ℂ (b i) (K (b i))).re) = gaussianCoherenceTrace s I0 := by
  obtain ⟨hm,hL⟩ := gaussian_phase_field_memLp s β I0 r hs hI
  obtain ⟨hS,hT⟩ := covariance_trace_parseval b (sectionField_memLp_rep hm hL).1
  exact ⟨hS,hT.trans (gaussian_phase_trace s β I0 r hs hI)⟩

end MathLibrary.OpticalCoherence

