import MathLibrary.OpticalCoherence.GaussianKernel
import MathLibrary.OpticalCoherence.CovarianceProjection

open MeasureTheory Filter InnerProductSpace ProbabilityTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def gaussianCoherenceD (s l : ℝ) : ℝ := Real.sqrt (1+4*s^2/l^2)
def gaussianCoherenceTrace (s I0 : ℝ) : ℝ := I0 * Real.sqrt (2*Real.pi) * s

/-- Math Workspace anchor: h-542bfb470a4a857e。真实高斯强度积分与谱迹。 -/
theorem gaussian_trace_integral (s I0 : ℝ) (hs : 0 < s) :
    (∫ x, gaussianCoherenceIntensity s I0 x) = gaussianCoherenceTrace s I0 := by
  unfold gaussianCoherenceIntensity gaussianCoherenceTrace
  calc
    _ = I0 * (∫ x : ℝ, Real.exp (-(1/(2*s^2))*x^2)) := by
      convert (integral_const_mul I0 (fun x : ℝ => Real.exp (-(1/(2*s^2))*x^2))) using 1
      apply integral_congr_ae
      filter_upwards with x
      congr 2
      ring
    _ = _ := by
      rw [integral_gaussian, show Real.pi / (1/(2*s^2)) = (2*Real.pi)*s^2 by field_simp,
        Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_sq hs.le]
      ring

theorem integral_exp_quadratic_linear (a b c : ℝ) (ha : 0 < a) :
    (∫ y : ℝ, Real.exp (-a*y^2+b*y+c)) =
      Real.exp (c+b^2/(4*a)) * Real.sqrt (Real.pi/a) := by
  have h (y : ℝ) : -a*y^2+b*y+c = c+b^2/(4*a) + -a*(y + -(b/(2*a)))^2 := by
    field_simp [ha.ne']; ring
  calc
    _ = ∫ y : ℝ, Real.exp (c+b^2/(4*a)) * Real.exp (-a*(y + -(b/(2*a)))^2) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [h,Real.exp_add]
    _ = Real.exp (c+b^2/(4*a)) * (∫ y : ℝ, Real.exp (-a*(y + -(b/(2*a)))^2)) :=
      integral_const_mul _ _
    _ = _ := by
      rw [show (∫ y : ℝ, Real.exp (-a*(y + -(b/(2*a)))^2)) =
          ∫ y : ℝ, Real.exp (-a*y^2) from integral_add_right_eq_self (fun y : ℝ =>
              Real.exp (-a*y^2)) (-(b/(2*a))), integral_gaussian]

theorem gaussian_coherence_square_form (s l I0 : ℝ) (p : ℝ × ℝ) :
    (gaussianCoherenceKernel s l I0 p)^2 =
      I0^2 * Real.exp (-(1/(2*s^2)+1/l^2)*(p.1^2+p.2^2) + 2/l^2*p.1*p.2) := by
  unfold gaussianCoherenceKernel
  rw [mul_pow,mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem gaussian_coherence_square_integrable (s l I0 : ℝ) (hs : 0 < s) (hI : 0 ≤ I0) :
    Integrable (fun p : ℝ×ℝ => (gaussianCoherenceKernel s l I0 p)^2) (volume.prod volume) := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (continuousKernel_memLp (gaussian_coherence_field_measurable s I0)
    (gaussian_coherence_field_memLp s l I0 hs hI)).1).1
      (continuousKernel_memLp (gaussian_coherence_field_measurable s I0)
    (gaussian_coherence_field_memLp s l I0 hs hI))
  simp_rw [gaussian_coherence_kernel_exact s l I0 hI, Complex.norm_real,Real.norm_eq_abs,sq_abs] at hi
  exact hi

/-- Math Workspace anchor: h-542bfb470a4a857e。真实连续核平方积分。 -/
theorem gaussian_coherence_square_integral (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 ≤ I0) :
    (∫ p : ℝ×ℝ, (gaussianCoherenceKernel s l I0 p)^2 ∂(volume.prod volume)) =
      (gaussianCoherenceTrace s I0)^2 / gaussianCoherenceD s l := by
  let a := 1/(2*s^2)+1/l^2
  let b := 2/l^2
  let d := a - b^2/(4*a)
  have ha : 0 < a := by dsimp [a]; positivity
  have had : a*d = (1+4*s^2/l^2)/(4*s^4) := by
    dsimp only [d]
    calc
      _ = a^2 - b^2/4 := by field_simp [ha.ne']
      _ = _ := by dsimp [a,b]; field_simp [hs.ne',hl.ne']; ring
  have hd : 0 < d := by
    have h : 0 < a*d := by rw [had]; positivity
    exact pos_of_mul_pos_right h ha.le
  have hD : 0 < gaussianCoherenceD s l := by unfold gaussianCoherenceD; positivity
  have hD2 : (gaussianCoherenceD s l)^2 = 1+4*s^2/l^2 := by
    unfold gaussianCoherenceD; exact Real.sq_sqrt (by positivity)
  have hroot : Real.sqrt (a*d) = gaussianCoherenceD s l / (2*s^2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), had, div_pow,hD2]
    ring
  have hrow (x : ℝ) :
      (∫ y : ℝ, (gaussianCoherenceKernel s l I0 (x,y))^2) =
        I0^2 * Real.sqrt (Real.pi/a) * Real.exp (-d*x^2) := by
    calc
      _ = ∫ y : ℝ, I0^2 * Real.exp (-a*y^2+(b*x)*y+(-a*x^2)) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [gaussian_coherence_square_form]
        change I0^2 * Real.exp (-a*(x^2+y^2) + b*x*y) = _
        congr 2
        ring
      _ = I0^2 * (∫ y : ℝ, Real.exp (-a*y^2+(b*x)*y+(-a*x^2))) :=
        integral_const_mul _ _
      _ = _ := by
        rw [integral_exp_quadratic_linear a (b*x) (-a*x^2) ha]
        have hh : -a*x^2 + (b*x)^2/(4*a) = -d*x^2 := by dsimp [d]; ring
        rw [hh]
        ring
  rw [integral_prod _ (gaussian_coherence_square_integrable s l I0 hs hI)]
  simp_rw [hrow]
  calc
    _ = (I0^2 * Real.sqrt (Real.pi/a)) * (∫ x:ℝ, Real.exp (-d*x^2)) :=
      integral_const_mul _ _
    _ = (I0^2 * Real.sqrt (Real.pi/a)) * Real.sqrt (Real.pi/d) := by rw [integral_gaussian]
    _ = _ := by
      rw [Real.sqrt_div Real.pi_pos.le a, Real.sqrt_div Real.pi_pos.le d]
      have hh : Real.sqrt a * Real.sqrt d = gaussianCoherenceD s l / (2*s^2) :=
        (Real.sqrt_mul ha.le d).symm.trans hroot
      have hp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      unfold gaussianCoherenceTrace
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)]
      calc
        _ = I0^2 * ((Real.sqrt Real.pi * Real.sqrt Real.pi)/(Real.sqrt a * Real.sqrt d)) := by ring
        _ = _ := by rw [hp,hh]; field_simp [hs.ne',hD.ne']

/-- Math Workspace anchor: h-542bfb470a4a857e。实际连续特征基、迹及平方谱和。 -/
theorem gaussian_coherence_effective_spectrum (s l I0 : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hI : 0 < I0) :
    let F := gaussianCoherenceField s I0
    let μ := gaussianCoherenceMeasure l
    let K := covariance μ (sectionField (volume : Measure ℝ) F)
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℝ))) (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, K (b i) = (lam i : ℂ) • b i) ∧
      Summable lam ∧ Summable (fun i => lam i^2) ∧
      (∑' i, lam i) = gaussianCoherenceTrace s I0 ∧
      (∑' i, lam i^2) / (∑' i, lam i)^2 = 1/gaussianCoherenceD s l ∧
      (∑' i, lam i)^2 / (∑' i, lam i^2) = gaussianCoherenceD s l := by
  dsimp only
  let F := gaussianCoherenceField s I0
  let μ := gaussianCoherenceMeasure l
  have hFm := gaussian_coherence_field_measurable s I0
  have hF := gaussian_coherence_field_memLp s l I0 hs hI.le
  have hA := (sectionField_memLp_rep hFm hF).1
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℂ 2 (volume : Measure ℝ)) := inferInstance
  obtain ⟨ι, hcount, b, lam, hn, he⟩ := covariance_complete_eigenbasis hA
  letI := hcount
  obtain ⟨_,hSum,hT⟩ := covariance_eigen_trace b hA lam he
  have hT' : (∑' i, lam i) = gaussianCoherenceTrace s I0 := by
    rw [hT, sectionField_meanEnergy hF]
    simp_rw [gaussian_coherence_intensity_exact s l I0 _ hI.le]
    exact gaussian_trace_integral s I0 hs
  have hSq := covariance_kernel_hilbertSchmidt b hFm hF
  dsimp only at hSq
  have hn' (i : ι) : ‖covariance μ (sectionField volume F) (b i)‖^2 = lam i^2 := by
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i),b.orthonormal.1,mul_one]
  change Summable (fun i => ‖covariance μ (sectionField volume F) (b i)‖^2) ∧
    (∑' i, ‖covariance μ (sectionField volume F) (b i)‖^2) =
      ∫ p, ‖continuousKernel (gaussianCoherenceMeasure l) (gaussianCoherenceField s I0) p‖^2 ∂(volume.prod volume) at hSq
  simp_rw [hn',gaussian_coherence_kernel_exact s l I0 hI.le,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hSq
  rw [gaussian_coherence_square_integral s l I0 hs hl hI.le] at hSq
  have hTp : 0 < gaussianCoherenceTrace s I0 := by unfold gaussianCoherenceTrace; positivity
  have hDp : 0 < gaussianCoherenceD s l := by unfold gaussianCoherenceD; positivity
  refine ⟨ι,hcount,b,lam,hn,he,hSum,hSq.1,hT',?_,?_⟩
  · rw [hT',hSq.2]; field_simp [hTp.ne',hDp.ne']
  · rw [hT',hSq.2]; field_simp [hTp.ne',hDp.ne']


def gaussianModeA (s l : ℝ) := 1/(4*s^2)+1/(2*l^2)
def gaussianModeB (l : ℝ) := 1/l^2
def gaussianModeBeta (s l : ℝ) := gaussianCoherenceD s l/(4*s^2)
def gaussianModeLambda (s l I0 : ℝ) := I0 * Real.sqrt (Real.pi/(gaussianModeA s l+gaussianModeBeta s l))

def gaussianModeFun (beta : ℝ) (x : ℝ) : ℂ := Real.exp (-beta*x^2)

theorem gaussian_mode_beta_pos (s l : ℝ) (hs : 0 < s) : 0 < gaussianModeBeta s l := by
  unfold gaussianModeBeta gaussianCoherenceD
  positivity

theorem gaussian_mode_beta_equation (s l : ℝ) (hs : 0 < s) (hl : 0 < l) :
    gaussianModeA s l - (gaussianModeB l)^2/(4*(gaussianModeA s l+gaussianModeBeta s l)) =
       gaussianModeBeta s l := by
  let a := gaussianModeA s l
  let b := gaussianModeB l
  let β := gaussianModeBeta s l
  have ha : 0 < a := by unfold a gaussianModeA; positivity
  have hb : 0 < β := gaussian_mode_beta_pos s l hs
  have hβsq : β^2 = a^2 - b^2/4 := by
    unfold β a b gaussianModeBeta gaussianModeA gaussianModeB
    rw [div_pow,gaussianCoherenceD, Real.sq_sqrt (by positivity)]
    field_simp [hs.ne',hl.ne']
    ring
  change a - b^2/(4*(a+β)) = β
  have hp : 0 < a+β := add_pos ha hb
  field_simp [hp.ne']
  linarith

theorem gaussian_mode_fun_measurable (β : ℝ) : Measurable (gaussianModeFun β) := by
  unfold gaussianModeFun; fun_prop

theorem gaussian_mode_fun_norm_sq (β : ℝ) (x : ℝ) :
    ‖gaussianModeFun β x‖^2 = Real.exp (-(2*β)*x^2) := by
  unfold gaussianModeFun
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem gaussian_mode_memLp (β : ℝ) (hb : 0 < β) : MemLp (gaussianModeFun β) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (gaussian_mode_fun_measurable β).aestronglyMeasurable).2
  simp_rw [gaussian_mode_fun_norm_sq β]
  exact integrable_exp_neg_mul_sq (by positivity)

def gaussianModeLp (β : ℝ) (hb : 0 < β) : Lp ℂ 2 (volume : Measure ℝ) :=
  (gaussian_mode_memLp β hb).toLp (gaussianModeFun β)

theorem gaussian_mode_norm_sq (β : ℝ) (hb : 0 < β) :
    ‖gaussianModeLp β hb‖^2 = Real.sqrt (Real.pi/(2*β)) := by
  unfold gaussianModeLp
  rw [← intensity_eq_norm_sq (gaussian_mode_memLp β hb), intensity]
  simp_rw [gaussian_mode_fun_norm_sq β]
  rw [integral_gaussian]

theorem gaussian_mode_nonzero (β : ℝ) (hb : 0 < β) :
    gaussianModeLp β hb ≠ 0 := by
  intro h
  have hh := gaussian_mode_norm_sq β hb
  rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  have hp : 0 < Real.sqrt (Real.pi/(2*β)) := by positivity
  linarith

theorem gaussian_kernel_exponential_form (s l I0 x y : ℝ) :
    gaussianCoherenceKernel s l I0 (x,y) =
      I0 * Real.exp (-(gaussianModeA s l)*(x^2+y^2)+gaussianModeB l*x*y) := by
  unfold gaussianCoherenceKernel gaussianModeA gaussianModeB
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- Math Workspace anchor: h-7187bffb3dce9301。高斯候选的真实积分方程。 -/
theorem gaussian_mode_integral_equation (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l)
    (x : ℝ) :
    (∫ y, gaussianCoherenceKernel s l I0 (x,y)*Real.exp (-(gaussianModeBeta s l)*y^2)) =
      gaussianModeLambda s l I0 * Real.exp (-(gaussianModeBeta s l)*x^2) := by
  let a := gaussianModeA s l
  let b := gaussianModeB l
  let β := gaussianModeBeta s l
  have hp : 0 < a+β := add_pos (by unfold a gaussianModeA; positivity) (gaussian_mode_beta_pos s l hs)
  calc
    _ = ∫ y : ℝ, I0 * Real.exp (-(a+β)*y^2+(b*x)*y+(-a*x^2)) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [gaussian_kernel_exponential_form,mul_assoc,← Real.exp_add]
      congr 2
      change -a*(x^2+y^2)+b*x*y+-β*y^2 = _
      ring
    _ = I0 * (∫ y : ℝ, Real.exp (-(a+β)*y^2+(b*x)*y+(-a*x^2))) := integral_const_mul _ _
    _ = _ := by
      rw [integral_exp_quadratic_linear (a+β) (b*x) (-a*x^2) hp]
      have hh : -a*x^2 + (b*x)^2/(4*(a+β)) = -β*x^2 := by
        have he : a - b^2/(4*(a+β)) = β := gaussian_mode_beta_equation s l hs hl
        calc
          _ = -(a - b^2/(4*(a+β)))*x^2 := by ring
          _ = _ := by rw [he]
      rw [hh]
      change I0 * (Real.exp (-β*x^2) * Real.sqrt (Real.pi/(a+β))) =
        (I0 * Real.sqrt (Real.pi/(a+β))) * Real.exp (-β*x^2)
      ring

def gaussianCovariance (s l I0 : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  covariance (gaussianCoherenceMeasure l) (sectionField volume (gaussianCoherenceField s I0))

/-- Math Workspace anchor: h-7187bffb3dce9301。真实连续算子高斯特征向量。 -/
theorem gaussian_mode_actual_eigen (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 ≤ I0) :
    let β := gaussianModeBeta s l
    let ψ := gaussianModeLp β (gaussian_mode_beta_pos s l hs)
    gaussianCovariance s l I0 ψ = (gaussianModeLambda s l I0 : ℂ) • ψ := by
  dsimp only
  let β := gaussianModeBeta s l
  let hb := gaussian_mode_beta_pos s l hs
  let ψ := gaussianModeLp β hb
  have hker := covariance_kernel_apply (gaussian_coherence_field_measurable s I0)
    (gaussian_coherence_field_memLp s l I0 hs hI) (gaussian_mode_fun_measurable β)
    (gaussian_mode_memLp β hb)
  apply Lp.ext
  filter_upwards [hker, (gaussian_mode_memLp β hb).coeFn_toLp,
    Lp.coeFn_smul (gaussianModeLambda s l I0 : ℂ) ψ] with x hx hψ hsmul
  change gaussianCovariance s l I0 ψ x = (((gaussianModeLambda s l I0 : ℂ) • ψ) : Lp ℂ 2 volume) x
  rw [hsmul]
  change _ = (gaussianModeLambda s l I0 : ℂ) * ψ x
  rw [show ψ x = gaussianModeFun β x from hψ]
  change covariance (gaussianCoherenceMeasure l) (sectionField volume (gaussianCoherenceField s I0)) ψ x = _
  rw [show covariance (gaussianCoherenceMeasure l) (sectionField volume (gaussianCoherenceField s I0)) ψ x =
    integralKernelApply volume (continuousKernel (gaussianCoherenceMeasure l) (gaussianCoherenceField s I0))
      (gaussianModeFun β) x from hx]
  unfold integralKernelApply gaussianModeFun
  simp_rw [gaussian_coherence_kernel_exact s l I0 hI,← Complex.ofReal_mul]
  rw [integral_complex_ofReal,gaussian_mode_integral_equation s l I0 hs hl x]

theorem gaussian_mode_lambda_fraction (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 < I0) :
    gaussianModeLambda s l I0 / gaussianCoherenceTrace s I0 = 2/(1+gaussianCoherenceD s l) := by
  let D := gaussianCoherenceD s l
  have hD : 0 < D := by unfold D gaussianCoherenceD; positivity
  have hD2 : D^2 = 1+4*s^2/l^2 := by unfold D gaussianCoherenceD; exact Real.sq_sqrt (by positivity)
  have he : 2*s^2*(gaussianModeA s l+gaussianModeBeta s l) = (1+D)^2/4 := by
    unfold gaussianModeA gaussianModeBeta
    change 2*s^2*(1/(4*s^2)+1/(2*l^2)+D/(4*s^2)) = _
    field_simp [hs.ne',hl.ne']
    have hD2mul : D^2*l^2 = l^2+4*s^2 := by
      rw [hD2]
      field_simp [hl.ne']
    nlinarith [hD2mul]
  have ha : 0 < gaussianModeA s l+gaussianModeBeta s l :=
    add_pos (by unfold gaussianModeA; positivity) (gaussian_mode_beta_pos s l hs)
  unfold gaussianModeLambda gaussianCoherenceTrace
  -- use squared ratios and positivity rather than taking an unspecified square root
  have hleft : 0 ≤ I0 * Real.sqrt (Real.pi/(gaussianModeA s l+gaussianModeBeta s l)) /
      (I0*Real.sqrt (2*Real.pi)*s) := by positivity
  have hright : 0 ≤ 2/(1+D) := by positivity
  change I0 * Real.sqrt (Real.pi/(gaussianModeA s l+gaussianModeBeta s l)) /
      (I0 * Real.sqrt (2*Real.pi) * s) = 2/(1+D)
  have hh : (I0 * Real.sqrt (Real.pi/(gaussianModeA s l+gaussianModeBeta s l)) /
      (I0*Real.sqrt (2*Real.pi)*s))^2 = (2/(1+D))^2 := by
    rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ Real.pi/(gaussianModeA s l+gaussianModeBeta s l)),
      Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi),div_pow]
    field_simp [hI.ne',hs.ne',ha.ne',Real.pi_ne_zero,(by positivity : (1+D) ≠ 0)]
    nlinarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hh |>.elim id (fun h => by linarith)


abbrev ComplexRealL2 := Lp ℂ 2 (volume : Measure ℝ)

theorem l2_abs_complex_memLp (u : ComplexRealL2) : MemLp (fun x => ((‖u x‖:ℝ):ℂ)) 2 volume := by
  apply (Lp.memLp u).of_le
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp u).1.norm
  · filter_upwards with x
    simp [Complex.norm_real]

def l2AbsComplex (u : ComplexRealL2) : ComplexRealL2 :=
  (l2_abs_complex_memLp u).toLp (fun x => ((‖u x‖:ℝ):ℂ))

theorem gaussian_covariance_abs_dominates (s l I0 : ℝ) (hs : 0 < s) (hI : 0 < I0)
    (u : ComplexRealL2) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖gaussianCovariance s l I0 u x‖ ≤
      (gaussianCovariance s l I0 (l2AbsComplex u) x).re := by
  have hF := gaussian_coherence_field_memLp s l I0 hs hI.le
  have hFm := gaussian_coherence_field_measurable s I0
  have hu := covariance_kernel_applyLp hFm hF u
  have habs := covariance_kernel_apply hFm hF
    (Complex.continuous_ofReal.measurable.comp ((Lp.stronglyMeasurable u).measurable.norm))
      (l2_abs_complex_memLp u)
  filter_upwards [hu,habs] with x hx hxabs
  rw [show gaussianCovariance s l I0 u x =
      integralKernelApply volume (continuousKernel (gaussianCoherenceMeasure l) (gaussianCoherenceField s I0))
        (fun y => u y) x from hx,
    show gaussianCovariance s l I0 (l2AbsComplex u) x =
      integralKernelApply volume (continuousKernel (gaussianCoherenceMeasure l) (gaussianCoherenceField s I0))
        (fun y => (‖u y‖:ℂ)) x from hxabs]
  unfold integralKernelApply
  simp_rw [gaussian_coherence_kernel_exact s l I0 hI.le]
  calc
    _ ≤ ∫ y, ‖(gaussianCoherenceKernel s l I0 (x,y) : ℂ) * u y‖ := norm_integral_le_integral_norm _
    _ = ∫ y, gaussianCoherenceKernel s l I0 (x,y) * ‖u y‖ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (gaussian_coherence_kernel_positive s l I0 hI (x,y))]
    _ = _ := by simp_rw [← Complex.ofReal_mul]; rw [integral_complex_ofReal,Complex.ofReal_re]

theorem gaussian_mode_real_memLp (β : ℝ) (hb : 0 < β) :
    MemLp (fun x : ℝ => Real.exp (-β*x^2)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
  simp_rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  have h := integrable_exp_neg_mul_sq (b:=2*β) (by positivity)
  convert h using 1
  funext x
  congr 1
  push_cast
  ring

theorem gaussian_weight_integrable (β : ℝ) (hb : 0 < β) (u : ComplexRealL2) :
    Integrable (fun x => Real.exp (-β*x^2) * ‖u x‖) volume :=
  (gaussian_mode_real_memLp β hb).integrable_mul (Lp.memLp u).norm

theorem gaussian_weight_pos (β : ℝ) (hb : 0 < β) (u : ComplexRealL2) (hu : u ≠ 0) :
    0 < ∫ x, Real.exp (-β*x^2) * ‖u x‖ := by
  have hn : 0 ≤ ∫ x, Real.exp (-β*x^2) * ‖u x‖ := integral_nonneg fun _ => by positivity
  by_contra! h
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => by positivity :
      0 ≤ fun x => Real.exp (-β*x^2)*‖u x‖) (gaussian_weight_integrable β hb u)).mp
      (le_antisymm h hn)
  apply hu
  apply Lp.ext
  filter_upwards [hzero,Lp.coeFn_zero ℂ 2 volume] with x hx hz
  rw [hz]
  change Real.exp (-β*x^2) * ‖u x‖ = 0 at hx
  exact norm_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne')

theorem gaussian_real_test_integrable (β : ℝ) (hb : 0 < β) (v : ComplexRealL2) :
    Integrable (fun x => Real.exp (-β*x^2) * (v x).re) volume := by
  have hv : MemLp (fun x => (v x).re) 2 volume := Complex.reCLM.comp_memLp' (Lp.memLp v)
  exact (gaussian_mode_real_memLp β hb).integrable_mul hv

theorem gaussian_real_test_inner (β : ℝ) (hb : 0 < β) (v : ComplexRealL2) :
    (∫ x, Real.exp (-β*x^2) * (v x).re) = (inner ℂ (gaussianModeLp β hb) v).re := by
  have h := cross_eq_inner (gaussian_mode_memLp β hb) (Lp.memLp v)
  rw [Lp.toLp_coeFn] at h
  change cross volume (gaussianModeFun β) (fun x => v x) =
    inner ℂ (gaussianModeLp β hb) v at h
  rw [← h,cross]
  have hi := cross_integrable (gaussian_mode_memLp β hb) (Lp.memLp v)
  have hr := Complex.reCLM.integral_comp_comm hi
  calc
    _ = ∫ x, Complex.reCLM (conj (gaussianModeFun β x) * v x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [gaussianModeFun, Complex.conj_ofReal, Complex.reCLM_apply,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ = _ := hr

theorem gaussian_abs_test_inner (β : ℝ) (hb : 0 < β) (u : ComplexRealL2) :
    (inner ℂ (gaussianModeLp β hb) (l2AbsComplex u)).re =
      ∫ x, Real.exp (-β*x^2) * ‖u x‖ := by
  rw [← gaussian_real_test_inner]
  apply integral_congr_ae
  filter_upwards [(l2_abs_complex_memLp u).coeFn_toLp] with x hx
  change l2AbsComplex u x = (‖u x‖:ℂ) at hx
  rw [hx,Complex.ofReal_re]

/-- Math Workspace anchor: h-7187bffb3dce9301。严格正测试保证实际高斯特征值最大。 -/
theorem gaussian_covariance_maximal_mode (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 < I0)
    (u : ComplexRealL2) (hu : u ≠ 0) (lam : ℝ) (hlam : 0 ≤ lam)
    (he : gaussianCovariance s l I0 u = (lam:ℂ) • u) :
    lam ≤ gaussianModeLambda s l I0 := by
  let β := gaussianModeBeta s l
  let hb := gaussian_mode_beta_pos s l hs
  let ψ := gaussianModeLp β hb
  let K := gaussianCovariance s l I0
  let v := l2AbsComplex u
  have hdom := gaussian_covariance_abs_dominates s l I0 hs hI u
  have hself : IsSelfAdjoint K := (gaussian_coherence_source s l I0 hs hl hI).2.2.2.2.2.2.2.1
  have hψ : K ψ = (gaussianModeLambda s l I0 : ℂ) • ψ :=
    gaussian_mode_actual_eigen s l I0 hs hl hI.le
  have hpoint : ∀ᵐ x ∂(volume : Measure ℝ), lam * ‖u x‖ ≤ (K v x).re := by
    filter_upwards [hdom,Lp.coeFn_smul (lam:ℂ) u] with x hx hxsmul
    change ‖K u x‖ ≤ (K v x).re at hx
    rw [show K u = (lam:ℂ) • u from he,hxsmul] at hx
    simpa only [Pi.smul_apply, smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hlam] using hx
  have hp (x : ℝ) : 0 ≤ Real.exp (-β*x^2) := (Real.exp_pos _).le
  have hleft : Integrable (fun x => lam * (Real.exp (-β*x^2)*‖u x‖)) volume :=
    (gaussian_weight_integrable β hb u).const_mul lam
  have hright := gaussian_real_test_integrable β hb (K v)
  have hh := integral_mono_ae hleft hright (show ∀ᵐ x ∂(volume : Measure ℝ),
      lam * (Real.exp (-β*x^2)*‖u x‖) ≤ Real.exp (-β*x^2) * (K v x).re by
    filter_upwards [hpoint] with x hx
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx (hp x))
  rw [integral_const_mul,gaussian_real_test_inner β hb] at hh
  change lam * (∫ x:ℝ, Real.exp (-β*x^2)*‖u x‖) ≤ (inner ℂ ψ (K v)).re at hh
  have hsym : inner ℂ ψ (K v) = inner ℂ (K ψ) v := by
    rw [← ContinuousLinearMap.adjoint_inner_left, show K.adjoint = K from hself]
  rw [hsym,hψ,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,gaussian_abs_test_inner β hb u] at hh
  exact le_of_mul_le_mul_right hh (gaussian_weight_pos β hb u hu)

theorem gaussian_mode_normalized_eigen (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 ≤ I0) :
    let β := gaussianModeBeta s l
    let ψ := gaussianModeLp β (gaussian_mode_beta_pos s l hs)
    let ψn := ((‖ψ‖⁻¹ : ℝ):ℂ) • ψ
    ‖ψn‖ = 1 ∧ gaussianCovariance s l I0 ψn = (gaussianModeLambda s l I0 : ℂ) • ψn := by
  dsimp only
  let β := gaussianModeBeta s l
  let hb := gaussian_mode_beta_pos s l hs
  let ψ := gaussianModeLp β hb
  have hp : 0 < ‖ψ‖ := norm_pos_iff.mpr (gaussian_mode_nonzero β hb)
  change ‖((‖ψ‖⁻¹:ℝ):ℂ) • ψ‖ = 1 ∧
    gaussianCovariance s l I0 (((‖ψ‖⁻¹:ℝ):ℂ) • ψ) =
      (gaussianModeLambda s l I0 : ℂ) • (((‖ψ‖⁻¹:ℝ):ℂ) • ψ)
  constructor
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  · rw [map_smul, gaussian_mode_actual_eigen s l I0 hs hl hI]
    exact smul_comm _ _ _


theorem gaussian_eigenvalue_real_nonnegative (s l I0 : ℝ) (hs : 0 < s) (hI : 0 ≤ I0)
    (u : ComplexRealL2) (hu : u ≠ 0) (z : ℂ) (he : gaussianCovariance s l I0 u = z • u) :
    z.im = 0 ∧ 0 ≤ z.re := by
  have hA := (sectionField_memLp_rep (gaussian_coherence_field_measurable s I0)
    (gaussian_coherence_field_memLp s l I0 hs hI)).1
  have h := (covariance_quadratic hA u).2
  change inner ℂ u (gaussianCovariance s l I0 u) =
    ((∫ t, ‖inner ℂ u (sectionField volume (gaussianCoherenceField s I0) t)‖^2
      ∂gaussianCoherenceMeasure l):ℝ) at h
  rw [he, inner_smul_right,inner_self_eq_norm_sq_to_K] at h
  have hc : z * ((‖u‖^2:ℝ):ℂ) =
      ((∫ t, ‖inner ℂ u (sectionField volume (gaussianCoherenceField s I0) t)‖^2
        ∂gaussianCoherenceMeasure l):ℝ) := by
    push_cast
    exact h
  have hi := congrArg Complex.im hc
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add] at hi
  have hp : 0 < ‖u‖^2 := pow_pos (norm_pos_iff.mpr hu) 2
  have hz : z.im = 0 := (mul_eq_zero.mp hi).resolve_right hp.ne'
  have hr := congrArg Complex.re hc
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hr
  refine ⟨hz,?_⟩
  have hn : 0 ≤ ∫ t, ‖inner ℂ u (sectionField volume (gaussianCoherenceField s I0) t)‖^2
      ∂gaussianCoherenceMeasure l := integral_nonneg (fun _ => sq_nonneg _)
  rw [← hr] at hn
  exact nonneg_of_mul_nonneg_left hn hp

/-- Math Workspace anchor: h-7187bffb3dce9301。真正最大特征模态与归一化份额。 -/
theorem gaussian_first_mode_source (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 < I0) :
    let β := gaussianModeBeta s l
    let lam := gaussianModeLambda s l I0
    let ψ := gaussianModeLp β (gaussian_mode_beta_pos s l hs)
    let ψn := ((‖ψ‖⁻¹:ℝ):ℂ) • ψ
    0 < lam ∧ ‖ψn‖ = 1 ∧ gaussianCovariance s l I0 ψn = (lam:ℂ) • ψn ∧
      (fun x => ψn x) =ᵐ[(volume : Measure ℝ)] (fun x => ((‖ψ‖⁻¹ * Real.exp (-β*x^2):ℝ):ℂ)) ∧
      (∀ u : ComplexRealL2, u ≠ 0 → ∀ z : ℂ, gaussianCovariance s l I0 u = z • u →
        z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ lam) ∧
      lam / gaussianCoherenceTrace s I0 = 2/(1+gaussianCoherenceD s l) := by
  dsimp only
  let β := gaussianModeBeta s l
  let hb := gaussian_mode_beta_pos s l hs
  let ψ := gaussianModeLp β hb
  let ψn := ((‖ψ‖⁻¹:ℝ):ℂ) • ψ
  let lam := gaussianModeLambda s l I0
  have hp : 0 < lam := by
    have ha : 0 < gaussianModeA s l + β := add_pos (by unfold gaussianModeA; positivity) hb
    unfold lam gaussianModeLambda
    positivity
  obtain ⟨hn, he⟩ := gaussian_mode_normalized_eigen s l I0 hs hl hI.le
  refine ⟨hp,hn,he,?_,?_,gaussian_mode_lambda_fraction s l I0 hs hl hI⟩
  · filter_upwards [Lp.coeFn_smul ((‖ψ‖⁻¹:ℝ):ℂ) ψ,
      (gaussian_mode_memLp β hb).coeFn_toLp] with x hx hψ
    change ψn x = _
    rw [show ψn x = ((‖ψ‖⁻¹:ℝ):ℂ) * ψ x from hx]
    rw [show ψ x = gaussianModeFun β x from hψ,gaussianModeFun,Complex.ofReal_mul]
  · intro u hu z hz
    obtain ⟨hi,hr⟩ := gaussian_eigenvalue_real_nonnegative s l I0 hs hI.le u hu z hz
    have hZR : z = (z.re:ℂ) := Complex.ext (by simp) (by simpa using hi)
    exact ⟨hi,hr,gaussian_covariance_maximal_mode s l I0 hs hl hI u hu z.re hr (by rw [← hZR]; exact hz)⟩


/-- Math Workspace anchor: h-542bfb470a4a857e。实际可和谱份额归一化。 -/
theorem normalized_spectral_share {ι : Type*} (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hs : Summable w) (hq : Summable (fun i => w i^2)) (hT : 0 < ∑' i, w i) :
    let T := ∑' i, w i
    let p : ι → ℝ := fun i => w i/T
    (∀ i, 0 ≤ p i) ∧ Summable p ∧ (∑' i, p i) = 1 ∧ Summable (fun i => p i^2) ∧
    (∑' i, p i^2) = (∑' i, w i^2)/T^2 ∧
    T^2/(∑' i, w i^2) = 1/(∑' i, p i^2) := by
  dsimp only
  let T := ∑' i, w i
  change (∀ i, 0 ≤ w i/T) ∧ Summable (fun i => w i/T) ∧ (∑' i, w i/T)=1 ∧
    Summable (fun i => (w i/T)^2) ∧
    (∑' i, (w i/T)^2) = (∑' i, w i^2)/T^2 ∧
    T^2/(∑' i, w i^2) = 1/(∑' i, (w i/T)^2)
  have h1 (i:ι) : w i/T = T⁻¹*w i := by ring
  have h2 (i:ι) : (w i/T)^2 = T⁻¹^2 * w i^2 := by ring
  have hS : Summable (fun i => w i/T) := by simp_rw [h1]; exact hs.mul_left _
  have hQ : Summable (fun i => (w i/T)^2) := by simp_rw [h2]; exact hq.mul_left _
  have hqsum : (∑' i, (w i/T)^2) = (∑' i, w i^2)/T^2 := by
    simp_rw [h2]
    rw [hq.tsum_mul_left]
    ring
  refine ⟨fun i => div_nonneg (hn i) hT.le, hS, ?_, hQ, hqsum, ?_⟩
  · simp_rw [h1]
    rw [hs.tsum_mul_left]
    change T⁻¹*T = 1
    exact inv_mul_cancel₀ hT.ne'
  · rw [hqsum, one_div_div]

/-- Math Workspace anchor: h-542bfb470a4a857e。有限等份谱和及有效模态数。 -/
theorem equal_share_effective (n : ℕ) (hn : 0 < n) :
    (∑ _i : Fin n, ((1:ℝ)/(n:ℝ))^2) = 1/(n:ℝ) ∧
      1/(∑ _i : Fin n, ((1:ℝ)/(n:ℝ))^2) = n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : (∑ _i : Fin n, ((1:ℝ)/(n:ℝ))^2) = 1/(n:ℝ) := by
    simp [nsmul_eq_mul]
    field_simp
  exact ⟨h, by rw [h, one_div_one_div]⟩

/-- Math Workspace anchor: h-04a2c572aad6d705。给定尺度的三种数学量。 -/
theorem gaussian_mode_special_case (s I0 : ℝ) (hs : 0 < s) (hI : 0 < I0) :
    gaussianCoherenceD s (2*s) = Real.sqrt 2 ∧
      gaussianModeLambda s (2*s) I0 / gaussianCoherenceTrace s I0 = 2/(1+Real.sqrt 2) ∧
      gaussianModeBeta s (2*s) = Real.sqrt 2/(4*s^2) := by
  have hD : gaussianCoherenceD s (2*s) = Real.sqrt 2 := by
    unfold gaussianCoherenceD; congr 1; field_simp [hs.ne']; ring
  exact ⟨hD, by rw [gaussian_mode_lambda_fraction s (2*s) I0 hs (by positivity) hI,hD],
    by rw [gaussianModeBeta,hD]⟩

/-- Math Workspace anchor: h-36ccdf3d4863d74f。真实可和谱份额最大项存在及两界。 -/
theorem spectral_share_max_bounds {ι : Type*} (p : ι → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hs : Summable p) (hT : (∑' i, p i) = 1) :
    ∃ k : ι, (∀ i, p i ≤ p k) ∧ Summable (fun i => p i^2) ∧
      (∑' i, p i^2) ≤ p k ∧ p k ≤ Real.sqrt (∑' i, p i^2) := by
  have hpos : ∃ i, 0 < p i := by
    by_contra! h
    have hz (i:ι) : p i = 0 := le_antisymm (h i) (hn i)
    simp [hz] at hT
  obtain ⟨i,hi⟩ := hpos
  obtain ⟨k,_,_,hmax⟩ := maximal_positive_outside p hs ∅ (by simp : i ∉ ∅) hi
  have hmax' (j:ι) := hmax j (by simp)
  have hp1 (i:ι) : p i ≤ 1 := by rw [← hT]; exact hs.le_tsum i (fun j _ => hn j)
  have hSq : Summable (fun i => p i^2) :=
    hs.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by nlinarith [mul_nonneg (hn i) (sub_nonneg.mpr (hp1 i))])
  refine ⟨k,hmax',hSq,?_,?_⟩
  · calc
      _ ≤ ∑' i, p k * p i := by
        apply hSq.tsum_le_tsum _ (hs.mul_left _)
        intro i
        nlinarith [mul_nonneg (hn i) (sub_nonneg.mpr (hmax' i))]
      _ = _ := by rw [hs.tsum_mul_left,hT,mul_one]
  · exact Real.le_sqrt_of_sq_le (hSq.le_tsum k (fun j _ => sq_nonneg (p j)))

/-- Math Workspace anchor: h-36ccdf3d4863d74f。高斯谱份额的代数两界和同时等号条件。 -/
theorem gaussian_share_bounds_analytic (D : ℝ) (hD : 1 ≤ D) :
    1/D ≤ 2/(1+D) ∧ 2/(1+D) ≤ Real.sqrt (1/D) ∧
      ((1/D = 2/(1+D) ∧ 2/(1+D) = Real.sqrt (1/D)) ↔ D = 1) := by
  have hp : 0 < D := by linarith
  have hden : 0 < 1+D := by positivity
  refine ⟨(div_le_div_iff₀ hp hden).2 (by linarith),?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hden _) hp).2
    nlinarith [sq_nonneg (D-1)]
  · constructor
    · rintro ⟨h,_⟩
      field_simp [hp.ne',hden.ne'] at h
      linarith
    · rintro rfl
      norm_num

/-- Math Workspace anchor: h-36ccdf3d4863d74f。真实高斯最大谱份额两界。 -/
theorem gaussian_share_bounds_source (s l I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (hI : 0 < I0) :
    1/gaussianCoherenceD s l ≤ gaussianModeLambda s l I0/gaussianCoherenceTrace s I0 ∧
      gaussianModeLambda s l I0/gaussianCoherenceTrace s I0 ≤ Real.sqrt (1/gaussianCoherenceD s l) ∧
      1 < gaussianCoherenceD s l := by
  have hD : 1 < gaussianCoherenceD s l := by
    unfold gaussianCoherenceD
    rw [← Real.sqrt_one]
    apply Real.sqrt_lt_sqrt (by norm_num)
    have h : 0 < 4*s^2/l^2 := by positivity
    linarith
  have h := gaussian_share_bounds_analytic _ hD.le
  rw [gaussian_mode_lambda_fraction s l I0 hs hl hI]
  exact ⟨h.1,h.2.1,hD⟩


/-- Math Workspace anchor: h-04a2c572aad6d705。实际份额无量纲与指数系数平方反比尺度律。 -/
theorem gaussian_mode_scale_laws (s l I0 c : ℝ) (hs : 0 < s) (hl : 0 < l)
    (hI : 0 < I0) (hc : 0 < c) :
    gaussianCoherenceD (c*s) (c*l) = gaussianCoherenceD s l ∧
      gaussianModeLambda (c*s) (c*l) I0 / gaussianCoherenceTrace (c*s) I0 =
        gaussianModeLambda s l I0 / gaussianCoherenceTrace s I0 ∧
      gaussianModeBeta (c*s) (c*l) = gaussianModeBeta s l / c^2 := by
  have hD : gaussianCoherenceD (c*s) (c*l) = gaussianCoherenceD s l := by
    unfold gaussianCoherenceD
    congr 1
    field_simp [hc.ne',hl.ne']
  refine ⟨hD,?_,?_⟩
  · rw [gaussian_mode_lambda_fraction (c*s) (c*l) I0 (by positivity) (by positivity) hI,
      gaussian_mode_lambda_fraction s l I0 hs hl hI,hD]
  · rw [gaussianModeBeta,hD,gaussianModeBeta]
    ring

end MathLibrary.OpticalCoherence
