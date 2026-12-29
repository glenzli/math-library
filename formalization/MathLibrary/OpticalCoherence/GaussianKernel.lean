import MathLibrary.OpticalCoherence.CovarianceSpectrum
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Filter InnerProductSpace ProbabilityTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def gaussianCoherenceVariance (l : ℝ) : NNReal := ⟨1/l^2, by positivity⟩
def gaussianCoherenceMeasure (l : ℝ) : Measure ℝ :=
  gaussianReal 0 (gaussianCoherenceVariance l)

instance gaussianCoherenceProbability (l : ℝ) : IsProbabilityMeasure (gaussianCoherenceMeasure l) :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (gaussianCoherenceVariance l)))

def gaussianCoherenceField (s I0 : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt I0 * Real.exp (-(p.2^2)/(4*s^2)) : ℝ) * phase (p.1*p.2)

def gaussianCoherenceKernel (s l I0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  I0 * Real.exp (-(p.1^2+p.2^2)/(4*s^2)) * Real.exp (-(p.1-p.2)^2/(2*l^2))

def gaussianCoherenceIntensity (s I0 x : ℝ) : ℝ :=
  I0 * Real.exp (-x^2/(2*s^2))

/-- Math Workspace anchor: h-3071bc281282890d。实际高斯概率测度的均值及方差。 -/
theorem gaussian_coherence_measure_moments (l : ℝ) :
    (∫ t, t ∂gaussianCoherenceMeasure l) = 0 ∧
      Var[id; gaussianCoherenceMeasure l] = 1/l^2 := by
  exact ⟨integral_id_gaussianReal, variance_id_gaussianReal⟩

theorem gaussian_coherence_charfun (l z : ℝ) :
    (∫ t, phase (t*z) ∂gaussianCoherenceMeasure l) =
      (Real.exp (-z^2/(2*l^2)) : ℝ) := by
  have h := charFun_gaussianReal (μ:=0) (v:=gaussianCoherenceVariance l) z
  rw [charFun_apply_real] at h
  have h1 : (∫ t, phase (t*z) ∂gaussianCoherenceMeasure l) =
      Complex.exp ((z:ℂ) * 0 * Complex.I - ((gaussianCoherenceVariance l:NNReal):ℂ) * (z:ℂ)^2 / 2) := by
    simpa [gaussianCoherenceMeasure,phase,Complex.ofReal_mul,mul_comm] using h
  rw [h1, Complex.ofReal_exp]
  congr 1
  change ↑z * (0:ℂ) * Complex.I - ((1/l^2 : ℝ) : ℂ) * (z:ℂ)^2 / 2 =
    ((-z^2/(2*l^2):ℝ):ℂ)
  push_cast
  ring

theorem gaussian_coherence_field_measurable (s I0 : ℝ) :
    Measurable (gaussianCoherenceField s I0) := by
  unfold gaussianCoherenceField phase
  fun_prop

theorem gaussian_coherence_field_norm_sq (s I0 : ℝ) (hI : 0 ≤ I0) (p : ℝ × ℝ) :
    ‖gaussianCoherenceField s I0 p‖ ^ 2 = gaussianCoherenceIntensity s I0 p.2 := by
  unfold gaussianCoherenceField gaussianCoherenceIntensity
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_pow, Real.sq_sqrt hI, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem gaussian_coherence_intensity_integrable (s I0 : ℝ) (hs : 0 < s) :
    Integrable (gaussianCoherenceIntensity s I0) volume := by
  have h := (integrable_exp_neg_mul_sq (b:=1/(2*s^2)) (by positivity)).const_mul I0
  convert h using 1
  funext x
  unfold gaussianCoherenceIntensity
  congr 2
  ring

/-- Math Workspace anchor: h-3071bc281282890d。真实联合可测高斯场的平方可积性。 -/
theorem gaussian_coherence_field_memLp (s l I0 : ℝ) (hs : 0 < s) (hI : 0 ≤ I0) :
    MemLp (gaussianCoherenceField s I0) 2 ((gaussianCoherenceMeasure l).prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm (gaussian_coherence_field_measurable s I0).aestronglyMeasurable).2
  simpa only [gaussian_coherence_field_norm_sq s I0 hI] using
    (gaussian_coherence_intensity_integrable s I0 hs).comp_snd (gaussianCoherenceMeasure l)

theorem gaussian_coherence_intensity_exact (s l I0 x : ℝ) (hI : 0 ≤ I0) :
    pointIntensity (gaussianCoherenceMeasure l) (gaussianCoherenceField s I0) x =
      gaussianCoherenceIntensity s I0 x := by
  unfold pointIntensity
  simp [gaussian_coherence_field_norm_sq s I0 hI]

/-- Math Workspace anchor: h-3071bc281282890d。实际高斯随机场的原始二阶相干核。 -/
theorem gaussian_coherence_kernel_exact (s l I0 : ℝ) (hI : 0 ≤ I0) (p : ℝ × ℝ) :
    continuousKernel (gaussianCoherenceMeasure l) (gaussianCoherenceField s I0) p =
      (gaussianCoherenceKernel s l I0 p : ℂ) := by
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
          (∫ t, phase (t*(p.1-p.2)) ∂gaussianCoherenceMeasure l) :=
        integral_const_mul _ _
    _ = _ := by
      rw [gaussian_coherence_charfun, gaussianCoherenceKernel]
      push_cast
      ring

theorem gaussian_coherence_kernel_diag (s l I0 x : ℝ) :
    gaussianCoherenceKernel s l I0 (x,x) = gaussianCoherenceIntensity s I0 x := by
  unfold gaussianCoherenceKernel gaussianCoherenceIntensity
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  congr 2
  ring

theorem gaussian_coherence_kernel_positive (s l I0 : ℝ) (hI : 0 < I0) (p : ℝ × ℝ) :
    0 < gaussianCoherenceKernel s l I0 p := by
  unfold gaussianCoherenceKernel
  positivity

/-- Math Workspace anchor: h-3071bc281282890d。真实连续高斯核与正紧协方差算子。 -/
theorem gaussian_coherence_source (s l I0 : ℝ) (hs : 0 < s) (_hl : 0 < l) (hI : 0 < I0) :
    let F := gaussianCoherenceField s I0
    let μ := gaussianCoherenceMeasure l
    let K := covariance μ (sectionField (volume : Measure ℝ) F)
    Measurable F ∧ MemLp F 2 (μ.prod volume) ∧
    (∫ t, t ∂μ) = 0 ∧ Var[id; μ] = 1/l^2 ∧
    (∀ p, continuousKernel μ F p = (gaussianCoherenceKernel s l I0 p : ℂ)) ∧
    (∀ x, pointIntensity μ F x = gaussianCoherenceIntensity s I0 x ∧
      gaussianCoherenceKernel s l I0 (x,x) = gaussianCoherenceIntensity s I0 x) ∧
    K.IsPositive ∧ IsSelfAdjoint K ∧ IsCompactOperator K := by
  dsimp only
  have hm := gaussian_coherence_field_measurable s I0
  have hL := gaussian_coherence_field_memLp s l I0 hs hI.le
  have hC := continuous_covariance_kernel hm hL
  dsimp only at hC
  obtain ⟨h0, hv⟩ := gaussian_coherence_measure_moments l
  exact ⟨hm,hL,h0,hv,gaussian_coherence_kernel_exact s l I0 hI.le,
    fun x => ⟨gaussian_coherence_intensity_exact s l I0 x hI.le,gaussian_coherence_kernel_diag s l I0 x⟩,
    hC.1,hC.2.1,hC.2.2.1⟩


def gaussianNormalizedKernel (s l I0 : ℝ) (x y : ℝ) : ℝ :=
  gaussianCoherenceKernel s l I0 (x,y) /
    Real.sqrt (gaussianCoherenceIntensity s I0 x * gaussianCoherenceIntensity s I0 y)

theorem gaussian_normalization_denominator (s I0 x y : ℝ) (hI : 0 < I0) :
    Real.sqrt (gaussianCoherenceIntensity s I0 x * gaussianCoherenceIntensity s I0 y) =
      I0 * Real.exp (-(x^2+y^2)/(4*s^2)) := by
  unfold gaussianCoherenceIntensity
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, ← Real.exp_nat_mul]
  have h : Real.exp (-x^2/(2*s^2)) * Real.exp (-y^2/(2*s^2)) =
      Real.exp ((2:ℝ)*(-(x^2+y^2)/(4*s^2))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show I0 * Real.exp (-x^2/(2*s^2)) * (I0 * Real.exp (-y^2/(2*s^2))) =
    I0^2 * (Real.exp (-x^2/(2*s^2)) * Real.exp (-y^2/(2*s^2))) by ring, h]
  norm_num

/-- Math Workspace anchor: h-5eb14144772ca415。真实归一化连续核。 -/
theorem gaussian_normalized_kernel (s l I0 x y : ℝ) (hI : 0 < I0) :
    gaussianNormalizedKernel s l I0 x y = Real.exp (-(x-y)^2/(2*l^2)) := by
  unfold gaussianNormalizedKernel gaussianCoherenceKernel
  rw [gaussian_normalization_denominator s I0 x y hI]
  have hp : 0 < I0 * Real.exp (-(x^2+y^2)/(4*s^2)) := by positivity
  field_simp

/-- Math Workspace anchor: h-5eb14144772ca415。半模值的精确位置间距。 -/
theorem gaussian_normalized_half (s l I0 x y : ℝ) (hl : 0 < l) (hI : 0 < I0) :
    |gaussianNormalizedKernel s l I0 x y| = 1/2 ↔
      |x-y| = l * Real.sqrt (2*Real.log 2) := by
  rw [gaussian_normalized_kernel s l I0 x y hI, abs_of_pos (Real.exp_pos _)]
  have hlog : 0 ≤ 2*Real.log 2 := by positivity
  have hf : (1/2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  rw [hf, Real.exp_eq_exp]
  constructor
  · intro h
    have hsq : (x-y)^2 = l^2 * (2*Real.log 2) := by
      field_simp [hl.ne'] at h
      linarith
    calc
      |x-y| = Real.sqrt ((x-y)^2) := by rw [← sq_abs, Real.sqrt_sq (abs_nonneg _)]
      _ = _ := by rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]
  · intro h
    have hsq : (x-y)^2 = l^2 * (2*Real.log 2) := by
      have hh := congrArg (fun z : ℝ => z^2) h
      simpa only [sq_abs,mul_pow,Real.sq_sqrt hlog] using hh
    rw [hsq]
    field_simp [hl.ne']

theorem gaussian_normalized_same_difference (s l I0 x y x' y' : ℝ) (hI : 0 < I0)
    (h : |x-y| = |x'-y'|) :
    gaussianNormalizedKernel s l I0 x y = gaussianNormalizedKernel s l I0 x' y' := by
  rw [gaussian_normalized_kernel s l I0 x y hI, gaussian_normalized_kernel s l I0 x' y' hI]
  have hh := congrArg (fun z:ℝ => z^2) h
  simp only [sq_abs] at hh
  rw [hh]

/-- Math Workspace anchor: h-5eb14144772ca415。同间距且远离中心的绝对核值下降。 -/
theorem gaussian_absolute_strict_decrease (s l I0 x y x' y' : ℝ) (hs : 0 < s) (hI : 0 < I0)
    (hx : |x| < |x'|) (hy : |y| < |y'|) (hd : |x-y| = |x'-y'|) :
    gaussianCoherenceIntensity s I0 x' < gaussianCoherenceIntensity s I0 x ∧
      gaussianCoherenceIntensity s I0 y' < gaussianCoherenceIntensity s I0 y ∧
      |gaussianCoherenceKernel s l I0 (x',y')| < |gaussianCoherenceKernel s l I0 (x,y)| := by
  have hxx : x^2 < x'^2 := by
    rw [← sq_abs x,← sq_abs x']
    exact pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
  have hyy : y^2 < y'^2 := by
    rw [← sq_abs y,← sq_abs y']
    exact pow_lt_pow_left₀ hy (abs_nonneg _) (by norm_num)
  have hh := congrArg (fun z:ℝ => z^2) hd
  simp only [sq_abs] at hh
  have hi (a b : ℝ) (hab : a^2 < b^2) :
      gaussianCoherenceIntensity s I0 b < gaussianCoherenceIntensity s I0 a := by
    unfold gaussianCoherenceIntensity
    apply mul_lt_mul_of_pos_left _ hI
    rw [Real.exp_lt_exp]
    exact div_lt_div_of_pos_right (neg_lt_neg hab) (by positivity)
  refine ⟨hi x x' hxx, hi y y' hyy,?_⟩
  rw [abs_of_pos (gaussian_coherence_kernel_positive s l I0 hI (x',y')),
    abs_of_pos (gaussian_coherence_kernel_positive s l I0 hI (x,y))]
  unfold gaussianCoherenceKernel
  rw [← hh]
  apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
  apply mul_lt_mul_of_pos_left _ hI
  rw [Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (neg_lt_neg (add_lt_add hxx hyy)) (by positivity)

end MathLibrary.OpticalCoherence
