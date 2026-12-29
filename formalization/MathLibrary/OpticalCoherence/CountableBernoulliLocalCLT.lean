import MathLibrary.OpticalCoherence.CountableBernoulliCLT
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
def bernoulliIntegerMass {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ) (m:ℤ) : ℝ :=
    μ.real {ω|(bernoulliSpectralTotalNat X ω:ℤ)=m}

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
def centeredFourierPhase (x t:ℝ) : ℂ := Complex.exp ((-(x*t):ℝ)*Complex.I)

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem centered_fourier_phase_norm (x t:ℝ) : ‖centeredFourierPhase x t‖=1 := by
  unfold centeredFourierPhase
  rw [Complex.norm_exp]
  simp

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem integer_exponential_period_integral (n:ℤ) :
    (∫ s in -Real.pi..Real.pi,Complex.exp ((n:ℂ)*Complex.I*(s:ℂ))) =
      if n=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hn:n=0
  · simp [hn,intervalIntegral.integral_const]
    change ((Real.pi+Real.pi:ℝ):ℂ)*1=_
    push_cast
    ring_nf
  · rw [if_neg hn,integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero)]
    have he:((n:ℂ)*Complex.I)*(Real.pi:ℂ)-((n:ℂ)*Complex.I)*((-Real.pi:ℝ):ℂ)=
        (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by push_cast;ring_nf
    have hp:=Complex.exp_int_mul_two_pi_mul_I n
    rw [←he,Complex.exp_sub] at hp
    have heq:= (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hp
    rw [heq,sub_self,zero_div]
    norm_num

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_spectral_masses_hasSum_one (hp:Summable p) :
    HasSum (bernoulliSpectralMass μ X) 1 := by
  have hs:=bernoulli_spectral_pgf_hasSum h hp (1:ℂ)
  simp only [one_pow,mul_one,bernoulliSpectralPGF,integral_const,probReal_univ,one_smul] at hs
  exact Complex.hasSum_ofReal.mp (by simpa using hs)

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_integer_mass_nat (hp:Summable p) (n:ℕ) :
    bernoulliIntegerMass μ X (n:ℤ)=bernoulliSpectralMass μ X n := by
  rw [bernoulli_spectral_mass_actual h hp]
  unfold bernoulliIntegerMass
  congr 1
  ext ω
  simp

omit h [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_integer_mass_negative (m:ℤ) (hm:m<0) :
    bernoulliIntegerMass μ X m=0 := by
  unfold bernoulliIntegerMass
  have he:{ω|(bernoulliSpectralTotalNat X ω:ℤ)=m}=∅:=by
    ext ω
    simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
    omega
  rw [he,measureReal_empty]

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_centered_fourier_series (hp:Summable p) (m:ℤ) (s:ℝ) :
    HasSum (fun n:ℕ=>(bernoulliSpectralMass μ X n:ℂ)*
      Complex.exp (((n:ℤ)-m:ℤ)*Complex.I*(s:ℂ))) 
      (centeredFourierPhase ((m:ℝ)-(∑' j,p j)) s*bernoulliCenteredCharacteristic μ X p s) := by
  have hs:=bernoulli_spectral_pgf_hasSum h hp (Complex.exp ((s:ℂ)*Complex.I))
  have ha:=hs.mul_left (Complex.exp ((-(s*(m:ℝ)):ℝ)*Complex.I))
  rw [bernoulli_centered_char_eq_pgf]
  have hphase:centeredFourierPhase ((m:ℝ)-(∑' j,p j)) s *
      (Complex.exp ((-(s*(∑' j,p j)):ℝ)*Complex.I)*
        bernoulliSpectralPGF μ X (Complex.exp ((s:ℂ)*Complex.I)))=
      Complex.exp ((-(s*(m:ℝ)):ℝ)*Complex.I)*
        bernoulliSpectralPGF μ X (Complex.exp ((s:ℂ)*Complex.I)):=by
    unfold centeredFourierPhase
    rw [←mul_assoc,←Complex.exp_add]
    congr 2
    push_cast
    ring_nf
  rw [hphase]
  convert ha using 1
  funext n
  rw [←Complex.exp_nat_mul]
  push_cast
  rw [←mul_left_comm,←Complex.exp_add]
  congr 1
  ring_nf

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_integer_fourier_inversion (hp:Summable p) (m:ℤ) :
    (∫ s in -Real.pi..Real.pi,
       centeredFourierPhase ((m:ℝ)-(∑' j,p j)) s*bernoulliCenteredCharacteristic μ X p s)=
      ((2*Real.pi*bernoulliIntegerMass μ X m:ℝ):ℂ) := by
  let F:ℕ→ℝ→ℂ:=fun n s=>(bernoulliSpectralMass μ X n:ℂ)*Complex.exp (((n:ℤ)-m:ℤ)*Complex.I*(s:ℂ))
  let ν:=volume.restrict (Ioc (-Real.pi) Real.pi)
  have hf:∀ n,Integrable (F n) ν:=by
    intro n
    exact (show Continuous (F n) by unfold F;fun_prop).integrableOn_Ioc
  have hnorm(n:ℕ)(s:ℝ):‖F n s‖=bernoulliSpectralMass μ X n:=by
    unfold F
    rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg (bernoulli_spectral_mass_nonneg (μ:=μ) (X:=X) n)]
    simp [Complex.mul_re,Complex.mul_im]
  have hs:Summable (fun n=>∫ s,‖F n s‖ ∂ν):=by
    simp_rw [hnorm,integral_const]
    exact (bernoulli_spectral_masses_hasSum_one h hp).summable.mul_left _
  have hsum:=integral_tsum_of_summable_integral_norm hf hs
  have hseries(s:ℝ):(∑' n,F n s)=centeredFourierPhase ((m:ℝ)-(∑' j,p j)) s*
      bernoulliCenteredCharacteristic μ X p s:=(bernoulli_centered_fourier_series h hp m s).tsum_eq
  simp_rw [hseries] at hsum
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),←hsum]
  have hterm(n:ℕ):(∫ s,F n s ∂ν)=
      if (n:ℤ)=m then ((2*Real.pi*bernoulliSpectralMass μ X n:ℝ):ℂ) else 0 := by
    change (∫ s:ℝ, (bernoulliSpectralMass μ X n:ℂ)*Complex.exp (((n:ℤ)-m:ℤ)*Complex.I*(s:ℂ)) ∂ν)=_
    calc
      _ = (bernoulliSpectralMass μ X n:ℂ)*(∫ s:ℝ,Complex.exp (((n:ℤ)-m:ℤ)*Complex.I*(s:ℂ)) ∂ν) :=
        integral_const_mul _ _
      _ = _ :=by
        unfold ν
        rw [←intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integer_exponential_period_integral]
        by_cases hn:(n:ℤ)=m
        · rw [if_pos (sub_eq_zero.mpr hn),if_pos hn]
          push_cast
          ring_nf
        · rw [if_neg (sub_ne_zero.mpr hn),if_neg hn]
          norm_num

  simp_rw [hterm]
  by_cases hm:0≤m
  · have hcast:(m.toNat:ℤ)=m:=Int.toNat_of_nonneg hm
    rw [tsum_eq_single m.toNat]
    · rw [if_pos hcast,←bernoulli_integer_mass_nat h hp m.toNat,hcast]
    · intro n hn
      rw [if_neg (by omega)]
  · have hz:∀ n:ℕ,((n:ℤ)=m)→False:=by intro n hn;omega
    simp only [if_neg (hz _),tsum_zero]
    rw [bernoulli_integer_mass_negative m (lt_of_not_ge hm)]
    simp
end Actual

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
def bernoulliCutoffChar {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (t:ℝ) : ℂ :=
  let d:=Real.sqrt (∑' j,bernoulliSpectralVariance p j)
  (Ioc (-Real.pi*d) (Real.pi*d)).indicator (fun t=>bernoulliCenteredCharacteristic μ X p (t/d)) t

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
def gaussianFourierFactor (t:ℝ) : ℂ := (Real.exp (-(t^2)/2):ℂ)

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
def standardGaussianDensity (x:ℝ) : ℝ := (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(x^2)/2)

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem gaussian_fourier_factor_norm (t:ℝ) : ‖gaussianFourierFactor t‖=Real.exp (-(t^2)/2) := by
  unfold gaussianFourierFactor
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem gaussian_fourier_factor_integrable : Integrable gaussianFourierFactor := by
  unfold gaussianFourierFactor
  have he:(fun t:ℝ=>(Real.exp (-(t^2)/2):ℂ))=
      (fun t:ℝ=>(Real.exp (-(1/2)*t^2):ℂ)):=by
    funext t
    congr 2
    ring_nf
  rw [he]
  exact (integrable_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num)).ofReal

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem gaussian_fourier_density (x:ℝ) :
    (∫ t:ℝ,centeredFourierPhase x t*gaussianFourierFactor t)=
      ((2*Real.pi*standardGaussianDensity x:ℝ):ℂ) := by
  have hb:(0:ℝ)<((1/2:ℂ).re):=by norm_num
  have he:=fourierIntegral_gaussian hb (-(x:ℂ))
  have hEq:(fun t:ℝ=>centeredFourierPhase x t*gaussianFourierFactor t)=
      (fun t:ℝ=>Complex.exp (Complex.I * (-(x:ℂ)) * (t:ℂ))*Complex.exp (-(1/2:ℂ)*(t:ℂ)^2)):=by
    funext t
    unfold centeredFourierPhase gaussianFourierFactor
    rw [Complex.ofReal_exp]
    congr 2 <;> push_cast <;> ring_nf
  rw [hEq,he]
  have ha:((Real.pi:ℂ)/(1/2:ℂ))^(1/2:ℂ)=(Real.sqrt (2*Real.pi):ℂ):=by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity),show (Real.pi:ℂ)/(1/2:ℂ)=(2:ℂ)*Real.pi by ring_nf]
    push_cast
    norm_num
  rw [ha]
  have hx:-(-(x:ℂ))^2/(4*(1/2:ℂ))=((-(x^2)/2:ℝ):ℂ):=by push_cast;ring_nf
  rw [hx,←Complex.ofReal_exp,←Complex.ofReal_mul]
  congr 1
  unfold standardGaussianDensity
  have hp:Real.sqrt (2*Real.pi)≠0:=ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hs:=Real.sq_sqrt (show 0≤2*Real.pi by positivity)
  field_simp
  linarith

section Actual2
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_cutoff_char_measurable (hp:Summable p) :
    Measurable (bernoulliCutoffChar μ X p) := by
  unfold bernoulliCutoffChar
  dsimp only
  simp_rw [←bernoulli_normalized_char h hp]
  haveI:IsProbabilityMeasure (μ.map (bernoulliNormalizedCount X p)):=
    μ.isProbabilityMeasure_map (bernoulli_normalized_count_aemeasurable h hp)
  exact (continuous_charFun (μ:=μ.map (bernoulliNormalizedCount X p))).measurable.indicator measurableSet_Ioc

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_cutoff_char_bound (hp:Summable p) (t:ℝ) :
    ‖bernoulliCutoffChar μ X p t‖≤Real.exp (-(2/Real.pi^2)*t^2) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  have hD:0≤D:=tsum_nonneg (bernoulli_spectral_variance_nonneg h)
  have hd:0≤d:=Real.sqrt_nonneg _
  unfold bernoulliCutoffChar
  change ‖(Ioc (-Real.pi*d) (Real.pi*d)).indicator _ t‖≤_
  by_cases ht:t∈Ioc (-Real.pi*d) (Real.pi*d)
  · rw [indicator_of_mem ht]
    have hdpos:0<d:=by
      rcases ht with ⟨hl,hu⟩
      by_contra! hd';have he:d=0:=le_antisymm hd' hd
      simp [he] at hl hu
      linarith
    have ht':|t/d|≤Real.pi:=by
      rw [abs_div,abs_of_pos hdpos,div_le_iff₀ hdpos,abs_le]
      exact ⟨by linarith [ht.1],ht.2⟩
    have hb:=bernoulli_centered_char_period_bound h hp (t/d) ht'
    change ‖bernoulliCenteredCharacteristic μ X p (t/d)‖≤_
    apply hb.trans_eq
    congr 1
    change -2*D*(t/d)^2/Real.pi^2=_
    have hs:d^2=D:=Real.sq_sqrt hD
    field_simp
    rw [hs]
    ring_nf
  · rw [indicator_of_notMem ht,norm_zero]
    exact Real.exp_nonneg _
/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_cutoff_char_integrable (hp:Summable p) :
    Integrable (bernoulliCutoffChar μ X p) := by
  have hB:=integrable_exp_neg_mul_sq (show 0<(2/Real.pi^2:ℝ) by positivity)
  exact hB.mono' (bernoulli_cutoff_char_measurable h hp).aestronglyMeasurable
    (Eventually.of_forall (bernoulli_cutoff_char_bound h hp))

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_cutoff_fourier_inversion (hp:Summable p) (m:ℤ)
    (hD:0<(∑' j,bernoulliSpectralVariance p j)) :
    (∫ t:ℝ,centeredFourierPhase (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j)) t*
      bernoulliCutoffChar μ X p t)=
        ((2*Real.pi*Real.sqrt (∑' j,bernoulliSpectralVariance p j)*bernoulliIntegerMass μ X m:ℝ):ℂ) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let x:ℝ:=(m:ℝ)-(∑' j,p j)
  let F:ℝ→ℂ:=fun s=>centeredFourierPhase x s*bernoulliCenteredCharacteristic μ X p s
  have hd:0<d:=Real.sqrt_pos.mpr hD
  have hdne:d≠0:=ne_of_gt hd
  have he: (fun t:ℝ=>centeredFourierPhase (x/d) t*bernoulliCutoffChar μ X p t)=
    (Ioc (-Real.pi*d) (Real.pi*d)).indicator (fun t=>F (t/d)):=by
    funext t
    unfold bernoulliCutoffChar
    change centeredFourierPhase (x/d) t*(Ioc (-Real.pi*d) (Real.pi*d)).indicator _ t=_
    by_cases ht:t∈Ioc (-Real.pi*d) (Real.pi*d)
    · rw [indicator_of_mem ht,indicator_of_mem ht]
      unfold F centeredFourierPhase
      congr 2
      push_cast
      ring_nf
    · rw [indicator_of_notMem ht,indicator_of_notMem ht,mul_zero]
  change (∫ t:ℝ,centeredFourierPhase (x/d) t*bernoulliCutoffChar μ X p t)=_
  rw [he,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]),
    intervalIntegral.integral_comp_div _ hdne]
  rw [show -Real.pi*d/d= -Real.pi by field_simp,show Real.pi*d/d=Real.pi by field_simp]
  unfold F x
  rw [bernoulli_integer_fourier_inversion h hp m]
  change (d:ℂ)*((2*Real.pi*bernoulliIntegerMass μ X m:ℝ):ℂ)=_
  push_cast
  unfold d D
  ring_nf
end Actual2

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem fourier_phase_mul_integrable (x:ℝ) {f:ℝ→ℂ} (hf:Integrable f)
    (hm:Measurable f) : Integrable (fun t=>centeredFourierPhase x t*f t) := by
  apply hf.norm.mono' ((show Continuous (centeredFourierPhase x) by unfold centeredFourierPhase;fun_prop).measurable.mul hm).aestronglyMeasurable
  exact Eventually.of_forall fun t=>by rw [norm_mul,centered_fourier_phase_norm,one_mul]

section Actual3
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_local_clt_uniform_error (hp:Summable p) (m:ℤ)
    (hD:0<(∑' j,bernoulliSpectralVariance p j)) :
    |Real.sqrt (∑' j,bernoulliSpectralVariance p j)*bernoulliIntegerMass μ X m-
      standardGaussianDensity (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j))|
       ≤(∫ t:ℝ,‖bernoulliCutoffChar μ X p t-gaussianFourierFactor t‖)/(2*Real.pi) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let x:=((m:ℝ)-(∑' j,p j))/d
  let F:=bernoulliCutoffChar μ X p
  let G:=gaussianFourierFactor
  have hF:=bernoulli_cutoff_char_integrable h hp
  have hG:=gaussian_fourier_factor_integrable
  have hiF:=fourier_phase_mul_integrable x hF (bernoulli_cutoff_char_measurable h hp)
  have hiG:=fourier_phase_mul_integrable x hG (show Continuous G by unfold G gaussianFourierFactor;fun_prop).measurable
  have hb:=norm_integral_le_integral_norm (μ:=volume) (fun t:ℝ=>centeredFourierPhase x t*(F t-G t))
  simp_rw [norm_mul,centered_fourier_phase_norm,one_mul,mul_sub] at hb
  rw [integral_sub hiF hiG] at hb
  unfold F G x d D at hb
  rw [bernoulli_cutoff_fourier_inversion h hp m hD,gaussian_fourier_density] at hb
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  have he:2*Real.pi*Real.sqrt (∑' j,bernoulliSpectralVariance p j)*bernoulliIntegerMass μ X m-
      2*Real.pi*standardGaussianDensity (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j))=
        (2*Real.pi)*(Real.sqrt (∑' j,bernoulliSpectralVariance p j)*bernoulliIntegerMass μ X m-
      standardGaussianDensity (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j))):=by ring_nf
  rw [he,abs_mul,abs_of_pos (show 0<2*Real.pi by positivity)] at hb
  apply (le_div_iff₀ (show (0:ℝ)<2*Real.pi by positivity)).mpr
  simpa only [mul_comm] using hb
end Actual3

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
variable (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
include h hp hD

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_cutoff_char_tendsto (t:ℝ) :
    Tendsto (fun c=>bernoulliCutoffChar (μ c) (X c) (p c) t) atTop (𝓝 (gaussianFourierFactor t)) := by
  have hc:=bernoulli_normalized_char_tendsto μ X p h hp hD t
  simp_rw [bernoulli_normalized_char (h _) (hp _) t] at hc
  change Tendsto (fun c=>bernoulliCenteredCharacteristic (μ c) (X c) (p c)
    (t/Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j))) atTop _ at hc
  unfold gaussianFourierFactor
  apply hc.congr'
  have hs:=Real.tendsto_sqrt_atTop.comp hD
  have hs':Tendsto (fun c=>Real.pi*Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr hs
  filter_upwards [hs'.eventually_ge_atTop (|t|+1)] with c hc'
  unfold bernoulliCutoffChar
  dsimp only
  rw [indicator_of_mem]
  constructor <;> linarith [neg_abs_le t,le_abs_self t]

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_cutoff_l1_tendsto :
    Tendsto (fun c=>∫ t:ℝ,‖bernoulliCutoffChar (μ c) (X c) (p c) t-gaussianFourierFactor t‖) atTop (𝓝 0) := by
  let B:ℝ→ℝ:=fun t=>Real.exp (-(2/Real.pi^2)*t^2)+Real.exp (-(t^2)/2)
  have hB:Integrable B:=by
    unfold B
    apply (integrable_exp_neg_mul_sq (show 0<(2/Real.pi^2:ℝ) by positivity)).add
    convert integrable_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num) using 1
    funext t
    congr 1
    ring_nf
  have hlim:Tendsto (fun c=>∫ t:ℝ,‖bernoulliCutoffChar (μ c) (X c) (p c) t-gaussianFourierFactor t‖) atTop
    (𝓝 (∫ _:ℝ,(0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun c=>((bernoulli_cutoff_char_measurable (h c) (hp c)).sub
        (show Continuous gaussianFourierFactor by unfold gaussianFourierFactor;fun_prop).measurable).norm.aestronglyMeasurable
    · apply Eventually.of_forall
      intro c
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      apply (norm_sub_le _ _).trans
      unfold B
      rw [gaussian_fourier_factor_norm]
      exact add_le_add (bernoulli_cutoff_char_bound (h c) (hp c) t) le_rfl
    · exact hB
    · apply Eventually.of_forall
      intro t
      exact tendsto_iff_norm_sub_tendsto_zero.mp (bernoulli_cutoff_char_tendsto μ X p h hp hD t)
  simpa using hlim

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_spectral_local_clt :
    Tendsto (fun c=>sSup (Set.range (fun m:ℤ=>
        |Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)*
          bernoulliIntegerMass (μ c) (X c) m-
          standardGaussianDensity (((m:ℝ)-(∑' j,p c j))/Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j))|))) atTop (𝓝 0) := by
  let E:ℝ→ℤ→ℝ:=fun c m=>
        |Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)*
          bernoulliIntegerMass (μ c) (X c) m-
          standardGaussianDensity (((m:ℝ)-(∑' j,p c j))/Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j))|
  let R:ℝ→ℝ:=fun c=>(∫ t:ℝ,‖bernoulliCutoffChar (μ c) (X c) (p c) t-gaussianFourierFactor t‖)/(2*Real.pi)
  have hR:Tendsto R atTop (𝓝 0):=by
    simpa only [R,div_eq_mul_inv,zero_mul] using
      (bernoulli_cutoff_l1_tendsto μ X p h hp hD).mul_const ((2*Real.pi)⁻¹)
  have hbound:∀ᶠ c in atTop,∀ m,E c m≤R c:=by
    filter_upwards [hD.eventually_ge_atTop 1] with c hc m
    exact bernoulli_local_clt_uniform_error (h c) (hp c) m (by linarith)
  change Tendsto (fun c=>sSup (Set.range (E c))) atTop (𝓝 0)
  apply squeeze_zero' _ _ hR
  · filter_upwards [hbound] with c hc
    have hb:BddAbove (Set.range (E c)):=⟨R c,fun z ⟨m,hm⟩=>hm ▸ hc m⟩
    exact (abs_nonneg _).trans (le_csSup hb ⟨0,rfl⟩)
  · filter_upwards [hbound] with c hc
    exact csSup_le ⟨E c 0,⟨0,rfl⟩⟩ (fun z ⟨m,hm⟩=>hm ▸ hc m)
end Family

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem standard_gaussian_density_le_height (x:ℝ) :
    standardGaussianDensity x≤(Real.sqrt (2*Real.pi))⁻¹ := by
  unfold standardGaussianDensity
  have he:Real.exp (-(x^2)/2)≤1:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  simpa using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg (2*Real.pi)))

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem nearest_integer_floor_bound (x:ℝ) : |((⌊x+1/2⌋:ℤ):ℝ)-x|≤1/2 := by
  have hh:=Int.floor_le (x+1/2)
  have hl:=Int.lt_floor_add_one (x+1/2)
  rw [abs_le]
  constructor <;> linarith

section FamilyMore
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
variable (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
include h hp hD

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_nearest_integer_scaled_mass (m:ℝ→ℤ)
    (hm:∀ᶠ c in atTop,|((m c:ℤ):ℝ)-(∑' j,p c j)|≤1/2) :
    Tendsto (fun c=>Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)*bernoulliIntegerMass (μ c) (X c) (m c))
      atTop (𝓝 ((Real.sqrt (2*Real.pi))⁻¹)) := by
  let d:ℝ→ℝ:=fun c=>Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)
  let u:ℝ→ℝ:=fun c=>((m c:ℝ)-(∑' j,p c j))/d c
  have hd:Tendsto d atTop atTop:=Real.tendsto_sqrt_atTop.comp hD
  have hi:Tendsto (fun c=>(d c)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hd
  have hu:Tendsto u atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _
      (by simpa using hi.const_mul (1/2:ℝ))
    filter_upwards [hm,hd.eventually_ge_atTop 1] with c hc hd'
    have hdp:0<d c:=by linarith
    unfold u
    rw [abs_div,abs_of_pos hdp,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (show |((m c:ℤ):ℝ)-(∑' j,p c j)|≤(2:ℝ)⁻¹ by simpa only [one_div] using hc) (inv_nonneg.mpr hdp.le)
  have hg:= (show Continuous standardGaussianDensity by unfold standardGaussianDensity;fun_prop).continuousAt.tendsto.comp hu
  have hg':Tendsto (fun c=>standardGaussianDensity (u c)) atTop (𝓝 ((Real.sqrt (2*Real.pi))⁻¹)):=by
    simpa only [Function.comp_def,standardGaussianDensity,zero_pow (by decide: (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one] using hg
  let R:ℝ→ℝ:=fun c=>(∫ t:ℝ,‖bernoulliCutoffChar (μ c) (X c) (p c) t-gaussianFourierFactor t‖)/(2*Real.pi)
  have hR:Tendsto R atTop (𝓝 0):=by
    simpa only [R,div_eq_mul_inv,zero_mul] using
      (bernoulli_cutoff_l1_tendsto μ X p h hp hD).mul_const ((2*Real.pi)⁻¹)
  have he:Tendsto (fun c=>d c*bernoulliIntegerMass (μ c) (X c) (m c)-standardGaussianDensity (u c)) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ hR
    filter_upwards [hD.eventually_ge_atTop 1] with c hc
    exact bernoulli_local_clt_uniform_error (h c) (hp c) (m c) (by linarith)
  have hf:=he.add hg'
  simpa only [sub_add_cancel,zero_add,d] using hf

/-- Math Workspace anchor: h-9bfdf64a4dc36b83。实际可数 Bernoulli 谱计数统一 Gaussian 局部中心极限。 -/
theorem bernoulli_maximum_scaled_mass :
    Tendsto (fun c=>sSup (Set.range (fun m:ℤ=>Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)*
      bernoulliIntegerMass (μ c) (X c) m))) atTop (𝓝 ((Real.sqrt (2*Real.pi))⁻¹)) := by
  let d:ℝ→ℝ:=fun c=>Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)
  let E:ℝ→ℤ→ℝ:=fun c m=>d c*bernoulliIntegerMass (μ c) (X c) m
  let m:ℝ→ℤ:=fun c=>⌊(∑' j,p c j)+1/2⌋
  let H:ℝ:=(Real.sqrt (2*Real.pi))⁻¹
  let R:ℝ→ℝ:=fun c=>(∫ t:ℝ,‖bernoulliCutoffChar (μ c) (X c) (p c) t-gaussianFourierFactor t‖)/(2*Real.pi)
  have hR:Tendsto R atTop (𝓝 0):=by
    simpa only [R,div_eq_mul_inv,zero_mul] using
      (bernoulli_cutoff_l1_tendsto μ X p h hp hD).mul_const ((2*Real.pi)⁻¹)
  have hf:Tendsto (fun c=>E c (m c)) atTop (𝓝 H):=
    bernoulli_nearest_integer_scaled_mass μ X p h hp hD m (Eventually.of_forall fun c=>nearest_integer_floor_bound (∑' j,p c j))
  have hg:Tendsto (fun c=>H+R c) atTop (𝓝 H):=by simpa only [add_zero] using hR.const_add H
  have hbound:∀ᶠ c in atTop,∀ k,E c k≤H+R c:=by
    filter_upwards [hD.eventually_ge_atTop 1] with c hc k
    have he:=bernoulli_local_clt_uniform_error (h c) (hp c) k (by linarith)
    have hle:= (abs_le.mp he).2
    have hh:=standard_gaussian_density_le_height (((k:ℝ)-(∑' j,p c j))/d c)
    change E c k-standardGaussianDensity (((k:ℝ)-(∑' j,p c j))/d c)≤R c at hle
    change standardGaussianDensity (((k:ℝ)-(∑' j,p c j))/d c)≤H at hh
    linarith
  change Tendsto (fun c=>sSup (Set.range (E c))) atTop (𝓝 H)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
  · filter_upwards [hbound] with c hc
    exact le_csSup ⟨H+R c,fun z ⟨k,hk⟩=>hk ▸ hc k⟩ ⟨m c,rfl⟩
  · filter_upwards [hbound] with c hc
    exact csSup_le ⟨E c 0,⟨0,rfl⟩⟩ (fun z ⟨k,hk⟩=>hk ▸ hc k)
end FamilyMore

end MathLibrary.OpticalCoherence
