import MathLibrary.OpticalCoherence.ComplexBernoulliCumulantRemainder

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
def hermiteThree (x:ℝ) : ℝ := x^3-3*x

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
def bernoulliEdgeworthCoefficient (p:ℕ→ℝ) : ℝ :=
    bernoulliThirdCumulant p/(6*(∑' j,bernoulliSpectralVariance p j)^(3/2:ℝ))

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
def quarterFiniteBernoulliReal (n j:ℕ) : ℝ := if j<n then 1/4 else 0

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
def quarterFiniteBernoulliProb (n j:ℕ) : I :=
  ⟨quarterFiniteBernoulliReal n j,by unfold quarterFiniteBernoulliReal;split <;> norm_num⟩

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem quarter_finite_bernoulli_summable (n:ℕ) : Summable (quarterFiniteBernoulliReal n) := by
  apply summable_of_ne_finset_zero (s:=Finset.range n)
  intro j hj
  simp [quarterFiniteBernoulliReal,Finset.mem_range.not.mp hj]

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem quarter_finite_bernoulli_family (n:ℕ) :
    IndependentBernoulliSpectrum (spectralBernoulliProduct (quarterFiniteBernoulliProb n))
      spectralBernoulliCoordinate (quarterFiniteBernoulliReal n) :=
  spectral_bernoulli_actual_family (quarterFiniteBernoulliProb n)

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem quarter_finite_bernoulli_mean_sum (n:ℕ) :
    (∑' j,quarterFiniteBernoulliReal n j)=(n:ℝ)/4 := by
  rw [tsum_eq_sum (s:=Finset.range n) (fun j hj=>by simp [quarterFiniteBernoulliReal,Finset.mem_range.not.mp hj])]
  calc
    _=∑ j∈Finset.range n,(1/4:ℝ):=Finset.sum_congr rfl (fun j hj=>if_pos (Finset.mem_range.mp hj))
    _=_:=by simp [Finset.sum_const];ring_nf

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem quarter_finite_bernoulli_variance_sum (n:ℕ) :
    (∑' j,bernoulliSpectralVariance (quarterFiniteBernoulliReal n) j)=3*(n:ℝ)/16 := by
  rw [tsum_eq_sum (s:=Finset.range n) (fun j hj=>by
    simp [bernoulliSpectralVariance,quarterFiniteBernoulliReal,Finset.mem_range.not.mp hj])]
  calc
    _=∑ j∈Finset.range n,(3/16:ℝ):=by
      apply Finset.sum_congr rfl
      intro j hj
      simp [bernoulliSpectralVariance,quarterFiniteBernoulliReal,Finset.mem_range.mp hj]
      norm_num
    _=_:=by simp [Finset.sum_const];ring_nf

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem quarter_finite_bernoulli_third_sum (n:ℕ) :
    bernoulliThirdCumulant (quarterFiniteBernoulliReal n)=3*(n:ℝ)/32 := by
  unfold bernoulliThirdCumulant
  rw [tsum_eq_sum (s:=Finset.range n) (fun j hj=>by
    simp [bernoulliSpectralVariance,quarterFiniteBernoulliReal,Finset.mem_range.not.mp hj])]
  calc
    _=∑ j∈Finset.range n,(3/32:ℝ):=by
      apply Finset.sum_congr rfl
      intro j hj
      simp [bernoulliSpectralVariance,quarterFiniteBernoulliReal,Finset.mem_range.mp hj]
      norm_num
    _=_:=by simp [Finset.sum_const];ring_nf

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem real_pow_three_halves (x:ℝ) (hx:0<x) :
    x^(3/2:ℝ)=x*Real.sqrt x := by
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx,Real.rpow_one]

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem quarter_finite_edgeworth_coefficient (n:ℕ) (hn:0<n) :
    bernoulliEdgeworthCoefficient (quarterFiniteBernoulliReal n)=1/(3*Real.sqrt (3*(n:ℝ))) := by
  unfold bernoulliEdgeworthCoefficient
  rw [quarter_finite_bernoulli_third_sum,quarter_finite_bernoulli_variance_sum]
  have hnp:(0:ℝ)<n:=by exact_mod_cast hn
  have hd:(0:ℝ)<3*(n:ℝ)/16:=by positivity
  rw [real_pow_three_halves _ hd,Real.sqrt_div (by positivity)]
  have hs:Real.sqrt (16:ℝ)=4:=by norm_num
  rw [hs]
  have hspos:0<Real.sqrt (3*(n:ℝ)):=Real.sqrt_pos.mpr (by positivity)
  field_simp
  norm_num

/-- Math Workspace anchor: h-21819d8f58310608。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem quarter_finite_source_ex353 (n:ℕ) (hn:0<n) :
    (∫ ω,bernoulliSpectralTotal spectralBernoulliCoordinate ω ∂
      spectralBernoulliProduct (quarterFiniteBernoulliProb n))=(n:ℝ)/4 ∧
    Var[bernoulliSpectralTotal spectralBernoulliCoordinate;spectralBernoulliProduct (quarterFiniteBernoulliProb n)]
      =3*(n:ℝ)/16 ∧
    (∫ ω,(bernoulliCenteredCount spectralBernoulliCoordinate (quarterFiniteBernoulliReal n) ω)^3 ∂
      spectralBernoulliProduct (quarterFiniteBernoulliProb n))=3*(n:ℝ)/32 ∧
    bernoulliEdgeworthCoefficient (quarterFiniteBernoulliReal n)=1/(3*Real.sqrt (3*(n:ℝ))) ∧
    1+bernoulliEdgeworthCoefficient (quarterFiniteBernoulliReal n)*hermiteThree 1=
      1-2/(3*Real.sqrt (3*(n:ℝ))) := by
  refine ⟨(bernoulli_spectral_total_mean (quarter_finite_bernoulli_family n) (quarter_finite_bernoulli_summable n)).trans
      (quarter_finite_bernoulli_mean_sum n),
    (bernoulli_spectral_total_variance (quarter_finite_bernoulli_family n) (quarter_finite_bernoulli_summable n)).trans
      (quarter_finite_bernoulli_variance_sum n),
    (bernoulli_actual_centered_third_moment (quarter_finite_bernoulli_family n) (quarter_finite_bernoulli_summable n)).trans
      (quarter_finite_bernoulli_third_sum n),
    quarter_finite_edgeworth_coefficient n hn,?_⟩
  rw [quarter_finite_edgeworth_coefficient n hn]
  unfold hermiteThree
  norm_num
  ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem real_gaussian_exp_first (x:ℝ) :
    HasDerivAt (fun x:ℝ=>Real.exp (-(x^2)/2)) (-x*Real.exp (-(x^2)/2)) x := by
  convert (((hasDerivAt_id x).pow 2).neg.div_const 2).exp using 1
  simp only [Pi.neg_apply,Pi.pow_apply,id_eq]
  ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem real_gaussian_exp_second (x:ℝ) :
    HasDerivAt (fun x:ℝ=>-x*Real.exp (-(x^2)/2)) ((x^2-1)*Real.exp (-(x^2)/2)) x := by
  convert (hasDerivAt_id x).neg.mul (real_gaussian_exp_first x) using 1
  simp only [Pi.neg_apply,id_eq]
  ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem real_gaussian_exp_third (x:ℝ) :
    HasDerivAt (fun x:ℝ=>(x^2-1)*Real.exp (-(x^2)/2)) ((3*x-x^3)*Real.exp (-(x^2)/2)) x := by
  convert (((hasDerivAt_id x).pow 2).sub_const 1).mul (real_gaussian_exp_first x) using 1
  simp only [id_eq,Pi.pow_apply]
  ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem standard_gaussian_density_derivative_chain (x:ℝ) :
    HasDerivAt standardGaussianDensity (-x*standardGaussianDensity x) x ∧
    HasDerivAt (fun x=>-x*standardGaussianDensity x) ((x^2-1)*standardGaussianDensity x) x ∧
    HasDerivAt (fun x=>(x^2-1)*standardGaussianDensity x) ((3*x-x^3)*standardGaussianDensity x) x := by
  let H:ℝ:=(Real.sqrt (2*Real.pi))⁻¹
  constructor
  · convert (real_gaussian_exp_first x).const_mul H using 1
    unfold standardGaussianDensity H
    ring_nf
  constructor
  · have he:(fun x=>-x*standardGaussianDensity x)=fun x=>H*(-x*Real.exp (-(x^2)/2)):=by
      funext x;unfold standardGaussianDensity H;ring_nf
    rw [he]
    convert (real_gaussian_exp_second x).const_mul H using 1
    unfold standardGaussianDensity H
    ring_nf
  · have he:(fun x=>(x^2-1)*standardGaussianDensity x)=fun x=>H*((x^2-1)*Real.exp (-(x^2)/2)):=by
      funext x;unfold standardGaussianDensity H;ring_nf
    rw [he]
    convert (real_gaussian_exp_third x).const_mul H using 1
    unfold standardGaussianDensity H
    ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem standard_gaussian_density_hermite_third (x:ℝ) :
    -iteratedDeriv 3 standardGaussianDensity x=hermiteThree x*standardGaussianDensity x := by
  have h1:deriv standardGaussianDensity=fun x=>-x*standardGaussianDensity x:=by
    funext x;exact (standard_gaussian_density_derivative_chain x).1.deriv
  have h2:deriv (fun x=>-x*standardGaussianDensity x)=fun x=>(x^2-1)*standardGaussianDensity x:=by
    funext x;exact (standard_gaussian_density_derivative_chain x).2.1.deriv
  have h3:deriv (fun x=>(x^2-1)*standardGaussianDensity x)=fun x=>(3*x-x^3)*standardGaussianDensity x:=by
    funext x;exact (standard_gaussian_density_derivative_chain x).2.2.deriv
  conv_lhs => rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,show (2:ℕ)=1+1 by decide,
    iteratedDeriv_succ,show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero,h1,h2,h3]
  unfold hermiteThree
  ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem gaussian_fourier_factor_third (x:ℝ) :
    iteratedDeriv 3 gaussianFourierFactor x=(((3*x-x^3)*Real.exp (-(x^2)/2):ℝ):ℂ) := by
  have h1:deriv gaussianFourierFactor=fun x=>((-x*Real.exp (-(x^2)/2):ℝ):ℂ):=by
    funext x;exact (real_gaussian_exp_first x).ofReal_comp.deriv
  have h2:deriv (fun x=>((-x*Real.exp (-(x^2)/2):ℝ):ℂ))=fun x=>(((x^2-1)*Real.exp (-(x^2)/2):ℝ):ℂ):=by
    funext x;exact (real_gaussian_exp_second x).ofReal_comp.deriv
  have h3:deriv (fun x=>(((x^2-1)*Real.exp (-(x^2)/2):ℝ):ℂ))=fun x=>(((3*x-x^3)*Real.exp (-(x^2)/2):ℝ):ℂ):=by
    funext x;exact (real_gaussian_exp_third x).ofReal_comp.deriv
  conv_lhs => rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,show (2:ℕ)=1+1 by decide,
    iteratedDeriv_succ,show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero,h1,h2,h3]

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem standard_gaussian_charFun : charFun (gaussianReal 0 1)=gaussianFourierFactor := by
  funext t
  unfold gaussianFourierFactor
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  norm_num
  ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem standard_gaussian_pdf_eq (x:ℝ) : gaussianPDFReal 0 1 x=standardGaussianDensity x := by
  unfold gaussianPDFReal standardGaussianDensity
  simp

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem gaussian_hermite_fourier (x:ℝ) :
    (∫ t:ℝ,centeredFourierPhase x t*((t:ℂ)*Complex.I)^3*gaussianFourierFactor t)=
      ((2*Real.pi*hermiteThree x*standardGaussianDensity x:ℝ):ℂ) := by
  let H:ℝ:=(Real.sqrt (2*Real.pi))⁻¹
  have hn:MemLp (id:ℝ→ℝ) (3:ℝ≥0∞) (gaussianReal 0 1):=by
    simpa using (memLp_id_gaussianReal (μ:=0) (v:=1) (3:ℝ≥0))
  have ht:=iteratedDeriv_charFun (μ:=gaussianReal 0 1) (n:=3) (t:=-x) hn
  rw [standard_gaussian_charFun,gaussian_fourier_factor_third] at ht
  have hl:(((3*(-x)-(-x)^3)*Real.exp (-((-x)^2)/2):ℝ):ℂ)=
    (hermiteThree x:ℂ)*gaussianFourierFactor x:=by
    unfold hermiteThree gaussianFourierFactor
    rw [neg_sq]
    push_cast
    ring_nf
  rw [hl] at ht
  have hcalc:Complex.I^3*(∫ t:ℝ,(t:ℂ)^3*Complex.exp ((-x:ℝ)*t*Complex.I) ∂gaussianReal 0 1)=
      (H:ℂ)*(∫ t:ℝ,centeredFourierPhase x t*((t:ℂ)*Complex.I)^3*gaussianFourierFactor t) := by
    calc
      _=∫ t:ℝ,Complex.I^3*((t:ℂ)^3*Complex.exp ((-x:ℝ)*t*Complex.I)) ∂gaussianReal 0 1:=
        (integral_const_mul _ _).symm
      _=∫ t:ℝ,gaussianPDFReal 0 1 t •
          (Complex.I^3*((t:ℂ)^3*Complex.exp ((-x:ℝ)*t*Complex.I))):=
        integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)
      _=∫ t:ℝ,(H:ℂ)*(centeredFourierPhase x t*((t:ℂ)*Complex.I)^3*gaussianFourierFactor t):=by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [standard_gaussian_pdf_eq,Complex.real_smul]
        unfold standardGaussianDensity H centeredFourierPhase gaussianFourierFactor
        push_cast
        have he:-(x:ℂ)*(t:ℂ)*Complex.I= -((x:ℂ)*(t:ℂ))*Complex.I:=by ring_nf
        rw [he]
        ring_nf
      _=_:=integral_const_mul _ _
  have hE:(hermiteThree x:ℂ)*gaussianFourierFactor x=
      (H:ℂ)*(∫ t:ℝ,centeredFourierPhase x t*((t:ℂ)*Complex.I)^3*gaussianFourierFactor t):=
    ht.trans hcalc
  have hH:0<H:=by unfold H;positivity
  have hHs:H^2*(2*Real.pi)=1:=by
    unfold H
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
  apply (mul_left_cancel₀ (show (H:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (ne_of_gt hH)))
  rw [←hE]
  unfold standardGaussianDensity gaussianFourierFactor
  change (hermiteThree x:ℂ)*(Real.exp (-(x^2)/2):ℂ)=
    (H:ℂ)*((2*Real.pi*hermiteThree x*(H*Real.exp (-(x^2)/2)):ℝ):ℂ)
  rw [←Complex.ofReal_mul]
  rw [←Complex.ofReal_mul]
  congr 1
  calc
    _=1*(hermiteThree x*Real.exp (-(x^2)/2)):=by ring_nf
    _=H^2*(2*Real.pi)*(hermiteThree x*Real.exp (-(x^2)/2)):=by rw [hHs]
    _=_:=by ring_nf

/-- Math Workspace anchor: h-3aed6c1c88c0b96e。实际 Bernoulli 偏度与 Gaussian Fourier 反演。 -/
theorem gaussian_source_ex355 (x:ℝ) :
    -iteratedDeriv 3 standardGaussianDensity x=hermiteThree x*standardGaussianDensity x ∧
    (∫ t:ℝ,centeredFourierPhase x t*((t:ℂ)*Complex.I)^3*gaussianFourierFactor t)=
      ((2*Real.pi*(-iteratedDeriv 3 standardGaussianDensity x):ℝ):ℂ) := by
  refine ⟨standard_gaussian_density_hermite_third x,?_⟩
  rw [standard_gaussian_density_hermite_third,gaussian_hermite_fourier]
  push_cast
  ring_nf

end MathLibrary.OpticalCoherence
