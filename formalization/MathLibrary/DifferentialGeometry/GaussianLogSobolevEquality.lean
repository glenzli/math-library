import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MathLibrary.DifferentialGeometry.GaussianLogSobolevEquality
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Real NNReal ENNReal ProbabilityTheory InnerProductSpace
noncomputable section

/-- The actual centered Gaussian probability measure with variance 1/K,
using the existing Mathlib measure rather than an abstract MGF datum. -/
def varParam (K : ℝ) : ℝ≥0 := Real.toNNReal K⁻¹
def gaussian (K : ℝ) : Measure ℝ := gaussianReal 0 (varParam K)

theorem variance_param {K : ℝ} (hK : 0<K) : (varParam K:ℝ)=1/K := by
  rw [varParam,Real.coe_toNNReal _ (inv_nonneg.mpr hK.le),one_div]

theorem gaussian_probability (K : ℝ) : gaussian K univ=1 := by
  unfold gaussian
  exact measure_univ

theorem gaussian_mean (K : ℝ) : (∫ x : ℝ,x ∂gaussian K)=0 := by
  exact integral_id_gaussianReal

theorem gaussian_variance {K : ℝ} (hK : 0<K) :
    ProbabilityTheory.variance (fun x : ℝ=>x) (gaussian K)=1/K := by
  rw [gaussian,variance_fun_id_gaussianReal,variance_param hK]

/-- The source test function u=exp(ax/2), for every real a. -/
def test (a x : ℝ) : ℝ := Real.exp (a*x/2)

theorem test_pos (a x : ℝ) : 0<test a x := Real.exp_pos _

theorem test_sq (a x : ℝ) : test a x^2=Real.exp (a*x) := by
  rw [test,pow_two,←Real.exp_add]
  congr 1
  ring

def squareIntegral (K a : ℝ) : ℝ := ∫ x,test a x^2 ∂gaussian K
def expMoment (K a : ℝ) : ℝ := ∫ x,Real.exp (a*x) ∂gaussian K

theorem exp_moment_read {K : ℝ} (hK : 0<K) (a : ℝ) :
    expMoment K a=Real.exp (a^2/(2*K)) := by
  change mgf (fun x : ℝ=>x) (gaussianReal 0 (varParam K)) a=_
  rw [mgf_fun_id_gaussianReal,variance_param hK]
  have H : (0:ℝ)*a+(1/K)*a^2/2=a^2/(2*K) := by
    field_simp [hK.ne']
    ring
  change Real.exp (0*a+(1/K)*a^2/2)=_
  rw [H]

theorem square_integral_read {K : ℝ} (hK : 0<K) (a : ℝ) :
    squareIntegral K a=Real.exp (a^2/(2*K)) := by
  unfold squareIntegral
  simp_rw [test_sq]
  exact exp_moment_read hK a

theorem square_integral_pos {K : ℝ} (hK : 0<K) (a : ℝ) :
    0<squareIntegral K a := by rw [square_integral_read hK]; exact Real.exp_pos _

theorem exp_integrable (K a : ℝ) : Integrable (fun x : ℝ=>Real.exp (a*x)) (gaussian K) :=
  integrable_exp_mul_gaussianReal a

theorem square_integrable (K a : ℝ) : Integrable (fun x : ℝ=>(test a x)^2) (gaussian K) := by
  simp_rw [test_sq]
  exact exp_integrable K a

theorem mgf_interior (K a : ℝ) :
    a∈interior (integrableExpSet (fun x : ℝ=>x) (gaussian K)) := by
  simp [gaussian]

theorem first_tilted_integrable (K a : ℝ) :
    Integrable (fun x : ℝ=>x*Real.exp (a*x)) (gaussian K) := by
  simpa only [pow_one] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (mgf_interior K a) 1

theorem exp_moment_derivative {K : ℝ} (hK : 0<K) (a : ℝ) :
    HasDerivAt (expMoment K) (a/K*Real.exp (a^2/(2*K))) a := by
  have HE : expMoment K=(fun t=>Real.exp (t^2/(2*K))) := funext (exp_moment_read hK)
  rw [HE]
  have H := (((hasDerivAt_id a).pow 2).div_const (2*K)).exp
  have H1 : HasDerivAt (fun x : ℝ=>Real.exp (x^2/(2*K)))
      (Real.exp (a^2/(2*K))*(2*a/(2*K))) a := by
    simpa using H
  convert H1 using 1
  field_simp [hK.ne']

/-- Actual first tilted moment obtained from the genuine Gaussian
mgf derivative and the already verified integral differentiation. -/
theorem first_tilted_moment {K : ℝ} (hK : 0<K) (a : ℝ) :
    (∫ x : ℝ,x*Real.exp (a*x) ∂gaussian K)=a/K*expMoment K a := by
  have H := (deriv_mgf (mgf_interior K a)).symm
  change (∫ x : ℝ,x*Real.exp (a*x) ∂gaussian K)=deriv (expMoment K) a at H
  rw [H,(exp_moment_derivative hK a).deriv,exp_moment_read hK a]

/-- Original entropy (49.7), with the exact normalized logarithmic
integrand and the actual Gaussian measure (no surrogate term). -/
def entropy (K a : ℝ) : ℝ :=
  ∫ x,test a x^2*Real.log (test a x^2/squareIntegral K a) ∂gaussian K

theorem entropy_integrand {K : ℝ} (hK : 0<K) (a x : ℝ) :
    test a x^2*Real.log (test a x^2/squareIntegral K a)=
      a*(x*Real.exp (a*x))-Real.log (squareIntegral K a)*Real.exp (a*x) := by
  rw [test_sq,Real.log_div (Real.exp_pos _).ne' (square_integral_pos hK a).ne',Real.log_exp]
  ring

theorem entropy_integrable {K : ℝ} (hK : 0<K) (a : ℝ) :
    Integrable (fun x=>test a x^2*Real.log (test a x^2/squareIntegral K a)) (gaussian K) := by
  simp_rw [entropy_integrand hK]
  exact ((first_tilted_integrable K a).const_mul a).sub
    ((exp_integrable K a).const_mul (Real.log (squareIntegral K a)))

theorem entropy_subtraction {K : ℝ} (hK : 0<K) (a : ℝ) :
    entropy K a=a*(∫ x : ℝ,x*Real.exp (a*x) ∂gaussian K)-
      squareIntegral K a*Real.log (squareIntegral K a) := by
  unfold entropy
  simp_rw [entropy_integrand hK]
  rw [integral_sub ((first_tilted_integrable K a).const_mul a)
    ((exp_integrable K a).const_mul (Real.log (squareIntegral K a))),
    integral_const_mul,integral_const_mul]
  congr 1
  rw [square_integral_read hK a,←exp_moment_read hK a,expMoment]
  ring

theorem entropy_read {K : ℝ} (hK : 0<K) (a : ℝ) :
    entropy K a=Real.exp (a^2/(2*K))*a^2/(2*K) := by
  rw [entropy_subtraction hK,first_tilted_moment hK,exp_moment_read hK,square_integral_read hK,Real.log_exp]
  field_simp [hK.ne']
  ring

theorem test_derivative (a x : ℝ) :
    HasDerivAt (test a) ((a/2)*test a x) x := by
  have H := (((hasDerivAt_id x).const_mul a).div_const 2).exp
  convert H using 1
  simp only [test,id_eq]
  ring

theorem gradient_read (a x : ℝ) :
    gradient (test a) x=(a/2)*test a x := by
  rw [gradient_eq_deriv',(test_derivative a x).deriv]

/-- Genuine integral of squared Euclidean gradient, not a
stipulated coefficient times the second moment. -/
def gradientEnergy (K a : ℝ) : ℝ := ∫ x,‖gradient (test a) x‖^2 ∂gaussian K

theorem gradient_integrand (a x : ℝ) :
    ‖gradient (test a) x‖^2=(a^2/4)*Real.exp (a*x) := by
  rw [gradient_read,Real.norm_eq_abs,sq_abs,mul_pow,test_sq]
  ring

theorem gradient_integrable (K a : ℝ) :
    Integrable (fun x=>‖gradient (test a) x‖^2) (gaussian K) := by
  simp_rw [gradient_integrand]
  exact (exp_integrable K a).const_mul _

theorem gradient_energy_read {K : ℝ} (hK : 0<K) (a : ℝ) :
    gradientEnergy K a=a^2*Real.exp (a^2/(2*K))/4 := by
  unfold gradientEnergy
  simp_rw [gradient_integrand]
  rw [integral_const_mul,←expMoment,exp_moment_read hK]
  ring

theorem log_sobolev_equality {K : ℝ} (hK : 0<K) (a : ℝ) :
    entropy K a=(2/K)*gradientEnergy K a := by
  rw [entropy_read hK,gradient_energy_read hK]
  ring

/-- Math Workspace anchor: h-265fe2458c0b09bc

Exact Exercise 49.4: the actual Gaussian square integral, entropy
and integral of the true Euclidean squared gradient, all finite,
and the exact log-Sobolev equality for every real tilt a and K>0. -/
theorem original_exercise {K : ℝ} (hK : 0<K) (a : ℝ) :
    squareIntegral K a=Real.exp (a^2/(2*K)) ∧
    entropy K a=Real.exp (a^2/(2*K))*a^2/(2*K) ∧
    gradientEnergy K a=a^2*Real.exp (a^2/(2*K))/4 ∧
    entropy K a=(2/K)*gradientEnergy K a ∧
    Integrable (fun x : ℝ=>test a x^2) (gaussian K) ∧
    Integrable (fun x : ℝ=>test a x^2*Real.log (test a x^2/squareIntegral K a)) (gaussian K) ∧
    Integrable (fun x : ℝ=>‖gradient (test a) x‖^2) (gaussian K) :=
  ⟨square_integral_read hK a,entropy_read hK a,gradient_energy_read hK a,
    log_sobolev_equality hK a,square_integrable K a,entropy_integrable hK a,gradient_integrable K a⟩

end
end MathLibrary.DifferentialGeometry.GaussianLogSobolevEquality
