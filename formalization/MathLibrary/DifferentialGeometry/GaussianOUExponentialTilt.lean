import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

namespace MathLibrary.DifferentialGeometry.GaussianOUExponentialTilt
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology Real ENNReal NNReal InnerProductSpace ProbabilityTheory
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-- Actual centered isotropic Gaussian on every finite-dimensional
Euclidean space, obtained from the real standard Gaussian by true
linear dilation of scale sqrt(1/K). -/
def scl (K : ℝ) : E n→L[ℝ] E n :=
  Real.sqrt (1/K) • ContinuousLinearMap.id ℝ (E n)
def gaussian (K : ℝ) : Measure (E n) := (stdGaussian (E n)).map (scl K)
instance gaussian_isGaussian (K : ℝ) : IsGaussian (gaussian (n:=n) K) := by
  unfold gaussian
  infer_instance

def line (q : E n) : E n→L[ℝ] ℝ := innerSL ℝ q

theorem line_read (q x : E n) : line q x=inner ℝ q x := rfl
theorem scl_read (K : ℝ) (x : E n) : scl K x=Real.sqrt (1/K) • x := rfl

theorem line_comp_scale (K : ℝ) (q : E n) :
    (line q : E n→ℝ) ∘ (scl K : E n→E n)=fun x=>Real.sqrt (1/K)*line q x := by
  funext x
  rw [Function.comp_apply,scl_read,map_smul,smul_eq_mul]

theorem line_mean (K : ℝ) (q : E n) : (∫ x,line q x ∂gaussian K)=0 := by
  rw [gaussian,integral_map ((scl K : E n→L[ℝ] E n).continuous.measurable.aemeasurable)
    ((line q).continuous.measurable.aestronglyMeasurable)]
  change (∫ x,((line q : E n→ℝ) ∘ (scl K : E n→E n)) x ∂stdGaussian (E n))=0
  rw [line_comp_scale,integral_const_mul,integral_strongDual_stdGaussian,mul_zero]

theorem line_variance {K : ℝ} (hK : 0<K) (q : E n) :
    ProbabilityTheory.variance (line q : E n→ℝ) (gaussian K)=‖q‖^2/K := by
  rw [gaussian,variance_map ((line q).continuous.measurable.aemeasurable)
    ((scl K : E n→L[ℝ] E n).continuous.measurable.aemeasurable),line_comp_scale,
      variance_const_mul,variance_dual_stdGaussian,line,innerSL_apply_norm,
      Real.sq_sqrt (by positivity : 0≤1/K)]
  ring

/-- Every real directional marginal is exactly the centered normal
with variance ||q||²/K, so the actual joint isotropic covariance
is 1/K times identity (all directions, including zero). -/
theorem line_law {K : ℝ} (hK : 0<K) (q : E n) :
    (gaussian K).map (line q)=gaussianReal 0 (Real.toNNReal (‖q‖^2/K)) := by
  rw [IsGaussian.map_eq_gaussianReal,line_mean,line_variance hK]

theorem line_mgf {K : ℝ} (hK : 0<K) (q : E n) (t : ℝ) :
    mgf (line q) (gaussian K) t=Real.exp (t^2*‖q‖^2/(2*K)) := by
  rw [mgf_gaussianReal (line_law hK q),Real.coe_toNNReal _ (by positivity : 0≤‖q‖^2/K)]
  congr 1
  field_simp [hK.ne']
  ; ring

theorem mgf_integrable {K : ℝ} (hK : 0<K) (q : E n) (t : ℝ) :
    Integrable (fun x=>Real.exp (t*line q x)) (gaussian K) := by
  apply (mgf_pos_iff).mp
  rw [line_mgf hK]
  exact Real.exp_pos _

theorem exp_linear_integrable {K : ℝ} (hK : 0<K) (q : E n) :
    Integrable (fun x=>Real.exp (line q x)) (gaussian K) := by
  simpa using mgf_integrable hK q 1

theorem exp_linear_moment {K : ℝ} (hK : 0<K) (q : E n) :
    (∫ x,Real.exp (line q x) ∂gaussian K)=Real.exp (‖q‖^2/(2*K)) := by
  have H := line_mgf hK q 1
  simpa [mgf] using H

def rho (K : ℝ) (q x : E n) : ℝ := Real.exp (line q x-‖q‖^2/(2*K))
theorem rho_pos (K : ℝ) (q x : E n) : 0<rho K q x := Real.exp_pos _

theorem rho_integrable {K : ℝ} (hK : 0<K) (q : E n) :
    Integrable (rho K q) (gaussian K) := by
  have H := (exp_linear_integrable hK q).div_const (Real.exp (‖q‖^2/(2*K)))
  refine H.congr ?_
  filter_upwards with x
  exact (Real.exp_sub _ _).symm

theorem rho_mass {K : ℝ} (hK : 0<K) (q : E n) :
    (∫ x,rho K q x ∂gaussian K)=1 := by
  simp_rw [rho,Real.exp_sub]
  rw [integral_div,exp_linear_moment hK,div_self (Real.exp_ne_zero _)]

/-- Actual exponent-tilted Gaussian, with the actual normalized source
density rho. The existing Measure.tilted measure supplies the
change-of-measure identity; its denominator is independently computed. -/
def tilt (K : ℝ) (q : E n) : Measure (E n) := (gaussian K).tilted (line q)

theorem tilt_density {K : ℝ} (hK : 0<K) (q : E n) :
    tilt K q=(gaussian K).withDensity (fun x=>ENNReal.ofReal (rho K q x)) := by
  rw [tilt,Measure.tilted,exp_linear_moment hK]
  simp_rw [rho,Real.exp_sub]

theorem tilt_probability {K : ℝ} (hK : 0<K) (q : E n) :
    IsProbabilityMeasure (tilt K q) :=
  isProbabilityMeasure_tilted (exp_linear_integrable hK q)

theorem tilt_integral {K : ℝ} (hK : 0<K) (q : E n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E n→F) :
    (∫ x,g x ∂tilt K q)=(∫ x,rho K q x • g x ∂gaussian K) := by
  rw [tilt,integral_tilted,exp_linear_moment hK]
  simp_rw [rho,Real.exp_sub]

/-- Directional MGF of the actual tilted measure, derived via the
actual integral tilted identity, rather than assuming vector mean. -/
theorem tilt_mgf {K : ℝ} (hK : 0<K) (q v : E n) (s : ℝ) :
    mgf (line v) (tilt K q) s=Real.exp (s*inner ℝ q v/K+s^2*‖v‖^2/(2*K)) := by
  rw [mgf,tilt,integral_exp_tilted]
  have H : (line q : E n→ℝ)+(fun x=>s*line v x)=(line (q+s • v) : E n→ℝ) := by
    funext x
    simp [line_read,inner_add_left,real_inner_smul_left]
  rw [H,exp_linear_moment hK,exp_linear_moment hK,←Real.exp_sub]
  congr 1
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [hK.ne']
  ; ring

theorem tilt_mgf_interior {K : ℝ} (hK : 0<K) (q v : E n) (s : ℝ) :
    s∈interior (integrableExpSet (line v) (tilt K q)) := by
  letI : IsProbabilityMeasure (tilt K q) := tilt_probability hK q
  have H : integrableExpSet (line v) (tilt K q)=univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x=>Real.exp (t*line v x)) (tilt K q)
    apply (mgf_pos_iff).mp
    rw [tilt_mgf hK]
    exact Real.exp_pos _
  rw [H,interior_univ]
  exact mem_univ s

theorem tilt_line_integrable {K : ℝ} (hK : 0<K) (q v : E n) :
    Integrable (line v : E n→ℝ) (tilt K q) := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (tilt_mgf_interior hK q v 0) 1

theorem tilt_line_mean {K : ℝ} (hK : 0<K) (q v : E n) :
    (∫ x,line v x ∂tilt K q)=inner ℝ q v/K := by
  have H := (deriv_mgf_zero (tilt_mgf_interior hK q v 0)).symm
  have HH : mgf (line v) (tilt K q)=(fun s=>Real.exp
      (s*inner ℝ q v/K+s^2*‖v‖^2/(2*K))) := funext (tilt_mgf hK q v)
  rw [H,HH]
  have Hd := ((((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ q v)).div_const K).add
    ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖v‖^2)).div_const (2*K))).exp
  have HD : HasDerivAt (fun s : ℝ=>Real.exp
    (s*inner ℝ q v/K+s^2*‖v‖^2/(2*K))) (inner ℝ q v/K) 0 := by
    simpa using Hd
  exact HD.deriv

theorem tilt_vector_integrable {K : ℝ} (hK : 0<K) (q : E n) :
    Integrable (fun x : E n=>x) (tilt K q) := by
  apply integrable_piLp_iff.mpr
  intro i
  have H := tilt_line_integrable hK q (EuclideanSpace.basisFun (Fin n) ℝ i)
  have HE : (fun x : E n=>x i)=(line (EuclideanSpace.basisFun (Fin n) ℝ i) : E n→ℝ) := by
    funext x
    exact (EuclideanSpace.basisFun_inner (Fin n) ℝ x i).symm
  rw [HE]
  exact H

/-- The actual vector Bochner mean, not merely a scalar moment
along q. Each genuine coordinate read is determined by its tilted MGF. -/
theorem tilt_vector_mean {K : ℝ} (hK : 0<K) (q : E n) :
    (∫ x : E n,x ∂tilt K q)=K⁻¹ • q := by
  have H : ∀ i : Fin n,Integrable (fun x : E n=>x i) (tilt K q) :=
    integrable_piLp_iff.mp (tilt_vector_integrable hK q)
  ext i
  rw [eval_integral_piLp H i]
  have HE : (fun x : E n=>x i)=(line (EuclideanSpace.basisFun (Fin n) ℝ i) : E n→ℝ) := by
    funext x
    exact (EuclideanSpace.basisFun_inner (Fin n) ℝ x i).symm
  change (∫ x : E n,x i ∂tilt K q)=K⁻¹*q i
  rw [HE,tilt_line_mean hK,EuclideanSpace.inner_basisFun_real]
  ring

theorem weighted_vector_mean {K : ℝ} (hK : 0<K) (q : E n) :
    (∫ x,rho K q x • x ∂gaussian K)=K⁻¹ • q := by
  rw [←tilt_integral hK q (fun x : E n=>x),tilt_vector_mean hK]

theorem weighted_vector_integrable {K : ℝ} (hK : 0<K) (q : E n) :
    Integrable (fun x=>rho K q x • x) (gaussian K) := by
  have H := (integrable_tilted_iff (exp_linear_integrable hK q) (fun x : E n=>x)).mp
    (tilt_vector_integrable hK q)
  have HH := Integrable.smul (Real.exp (-‖q‖^2/(2*K))) H
  apply HH.congr
  filter_upwards with x
  change Real.exp (-‖q‖^2/(2*K)) • (Real.exp (line q x) • x)=rho K q x • x
  rw [smul_smul,rho,←Real.exp_add]
  congr 1
  ring

def entropy (K : ℝ) (q : E n) := ∫ x,rho K q x*Real.log (rho K q x) ∂gaussian K
def fisher (K : ℝ) (q : E n) := ∫ x,rho K q x*‖gradient (fun y=>Real.log (rho K q y)) x‖^2 ∂gaussian K

theorem log_rho (K : ℝ) (q : E n) :
    (fun x=>Real.log (rho K q x))=fun x=>line q x-‖q‖^2/(2*K) := by
  funext x
  rw [rho,Real.log_exp]

theorem log_rho_gradient (K : ℝ) (q x : E n) :
    gradient (fun y=>Real.log (rho K q y)) x=q := by
  rw [log_rho]
  have H : HasGradientAt (fun y : E n=>line q y-‖q‖^2/(2*K)) q x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (line q).hasFDerivAt.sub_const _
  exact H.gradient

theorem log_rho_integrable_tilt {K : ℝ} (hK : 0<K) (q : E n) :
    Integrable (fun x=>Real.log (rho K q x)) (tilt K q) := by
  letI : IsProbabilityMeasure (tilt K q) := tilt_probability hK q
  rw [log_rho]
  exact (tilt_line_integrable hK q q).sub (integrable_const _)

theorem entropy_integrable {K : ℝ} (hK : 0<K) (q : E n) :
    Integrable (fun x=>rho K q x*Real.log (rho K q x)) (gaussian K) := by
  have H := (integrable_tilted_iff (exp_linear_integrable hK q)
    (fun x=>Real.log (rho K q x))).mp (log_rho_integrable_tilt hK q)
  have HH := H.const_mul (Real.exp (-‖q‖^2/(2*K)))
  apply HH.congr
  filter_upwards with x
  rw [rho,smul_eq_mul,Real.exp_sub,neg_div,Real.exp_neg]
  ring

theorem entropy_read {K : ℝ} (hK : 0<K) (q : E n) :
    entropy K q=‖q‖^2/(2*K) := by
  have H := tilt_integral hK q (fun x=>Real.log (rho K q x))
  change (∫ x,Real.log (rho K q x) ∂tilt K q)=entropy K q at H
  rw [←H,log_rho]
  letI : IsProbabilityMeasure (tilt K q) := tilt_probability hK q
  rw [integral_sub (tilt_line_integrable hK q q) (integrable_const _),tilt_line_mean hK,
    integral_const,probReal_univ,one_smul,real_inner_self_eq_norm_sq]
  ring

theorem fisher_integrable {K : ℝ} (hK : 0<K) (q : E n) :
    Integrable (fun x=>rho K q x*‖gradient (fun y=>Real.log (rho K q y)) x‖^2) (gaussian K) := by
  simp_rw [log_rho_gradient]
  exact (rho_integrable hK q).mul_const _

theorem fisher_read {K : ℝ} (hK : 0<K) (q : E n) :
    fisher K q=‖q‖^2 := by
  unfold fisher
  simp_rw [log_rho_gradient]
  rw [integral_mul_const,rho_mass hK,one_mul]

/-- Literal Mehler / Ornstein–Uhlenbeck formula (49.12) on the
actual Euclidean Gaussian probability measure. -/
def alpha (K t : ℝ) := Real.exp (-K*t)
def beta (K t : ℝ) := Real.sqrt (1-alpha K t^2)
def semigroup (K t : ℝ) (v : E n→ℝ) (x : E n) :=
  ∫ y,v (alpha K t • x+beta K t • y) ∂gaussian K

theorem alpha_positive (K t : ℝ) : 0<alpha K t := Real.exp_pos _
theorem alpha_le_one {K t : ℝ} (hK : 0<K) (ht : 0≤t) : alpha K t≤1 := by
  rw [alpha,←Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem beta_sq {K t : ℝ} (hK : 0<K) (ht : 0≤t) :
    beta K t^2=1-alpha K t^2 := by
  unfold beta
  have H := alpha_le_one hK ht
  have h0 := (alpha_positive K t).le
  exact Real.sq_sqrt (by nlinarith)

theorem semigroup_integrand (K t : ℝ) (q x y : E n) :
    rho K q (alpha K t • x+beta K t • y)=
      Real.exp (alpha K t*line q x-‖q‖^2/(2*K))*Real.exp (line (beta K t • q) y) := by
  rw [rho,←Real.exp_add]
  congr 1
  simp [line_read,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem semigroup_tilt_integrable {K : ℝ} (hK : 0<K) (q x : E n) (t : ℝ) :
    Integrable (fun y=>rho K q (alpha K t • x+beta K t • y)) (gaussian K) := by
  simp_rw [semigroup_integrand]
  exact (exp_linear_integrable hK _).const_mul _

theorem semigroup_tilt {K t : ℝ} (hK : 0<K) (ht : 0≤t) (q x : E n) :
    semigroup K t (rho K q) x=rho K (alpha K t • q) x := by
  unfold semigroup
  simp_rw [semigroup_integrand]
  rw [integral_const_mul,exp_linear_moment hK,←Real.exp_add,rho]
  congr 1
  simp only [line_read,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,beta_sq hK ht]
  ring

def evolvedQ (K : ℝ) (q : E n) (t : ℝ) := alpha K t • q
def entropyTime (K : ℝ) (q : E n) (t : ℝ) := entropy K (evolvedQ K q t)
def fisherTime (K : ℝ) (q : E n) (t : ℝ) := fisher K (evolvedQ K q t)

theorem alpha_derivative (K t : ℝ) : HasDerivAt (alpha K) (-K*alpha K t) t := by
  have H:=((hasDerivAt_id t).const_mul (-K)).exp
  convert H using 1
  simp [alpha,mul_comm]

theorem evolved_norm_sq (K : ℝ) (q : E n) (t : ℝ) :
    ‖evolvedQ K q t‖^2=Real.exp (-2*K*t)*‖q‖^2 := by
  rw [evolvedQ,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,alpha,pow_two,←Real.exp_add]
  congr 2
  ring

theorem entropy_time_read {K : ℝ} (hK : 0<K) (q : E n) (t : ℝ) :
    entropyTime K q t=Real.exp (-2*K*t)*‖q‖^2/(2*K) := by
  rw [entropyTime,entropy_read hK,evolved_norm_sq]

theorem fisher_time_read {K : ℝ} (hK : 0<K) (q : E n) (t : ℝ) :
    fisherTime K q t=Real.exp (-2*K*t)*‖q‖^2 := by
  rw [fisherTime,fisher_read hK,evolved_norm_sq]

theorem entropy_time_derivative {K : ℝ} (hK : 0<K) (q : E n) (t : ℝ) :
    HasDerivAt (entropyTime K q) (-fisherTime K q t) t := by
  rw [show entropyTime K q=(fun s=>Real.exp (-2*K*s)*‖q‖^2/(2*K)) from funext (entropy_time_read hK q),
    fisher_time_read hK]
  have H := ((((hasDerivAt_id t).const_mul (-2*K)).exp).mul_const (‖q‖^2)).div_const (2*K)
  convert H using 1
  simp only [id_eq]
  field_simp [hK.ne']

theorem fisher_time_decay {K : ℝ} (hK : 0<K) (q : E n) (t : ℝ) :
    fisherTime K q t=Real.exp (-2*K*t)*fisherTime K q 0 := by
  rw [fisher_time_read hK q t,fisher_time_read hK q 0]
  simp

/-- Math Workspace anchor: h-8265cf380c62d8ea
Exact Exercise 49.5, all finite dimensions, positive K, all q and
nonnegative t in the actual Mehler formula; actual entropy/Fisher
integrals and exact differential decay. -/
theorem original_exercise {K t : ℝ} (hK : 0<K) (ht : 0≤t) (q : E n) :
    (∀ x,semigroup K t (rho K q) x=rho K (evolvedQ K q t) x) ∧
    (∫ x,rho K (evolvedQ K q t) x ∂gaussian K)=1 ∧
    (∫ x,rho K (evolvedQ K q t) x • x ∂gaussian K)=K⁻¹ • evolvedQ K q t ∧
    entropyTime K q t=Real.exp (-2*K*t)*‖q‖^2/(2*K) ∧
    fisherTime K q t=Real.exp (-2*K*t)*‖q‖^2 ∧
    HasDerivAt (entropyTime K q) (-fisherTime K q t) t ∧
    fisherTime K q t=Real.exp (-2*K*t)*fisherTime K q 0 :=
  ⟨semigroup_tilt hK ht q,rho_mass hK _,weighted_vector_mean hK _,entropy_time_read hK q t,
    fisher_time_read hK q t,entropy_time_derivative hK q t,fisher_time_decay hK q t⟩

end
end MathLibrary.DifferentialGeometry.GaussianOUExponentialTilt
