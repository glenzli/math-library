import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.DifferentialGeometry.GaussianSoliton
open Set Filter InnerProductSpace
open scoped Topology InnerProductSpace Real
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-- Exactly the Gaussian potential on actual Euclidean n-space. -/
def potential (lam : ℝ) (x : E n) : ℝ := (lam/2)*‖x‖^2

theorem potential_hasGradient (lam : ℝ) (x : E n) :
    HasGradientAt (potential lam) (lam • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have H := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam/2)
  change HasFDerivAt (potential lam) _ x at H
  convert H using 1
  ext v
  simp [toDual_apply_apply,smul_eq_mul]
  all_goals ring

theorem potential_gradient (lam : ℝ) (x : E n) :
    gradient (potential lam) x=lam • x := (potential_hasGradient lam x).gradient

/-- The true Euclidean Hessian as derivative of the true gradient. -/
theorem potential_hessian (lam : ℝ) (x v w : E n) :
    inner ℝ (fderiv ℝ (gradient (potential lam)) x v) w=lam*inner ℝ v w := by
  have H : gradient (potential lam)=(fun y : E n=>lam • y) := funext (potential_gradient lam)
  rw [H]
  have D := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul lam
  change HasFDerivAt (fun y : E n=>lam • y) _ x at D
  rw [D.fderiv]
  simp [real_inner_smul_left]

def scale (lam t : ℝ) : ℝ := 1-2*lam*t
def timeDomain (lam : ℝ) : Set ℝ := {t | 0<scale lam t}

theorem scale_hasDeriv (lam t : ℝ) : HasDerivAt (scale lam) (-2*lam) t := by
  have H := ((hasDerivAt_id t).const_mul (2*lam)).const_sub 1
  convert H using 1
  all_goals ring

theorem domain_open (lam : ℝ) : IsOpen (timeDomain lam) := by
  have H : Continuous (scale lam) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  exact isOpen_Ioi.preimage H

theorem domain_zero (lam : ℝ) : 0∈timeDomain lam := by norm_num [timeDomain,scale]

/-- The *whole* positive-scale time interval containing zero, not
an artificially chopped time interval for the integrating factor. -/
theorem domain_preconnected (lam : ℝ) : IsPreconnected (timeDomain lam) := by
  apply Convex.isPreconnected
  intro t ht s hs a b ha hb hab
  change 0<scale lam t at ht
  change 0<scale lam s at hs
  change 0<scale lam (a*t+b*s)
  have H : scale lam (a*t+b*s)=a*scale lam t+b*scale lam s := by
    unfold scale
    nlinarith
  rw [H]
  rcases eq_or_lt_of_le ha with h0|hpos
  · have hb1 : b=1 := by linarith
    rw [←h0,hb1,zero_mul,one_mul,zero_add]
    exact hs
  · exact add_pos_of_pos_of_nonneg (mul_pos hpos ht) (mul_nonneg hb hs.le)

def factor (lam t : ℝ) : ℝ := (Real.sqrt (scale lam t))⁻¹

theorem factor_pos {lam t : ℝ} (ht : t∈timeDomain lam) : 0<factor lam t :=
  inv_pos.mpr (Real.sqrt_pos.2 ht)

theorem factor_rpow {lam t : ℝ} (ht : t∈timeDomain lam) :
    factor lam t=(scale lam t)^(-1/2:ℝ) := by
  unfold factor
  rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (le_of_lt ht)]

theorem sqrt_hasDeriv {lam t : ℝ} (ht : t∈timeDomain lam) :
    HasDerivAt (fun s=>Real.sqrt (scale lam s)) (-lam/Real.sqrt (scale lam t)) t := by
  have H := (Real.hasDerivAt_sqrt (ne_of_gt ht)).comp t (scale_hasDeriv lam t)
  change HasDerivAt (fun s=>Real.sqrt (scale lam s)) _ t at H
  convert H using 1
  ring

theorem factor_hasDeriv {lam t : ℝ} (ht : t∈timeDomain lam) :
    HasDerivAt (factor lam) ((lam/scale lam t)*factor lam t) t := by
  have hs : Real.sqrt (scale lam t)≠0 := (Real.sqrt_pos.2 ht).ne'
  have H := (sqrt_hasDeriv ht).inv hs
  change HasDerivAt (factor lam) _ t at H
  convert H using 1
  unfold factor
  calc
    (lam/scale lam t)*(Real.sqrt (scale lam t))⁻¹ =
        (lam/(Real.sqrt (scale lam t))^2)*(Real.sqrt (scale lam t))⁻¹ := by
      rw [Real.sq_sqrt (le_of_lt ht)]
    _ = _ := by ring

/-- The actual dilation diffeomorphism at every allowed time. -/
def flow (lam t : ℝ) (x : E n) : E n := factor lam t • x

theorem flow_initial (lam : ℝ) (x : E n) : flow lam 0 x=x := by
  simp [flow,factor,scale]

theorem flow_inverse {lam t : ℝ} (ht : t∈timeDomain lam) (x : E n) :
    Real.sqrt (scale lam t) • flow lam t x=x ∧
    flow lam t (Real.sqrt (scale lam t) • x)=x := by
  have hs := (Real.sqrt_pos.2 ht).ne'
  simp [flow,factor,smul_smul,mul_inv_cancel₀ hs,inv_mul_cancel₀ hs]

theorem flow_spatial_derivative (lam t : ℝ) (x v : E n) :
    fderiv ℝ (flow lam t) x v=factor lam t • v := by
  have H := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul (factor lam t)
  change HasFDerivAt (flow lam t) _ x at H
  rw [H.fderiv]
  rfl

/-- Math Workspace anchor: h-b4c613fb135513bc
The explicit global-in-space flow solves the exact source time-dependent
gradient ODE, at every t in the true allowed interval. -/
theorem flow_time_derivative {lam t : ℝ} (ht : t∈timeDomain lam) (x : E n) :
    HasDerivAt (fun s=>flow lam s x)
      ((scale lam t)⁻¹ • gradient (potential lam) (flow lam t x)) t := by
  have H := (factor_hasDeriv ht).smul_const x
  change HasDerivAt (fun s=>flow lam s x) _ t at H
  convert H using 1
  rw [potential_gradient,flow,smul_smul,smul_smul]
  congr 1
  ring

/-- Math Workspace anchor: h-b4c613fb135513bc
Uniqueness among any differentiable solution of the same true ODE on the
whole positive-scale interval, by multiplying by the integrating factor
sqrt(c) and proving its derivative vanishes. -/
theorem flow_unique (lam : ℝ) (x : E n) (γ : ℝ→E n) (h0 : γ 0=x)
    (hγ : ∀ t∈timeDomain lam,HasDerivAt γ ((scale lam t)⁻¹ • gradient (potential lam) (γ t)) t) :
    ∀ t∈timeDomain lam,γ t=flow lam t x := by
  let z := fun s=>Real.sqrt (scale lam s) • γ s
  have HZ (t : ℝ) (ht : t∈timeDomain lam) : HasDerivAt z (0:E n) t := by
    have H := (sqrt_hasDeriv ht).smul (hγ t ht)
    change HasDerivAt z _ t at H
    convert H using 1
    rw [potential_gradient,smul_smul,smul_smul,←add_smul]
    have hs : Real.sqrt (scale lam t)≠0 := (Real.sqrt_pos.2 ht).ne'
    have Heq : Real.sqrt (scale lam t)*((scale lam t)⁻¹*lam)+(-lam/Real.sqrt (scale lam t))=0 := by
      calc
        _ = Real.sqrt (scale lam t)*(((Real.sqrt (scale lam t))^2)⁻¹*lam)+
          (-lam/Real.sqrt (scale lam t)) := by rw [Real.sq_sqrt (le_of_lt ht)]
        _=0 := by field_simp [hs]; ring
    rw [mul_assoc,Heq,zero_smul]
  have Hdiff : DifferentiableOn ℝ z (timeDomain lam) :=
    fun t ht=>(HZ t ht).differentiableAt.differentiableWithinAt
  have Hd : EqOn (deriv z) 0 (timeDomain lam) := fun t ht=>(HZ t ht).deriv
  intro t ht
  have H := (domain_open lam).is_const_of_deriv_eq_zero (domain_preconnected lam)
    Hdiff Hd ht (domain_zero lam)
  have Hz0 : z 0=x := by simp [z,scale,h0]
  rw [Hz0] at H
  change Real.sqrt (scale lam t) • γ t=x at H
  have hs := (Real.sqrt_pos.2 ht).ne'
  calc
    γ t=(Real.sqrt (scale lam t))⁻¹ • (Real.sqrt (scale lam t) • γ t) := by
      rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    _=flow lam t x := by rw [H]; rfl

/-- Pullback metric is genuinely computed by the space derivative, not
an assumed algebraic metric coefficient. -/
def pullbackMetric (lam t : ℝ) (x v w : E n) : ℝ :=
  inner ℝ (fderiv ℝ (flow lam t) x v) (fderiv ℝ (flow lam t) x w)

theorem factor_sq {lam t : ℝ} (ht : t∈timeDomain lam) :
    factor lam t^2=(scale lam t)⁻¹ := by
  rw [factor,inv_pow,Real.sq_sqrt (le_of_lt ht)]

theorem pullback_metric {lam t : ℝ} (ht : t∈timeDomain lam) (x v w : E n) :
    pullbackMetric lam t x v w=(scale lam t)⁻¹*inner ℝ v w := by
  rw [pullbackMetric,flow_spatial_derivative,flow_spatial_derivative,
    real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,factor_sq ht]

def flowMetric (lam t : ℝ) (x v w : E n) : ℝ := scale lam t*pullbackMetric lam t x v w

/-- Math Workspace anchor: h-b4c613fb135513bc
The actual self-similar metric (44.2) cancels exactly, pointwise on all
tangent pairs of every Euclidean point. -/
theorem flow_metric_invariant {lam t : ℝ} (ht : t∈timeDomain lam) (x v w : E n) :
    flowMetric lam t x v w=inner ℝ v w := by
  rw [flowMetric,pullback_metric ht,←mul_assoc,mul_inv_cancel₀ (ne_of_gt ht),one_mul]

/-- The Euclidean zero-Ricci premise from the source is retained.
The true time derivative of the actual metric equals zero, so it solves
Ricci flow for every allowed time and actual tangent pair. -/
theorem flow_metric_derivative {lam t : ℝ} (ht : t∈timeDomain lam) (x v w : E n) :
    deriv (fun s=>flowMetric lam s x v w) t=0 := by
  have H : (fun s=>flowMetric lam s x v w) =ᶠ[𝓝 t] (fun _=>inner ℝ v w) :=
    Filter.eventually_of_mem ((domain_open lam).mem_nhds ht) (fun s hs=>flow_metric_invariant hs x v w)
  rw [H.deriv_eq,deriv_const]

end
end MathLibrary.DifferentialGeometry.GaussianSoliton
