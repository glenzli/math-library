import MathLibrary.DifferentialGeometry.ConformalCurvature
import MathLibrary.DifferentialGeometry.CigarGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MathLibrary.DifferentialGeometry.CigarConformal
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.ConformalCurvature
open MathLibrary.DifferentialGeometry.GeodesicConformalCircle (scaleMetric scale_matrix scaledTensor scaledTensor_reading)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "U" => flatDomain 2
local notation "P" => ↥U

def den (a : ℝ) (p : Plane) : ℝ := 1+a^2*((p 0)^2+(p 1)^2)
theorem den_pos (a : ℝ) (p : Plane) : 0<den a p := by unfold den; positivity
theorem den_smooth (a : ℝ) : ContDiff ℝ ∞ (den a) := by unfold den; fun_prop
theorem den_radius (a : ℝ) (p : Plane) : den a p=1+a^2*‖p‖^2 := by
  rw [den,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

/-- Actual half of log F, used to instantiate the verified intrinsic
conformal curvature theorem K=-e^(-2u) Δu. -/
def rawHalf (a : ℝ) (p : Plane) : ℝ := -(1/2:ℝ)*Real.log (den a p)
theorem rawHalf_smooth (a : ℝ) : ContDiff ℝ ∞ (rawHalf a) :=
  contDiff_const.mul ((den_smooth a).log fun p=>(den_pos a p).ne')
def halfLogWeight (a : ℝ) : Scalar U :=
  ⟨fun p=>rawHalf a (p:Plane),(rawHalf_smooth a).contMDiff.comp contMDiff_subtype_val⟩

theorem den_derivative (a : ℝ) (p w : Plane) :
    fderiv ℝ (den a) p w=2*a^2*(p 0*w 0+p 1*w 1) := by
  let pr0 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 1
  have H₀ := (pr0.hasFDerivAt (x:=p)).pow 2
  have H₁ := (pr1.hasFDerivAt (x:=p)).pow 2
  have H := ((H₀.add H₁).const_mul (a^2)).const_add (1:ℝ)
  change HasFDerivAt (den a) _ p at H
  rw [H.fderiv]
  simp [pr0,pr1,nsmul_eq_mul]
  ring

theorem rawHalf_derivative (a : ℝ) (p w : Plane) :
    fderiv ℝ (rawHalf a) p w= -a^2*(p 0*w 0+p 1*w 1)/den a p := by
  have Hd : DifferentiableAt ℝ (den a) p := (den_smooth a).differentiable (by simp) p
  have H := (Hd.hasFDerivAt.log (den_pos a p).ne').const_mul (-(1/2:ℝ))
  change HasFDerivAt (rawHalf a) _ p at H
  rw [H.fderiv]
  simp [den_derivative,smul_eq_mul]
  ring

def rawFirst (a : ℝ) (i : Fin 2) (p : Plane) : ℝ := -a^2*p i/den a p

theorem rawHalf_partial (a : ℝ) (p : Plane) (i : Fin 2) :
    fderiv ℝ (rawHalf a) p (EuclideanSpace.basisFun (Fin 2) ℝ i)=rawFirst a i p := by
  rw [rawHalf_derivative,rawFirst]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem half_partial (a : ℝ) (p : P) (i : Fin 2) :
    partialD i (halfLogWeight a) p=rawFirst a i (p:Plane) := by
  have H : chartFunction (halfLogWeight a)=rawHalf a := by
    funext q
    rw [chartFunction_flat]
    rfl
  change fderiv ℝ (chartFunction (halfLogWeight a)) (p:Plane) _=_
  rw [H,rawHalf_partial]

theorem raw_second (a : ℝ) (p : Plane) (i : Fin 2) :
    fderiv ℝ (rawFirst a i) p (EuclideanSpace.basisFun (Fin 2) ℝ i)=
      -a^2/den a p+2*a^4*(p i)^2/(den a p)^2 := by
  let pr : Plane→L[ℝ] ℝ := EuclideanSpace.proj i
  have H₀ := pr.hasFDerivAt (x:=p) |>.const_mul (-a^2)
  have Hd : DifferentiableAt ℝ (den a) p := (den_smooth a).differentiable (by simp) p
  have H₁ := (hasDerivAt_inv (den_pos a p).ne').comp_hasFDerivAt p Hd.hasFDerivAt
  have H := H₀.mul H₁
  have HE : (fun q=> -a^2*pr q*(den a q)⁻¹)=rawFirst a i := by
    funext q
    simp [pr,rawFirst,div_eq_mul_inv]
  change HasFDerivAt (fun q=> -a^2*pr q*(den a q)⁻¹) _ p at H
  rw [HE] at H
  rw [H.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,den_derivative]
  fin_cases i <;> simp [pr,EuclideanSpace.basisFun_apply] <;> ring

theorem half_second (a : ℝ) (p : P) (i : Fin 2) :
    partialD i (partialD i (halfLogWeight a)) p=
      -a^2/den a (p:Plane)+2*a^4*((p:Plane) i)^2/(den a (p:Plane))^2 := by
  have H : chartFunction (partialD i (halfLogWeight a))=rawFirst a i := by
    funext q
    rw [chartFunction_flat,half_partial]
  change fderiv ℝ (chartFunction (partialD i (halfLogWeight a))) (p:Plane) _=_
  rw [H,raw_second]

theorem half_laplace (a : ℝ) (p : P) :
    laplace (halfLogWeight a) p= -2*a^2/(den a (p:Plane))^2 := by
  change partialD 0 (partialD 0 (halfLogWeight a)) p+partialD 1 (partialD 1 (halfLogWeight a)) p=_
  rw [half_second,half_second]
  field_simp [(den_pos a (p:Plane)).ne']
  unfold den
  ring

theorem weight_read (a : ℝ) (p : P) :
    conformalWeight (halfLogWeight a) p=1/den a (p:Plane) := by
  simp only [conformalWeight,expScalar_apply,ContMDiffMap.coe_smul,Pi.smul_apply,smul_eq_mul]
  change Real.exp (2*(-(1/2:ℝ)*Real.log (den a (p:Plane))))=_
  rw [show 2*(-(1/2:ℝ)*Real.log (den a (p:Plane)))= -Real.log (den a (p:Plane)) by ring,
    Real.exp_neg,Real.exp_log (den_pos _ _),one_div]

/-- The genuine smooth function log F is twice the actual half-log
used for the LC curvature theorem, not a supplied Laplacian. -/
def logWeight (a : ℝ) : Scalar U := (2:ℝ) • halfLogWeight a
theorem logWeight_read (a : ℝ) (p : P) : logWeight a p=Real.log (conformalWeight (halfLogWeight a) p) := by
  rw [weight_read,one_div,Real.log_inv]
  change 2*(-(1/2:ℝ)*Real.log (den a (p:Plane)))=_
  ring

theorem logWeight_laplace (a : ℝ) (p : P) :
    laplace (logWeight a) p= -4*a^2/(den a (p:Plane))^2 := by
  have H : laplace (logWeight a)=(2:ℝ) • laplace (halfLogWeight a) := by
    simp [laplace,logWeight,partial_smul,smul_add]
  rw [H]
  change 2*laplace (halfLogWeight a) p=_
  rw [half_laplace]
  ring

/-- Actual positive smooth metric of original (45.6) on the entire
Euclidean plane, including the origin. -/
def metric (a : ℝ) : Metric U :=
  scaleMetric (flatMetric 2) (conformalWeight (halfLogWeight a)) (conformalWeight_pos _)

theorem metric_actual (a : ℝ) (p : P) (v w : Tangent Plane p) :
    (metric a).bilinear p v w=(1/(1+a^2*‖(p:Plane)‖^2))*(flatMetric 2).bilinear p v w := by
  change scaledTensor (flatMetric 2) (conformalWeight (halfLogWeight a)) p v w=_
  rw [scaledTensor_reading,weight_read,den_radius]

theorem metric_conformal (a : ℝ) : IsConformal (metric a) (halfLogWeight a) := by
  intro i j
  rw [metric,scale_matrix,metricMatrix_apply,flat_metric_coeff]
  split_ifs <;> simp

theorem metric_gauss (a : ℝ) (p : P) :
    sectionalCurvature (metric a) p (wholeSection p rfl)=2*a^2/(1+a^2*‖(p:Plane)‖^2) := by
  rw [conformal_gauss_curvature (metric a) (halfLogWeight a) (metric_conformal a),
    half_laplace,weight_read,←den_radius]
  field_simp [(den_pos a (p:Plane)).ne']

/-- The exact form K=−(2F)⁻¹ Δ₀ log F of the source's Euclidean
conformal formula on the actual metric, at every point. -/
theorem metric_gauss_log (a : ℝ) (p : P) :
    sectionalCurvature (metric a) p (wholeSection p rfl)=
    -(laplace (logWeight a) p)/(2*conformalWeight (halfLogWeight a) p) := by
  rw [metric_gauss,logWeight_laplace,weight_read,←den_radius]
  field_simp [(den_pos a (p:Plane)).ne']; ring

/-- Explicit radial calculation required by the paired answer; at the
origin we use the Cartesian computation above, no division by zero. -/
def radialDen (a r : ℝ) : ℝ := 1+a^2*r^2
theorem radialDen_pos (a r : ℝ) : 0<radialDen a r := by unfold radialDen; positivity

def radialLog (a r : ℝ) : ℝ := -Real.log (radialDen a r)

theorem radialDen_hasDeriv (a r : ℝ) :
    HasDerivAt (radialDen a) (2*a^2*r) r := by
  have H := (((hasDerivAt_id' r).pow 2).const_mul (a^2)).const_add 1
  convert H using 1; ring

theorem radialLog_first (a : ℝ) :
    deriv (radialLog a)=(fun r=> -2*a^2*r/radialDen a r) := by
  funext r
  have H:=((Real.hasDerivAt_log (radialDen_pos a r).ne').comp r (radialDen_hasDeriv a r)).neg
  change HasDerivAt (radialLog a) _ r at H
  rw [H.deriv]
  ring

theorem radialLog_second (a r : ℝ) :
    deriv (deriv (radialLog a)) r=
      -2*a^2/radialDen a r+4*a^4*r^2/(radialDen a r)^2 := by
  rw [radialLog_first]
  have H:=((hasDerivAt_id' r).const_mul (-2*a^2)).div
    (radialDen_hasDeriv a r) (radialDen_pos a r).ne'
  change HasDerivAt (fun x=> -2*a^2*x/radialDen a x) _ r at H
  rw [H.deriv]
  field_simp [(radialDen_pos a r).ne']; ring

theorem radial_laplace (a : ℝ) {r : ℝ} (hr : 0<r) :
    deriv (deriv (radialLog a)) r+r⁻¹*deriv (radialLog a) r=
    -4*a^2/(radialDen a r)^2 := by
  rw [radialLog_second,radialLog_first]
  field_simp [hr.ne',(radialDen_pos a r).ne']
  unfold radialDen
  ring

theorem radial_cartesian_match (a : ℝ) (p : P) (hp : 0<‖(p:Plane)‖) :
    laplace (logWeight a) p=
    deriv (deriv (radialLog a)) ‖(p:Plane)‖+‖(p:Plane)‖⁻¹*deriv (radialLog a) ‖(p:Plane)‖ := by
  rw [logWeight_laplace,radial_laplace a hp,den_radius,radialDen]

/-- Exact comparison with the independently calculated polar K, using
the source's real sinh radial coordinate relation (45.6). -/
theorem polar_curvature_match {a : ℝ} (ha : 0<a) (ρ : ℝ) :
    2*a^2/(1+a^2*(Real.sinh (a*ρ)/a)^2)=CigarGeometry.gauss a ρ := by
  have H : a*(Real.sinh (a*ρ)/a)=Real.sinh (a*ρ) := by field_simp [ha.ne']
  rw [←mul_pow,H,CigarGeometry.gauss,show 1+(Real.sinh (a*ρ))^2=(Real.cosh (a*ρ))^2 by
    linarith [Real.cosh_sq_sub_sinh_sq (a*ρ)]]

/-- Ex45.3 complete source reading: actual LC sectional curvature of
the explicit Cartesian cigar, its radial formula including the origin
and agreement with the independently determined polar curvature. -/
theorem cigar_conformal_curvature {a : ℝ} (ha : 0<a) (p : P) :
    sectionalCurvature (metric a) p (wholeSection p rfl)=
      2*a^2/(1+a^2*‖(p:Plane)‖^2) ∧
    (∀ ρ : ℝ,‖(p:Plane)‖=Real.sinh (a*ρ)/a →
      sectionalCurvature (metric a) p (wholeSection p rfl)=CigarGeometry.gauss a ρ) := by
  refine ⟨metric_gauss a p,?_⟩
  intro ρ H
  rw [metric_gauss,H,polar_curvature_match ha]

end
end MathLibrary.DifferentialGeometry.CigarConformal
