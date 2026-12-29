import MathLibrary.DifferentialGeometry.ConformalCurvature
import MathLibrary.DifferentialGeometry.RiemannianDistance
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MathLibrary.DifferentialGeometry.AffineConformal
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Real InnerProductSpace
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.VariationCurvature (targetCoordinate targetCoordinate_partial)
open MathLibrary.DifferentialGeometry.ConformalCurvature
open MathLibrary.DifferentialGeometry.GeodesicConformalCircle (scaleMetric scale_matrix scaledTensor scaledTensor_reading)
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)

noncomputable section
local notation "Plane" => Euclidean 2
local notation "U" => flatDomain 2
local notation "P" => ↥U

/-- The genuine smooth linear potential on the entire open Euclidean plane. -/
def potential (a b : ℝ) : Scalar U :=
  a • targetCoordinate 0+b • targetCoordinate 1

theorem potential_read (a b : ℝ) (p : P) :
    potential a b p=a*(p:Plane) 0+b*(p:Plane) 1 := rfl

theorem partial_potential (a b : ℝ) (i : Fin 2) :
    partialD i (potential a b)=if i=0 then a • 1 else b • 1 := by
  rw [potential,partial_add,partial_smul,partial_smul,targetCoordinate_partial,targetCoordinate_partial]
  fin_cases i <;> simp

theorem laplace_potential (a b : ℝ) : laplace (potential a b)=0 := by
  rw [laplace,partial_potential,partial_potential]
  simp [partial_smul]

def affineMetric (a b : ℝ) : Metric U :=
  scaleMetric (flatMetric 2) (conformalWeight (potential a b))
    (conformalWeight_pos (potential a b))

theorem affine_conformal (a b : ℝ) : IsConformal (affineMetric a b) (potential a b) := by
  intro i j
  rw [affineMetric,scale_matrix,metricMatrix_apply,flat_metric_coeff]
  split_ifs <;> simp

theorem affine_gauss (a b : ℝ) (p : P) :
    sectionalCurvature (affineMetric a b) p (wholeSection p rfl)=0 := by
  rw [conformal_gauss_curvature (affineMetric a b) (potential a b) (affine_conformal a b),
    laplace_potential]
  simp

/-- Concrete Cartesian identification of the actual real Euclidean plane
with the complex line, preserving its ordinary metric. -/
def planeComplex : Plane≃ₗ[ℝ]ℂ where
  toFun p := (p 0:ℂ)+(p 1:ℂ)*Complex.I
  invFun z := planePoint z.re z.im
  left_inv p := by ext i; fin_cases i <;> simp [planePoint,planeSingle,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  right_inv z := by
    apply Complex.ext <;> simp [planePoint,planeSingle]
  map_add' u v := by
    change ((u 0+v 0:ℝ):ℂ)+((u 1+v 1:ℝ):ℂ)*Complex.I=_
    push_cast
    ring
  map_smul' r v := by
    change ((r*v 0:ℝ):ℂ)+((r*v 1:ℝ):ℂ)*Complex.I=(r:ℂ)*((v 0:ℂ)+(v 1:ℂ)*Complex.I)
    push_cast
    ring

theorem plane_re (p : Plane) : (planeComplex p).re=p 0 := by
  simp [planeComplex,Complex.add_re,Complex.mul_re]
theorem plane_im (p : Plane) : (planeComplex p).im=p 1 := by
  simp [planeComplex,Complex.add_im,Complex.mul_im]

theorem plane_norm (p : Plane) : ‖planeComplex p‖=‖p‖ := by
  have H : ‖planeComplex p‖^2=‖p‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,plane_re,plane_im,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,pow_two]
  nlinarith [norm_nonneg (planeComplex p),norm_nonneg p]

theorem plane_inverse_norm (z : ℂ) : ‖planeComplex.symm z‖=‖z‖ := by
  simpa only [LinearEquiv.apply_symm_apply] using (plane_norm (planeComplex.symm z)).symm

def complexCL : Plane≃L[ℝ]ℂ := planeComplex.toContinuousLinearEquiv

def ζ (a b : ℝ) : ℂ := (a:ℂ)-(b:ℂ)*Complex.I

theorem ζ_ne (a b : ℝ) (h : a≠0 ∨ b≠0) : ζ a b≠0 := by
  intro H
  have H₀ := congrArg Complex.re H
  have H₁ := congrArg Complex.im H
  simp [ζ,Complex.sub_re,Complex.mul_re] at H₀
  simp [ζ,Complex.sub_im,Complex.mul_im] at H₁
  exact h.elim (fun ha=>ha H₀) (fun hb=>hb H₁)

theorem ζ_re_product (a b : ℝ) (p : Plane) :
    (ζ a b*planeComplex p).re=a*p 0+b*p 1 := by
  simp [ζ,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,plane_re,plane_im]

/-- Exactly the complex map requested by the paired solution. -/
def F (a b : ℝ) (z : ℂ) : ℂ := Complex.exp (ζ a b*z)/ζ a b

theorem F_smooth (a b : ℝ) : ContDiff ℂ ∞ (F a b) := by
  exact (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const _

theorem F_strict_deriv (a b : ℝ) (h : a≠0 ∨ b≠0) (z : ℂ) :
    HasStrictDerivAt (F a b) (Complex.exp (ζ a b*z)) z := by
  have H₁ : HasStrictDerivAt (fun w : ℂ=>ζ a b*w) (ζ a b) z := by
    simpa using (hasStrictDerivAt_id z).const_mul (ζ a b)
  have H := ((Complex.hasStrictDerivAt_exp (ζ a b*z)).comp z H₁).div_const (ζ a b)
  convert H using 1
  field_simp [ζ_ne a b h]

theorem F_derivative (a b : ℝ) (h : a≠0 ∨ b≠0) (z : ℂ) :
    deriv (F a b) z=Complex.exp (ζ a b*z) := (F_strict_deriv a b h z).hasDerivAt.deriv

theorem F_derivative_norm (a b : ℝ) (h : a≠0 ∨ b≠0) (p : Plane) :
    ‖deriv (F a b) (planeComplex p)‖=Real.exp (a*p 0+b*p 1) := by
  rw [F_derivative a b h,Complex.norm_exp,ζ_re_product]

/-- Actual open local homeomorphism, not simply a nonzero formal Jacobian. -/
def localF (a b : ℝ) (h : a≠0 ∨ b≠0) (z : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  ((F_strict_deriv a b h z).hasStrictFDerivAt_equiv (Complex.exp_ne_zero _)).toOpenPartialHomeomorph (F a b)

theorem localF_source (a b : ℝ) (h : a≠0 ∨ b≠0) (z : ℂ) :
    z∈(localF a b h z).source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

theorem localF_actual (a b : ℝ) (h : a≠0 ∨ b≠0) (z : ℂ) :
    (localF a b h z : ℂ→ℂ)=F a b :=
  HasStrictFDerivAt.toOpenPartialHomeomorph_coe _

theorem localF_inverse_smooth (a b : ℝ) (h : a≠0 ∨ b≠0) (z w : ℂ)
    (hw : w∈(localF a b h z).target) :
    ContDiffAt ℂ ∞ (localF a b h z).symm w := by
  let L := localF a b h z
  apply L.contDiffAt_symm_deriv (Complex.exp_ne_zero (ζ a b*(L.symm w))) hw
  · rw [show (L:ℂ→ℂ)=F a b from localF_actual a b h z]
    exact (F_strict_deriv a b h (L.symm w)).hasDerivAt
  · rw [show (L:ℂ→ℂ)=F a b from localF_actual a b h z]
    exact (F_smooth a b).contDiffAt

def period (a b : ℝ) : ℂ := (2*Real.pi*Complex.I)/ζ a b

theorem period_ne (a b : ℝ) (h : a≠0 ∨ b≠0) : period a b≠0 := by
  apply div_ne_zero _ (ζ_ne a b h)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

theorem F_period (a b : ℝ) (h : a≠0 ∨ b≠0) (z : ℂ) :
    F a b (z+period a b)=F a b z := by
  have H : ζ a b*(z+period a b)=ζ a b*z+2*Real.pi*Complex.I := by
    dsimp [period]
    field_simp [ζ_ne a b h]
  rw [F,F,H,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem F_not_injective (a b : ℝ) (h : a≠0 ∨ b≠0) : ¬Function.Injective (F a b) := by
  intro hi
  have H := hi (F_period a b h 0)
  apply period_ne a b h
  simpa using H

/-- The same actual map expressed on the real plane, with its true
real Fréchet derivative. -/
def planeF (a b : ℝ) (p : Plane) : Plane :=
  planeComplex.symm (F a b (planeComplex p))

def planeD (a b : ℝ) (p : Plane) : Plane→L[ℝ]Plane :=
  complexCL.symm.toContinuousLinearMap.comp
    ((Complex.exp (ζ a b*complexCL p) • (1:ℂ→L[ℝ]ℂ)).comp complexCL.toContinuousLinearMap)

theorem F_real_smooth (a b : ℝ) : ContDiff ℝ ∞ (F a b) := by
  let L : ℂ→L[ℝ]ℂ := ζ a b • 1
  let M : ℂ→L[ℝ]ℂ := (ζ a b)⁻¹ • 1
  have H : ContDiff ℝ ∞ (fun z : ℂ=>M (Complex.exp (L z))) :=
    M.contDiff.comp ((Complex.contDiff_exp (𝕜:=ℝ)).comp L.contDiff)
  convert H using 1
  funext z
  change Complex.exp (ζ a b*z)/ζ a b=(ζ a b)⁻¹*Complex.exp (ζ a b*z)
  rw [div_eq_mul_inv,mul_comm]

theorem planeF_smooth (a b : ℝ) : ContDiff ℝ ∞ (planeF a b) :=
  complexCL.symm.contDiff.comp ((F_real_smooth a b).comp complexCL.contDiff)

theorem planeF_hasFDeriv (a b : ℝ) (h : a≠0 ∨ b≠0) (p : Plane) :
    HasFDerivAt (planeF a b) (planeD a b p) p :=
  complexCL.symm.toContinuousLinearMap.hasFDerivAt.comp p
    (((F_strict_deriv a b h (complexCL p)).hasDerivAt.complexToReal_fderiv).comp p complexCL.toContinuousLinearMap.hasFDerivAt)

/-- The real derivative is an actual invertible linear map wherever the
specified lambda is nonzero; this permits a genuine real local diffeomorphism. -/
def complexMultiply (c : ℂ) (hc : c≠0) : ℂ≃L[ℝ]ℂ :=
  (show ℂ≃ₗ[ℝ]ℂ from
    { toFun := fun z=>c*z
      invFun := fun z=>c⁻¹*z
      left_inv := by intro z; change c⁻¹*(c*z)=z; rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]
      right_inv := by intro z; change c*(c⁻¹*z)=z; rw [←mul_assoc,mul_inv_cancel₀ hc,one_mul]
      map_add' := mul_add c
      map_smul' := by
        intro r z
        change c*((r:ℂ)*z)=(r:ℂ)*(c*z)
        ring }).toContinuousLinearEquiv

def planeDEquiv (a b : ℝ) (p : Plane) : Plane≃L[ℝ]Plane :=
  (complexCL.trans (complexMultiply (Complex.exp (ζ a b*planeComplex p)) (Complex.exp_ne_zero _))).trans complexCL.symm

theorem planeDEquiv_actual (a b : ℝ) (p : Plane) :
    (planeDEquiv a b p : Plane→L[ℝ]Plane)=planeD a b p := by ext u; rfl

def realLocal (a b : ℝ) (h : a≠0 ∨ b≠0) (p : Plane) : OpenPartialHomeomorph Plane Plane :=
  ((planeF_smooth a b).contDiffAt).toOpenPartialHomeomorph (planeF a b)
    (show HasFDerivAt (planeF a b) (planeDEquiv a b p : Plane→L[ℝ]Plane) p by
      rw [planeDEquiv_actual]; exact planeF_hasFDeriv a b h p) (by simp)

theorem realLocal_source (a b : ℝ) (h : a≠0 ∨ b≠0) (p : Plane) : p∈(realLocal a b h p).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

theorem realLocal_actual (a b : ℝ) (h : a≠0 ∨ b≠0) (p : Plane) :
    (realLocal a b h p : Plane→Plane)=planeF a b := rfl

theorem realLocal_inverse_smooth (a b : ℝ) (h : a≠0 ∨ b≠0) (p q : Plane)
    (hq : q∈(realLocal a b h p).target) :
    ContDiffAt ℝ ∞ (realLocal a b h p).symm q := by
  let L := realLocal a b h p
  apply L.contDiffAt_symm (f₀':=planeDEquiv a b (L.symm q)) hq
  · rw [show (L:Plane→Plane)=planeF a b from realLocal_actual a b h p,planeDEquiv_actual]
    exact planeF_hasFDeriv a b h (L.symm q)
  · rw [show (L:Plane→Plane)=planeF a b from realLocal_actual a b h p]
    exact (planeF_smooth a b).contDiffAt

theorem planeD_read (a b : ℝ) (p u : Plane) :
    planeD a b p u=planeComplex.symm (Complex.exp (ζ a b*planeComplex p)*planeComplex u) := rfl

theorem planeD_norm (a b : ℝ) (p u : Plane) :
    ‖planeD a b p u‖=Real.exp (a*p 0+b*p 1)*‖u‖ := by
  rw [planeD_read,plane_inverse_norm,norm_mul,plane_norm,Complex.norm_exp,ζ_re_product]

theorem planeD_inner (a b : ℝ) (p u v : Plane) :
    inner ℝ (planeD a b p u) (planeD a b p v)=
      Real.exp (2*(a*p 0+b*p 1))*inner ℝ u v := by
  have H := norm_add_sq_real (planeD a b p u) (planeD a b p v)
  rw [←map_add,planeD_norm,planeD_norm,planeD_norm,mul_pow,mul_pow,mul_pow,norm_add_sq_real] at H
  rw [two_mul,Real.exp_add]
  nlinarith

def actualF (a b : ℝ) (p : P) : Plane := planeF a b (p:Plane)

theorem actualF_smooth (a b : ℝ) : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ (actualF a b) :=
  (planeF_smooth a b).contMDiff.comp contMDiff_subtype_val

def coordinateRead (p : P) : Tangent Plane p≃ₗ[ℝ]Plane :=
  coordinateLinearEquiv coordinates_mem (coordinates_source p)

theorem coordinate_read (p : P) (u : Tangent Plane p) (i : Fin 2) :
    coordinateRead p u i=flatDx i p u := by
  rw [flatDx_reading]
  unfold coordinateRead
  rw [←dx_component coordinates_mem (coordinates_source p) i u,dx,Basis.dualBasis_apply]
  rfl

theorem actualF_composition (a b : ℝ) : actualF a b ∘ (coordinates U).symm=planeF a b := by
  funext q
  have hq : q∈(coordinates U).target := by rw [coordinates_target]; simp [flatDomain]
  change planeF a b (((coordinates U).symm q:P):Plane)=planeF a b q
  congr 1
  exact (coordinates U).right_inv hq

theorem actualF_differential (a b : ℝ) (h : a≠0 ∨ b≠0) (p : P) (u : Tangent Plane p) :
    nativeTangentEquiv (actualF a b p) (differential (actualF a b) (actualF_smooth a b) u)=
      planeD a b (p:Plane) (coordinateRead p u) := by
  have H := differential_linear_coordinate_formula (actualF_smooth a b) coordinates_mem
    (coordinates_source p) (chart_mem_maximalAtlas (actualF a b p))
    (mem_chart_source Plane (actualF a b p)) u
  change nativeTangentEquiv (actualF a b p) (differential (actualF a b) (actualF_smooth a b) u)=
    fderiv ℝ (chartAt Plane (actualF a b p) ∘ actualF a b ∘ (coordinates U).symm)
      (p:Plane) (coordinateRead p u) at H
  rw [chartAt_self_eq,OpenPartialHomeomorph.refl_apply,Function.id_comp,actualF_composition,
    (planeF_hasFDeriv a b h (p:Plane)).fderiv] at H
  exact H

theorem flat_actual_inner (p : P) (u v : Tangent Plane p) :
    (flatMetric 2).bilinear p u v=inner ℝ (coordinateRead p u) (coordinateRead p v) := by
  change flatTensor p u v=_
  rw [flatTensor_reading,Fin.sum_univ_two,PiLp.inner_apply,Fin.sum_univ_two,
    coordinate_read,coordinate_read,coordinate_read,coordinate_read]
  simp only [flatDx_reading]
  change _=((tangentBasis p).repr v) 0*((tangentBasis p).repr u) 0+
    ((tangentBasis p).repr v) 1*((tangentBasis p).repr u) 1
  ring

/-- Actual pullback of the target Euclidean tangent pairing by the genuine
curve-class differential is exactly the conformal Riemannian tensor. -/
theorem actual_pullback_metric (a b : ℝ) (h : a≠0 ∨ b≠0) (p : P) (u v : Tangent Plane p) :
    @inner ℝ Plane _
      (nativeTangentEquiv (actualF a b p) (differential (actualF a b) (actualF_smooth a b) u):Plane)
      (nativeTangentEquiv (actualF a b p) (differential (actualF a b) (actualF_smooth a b) v):Plane)=
      (affineMetric a b).bilinear p u v := by
  rw [actualF_differential a b h,actualF_differential a b h,planeD_inner]
  change _=scaledTensor (flatMetric 2) (conformalWeight (potential a b)) p u v
  rw [MathLibrary.DifferentialGeometry.GeodesicConformalCircle.scaledTensor_reading,flat_actual_inner]
  rfl

theorem planeF_not_injective (a b : ℝ) (h : a≠0 ∨ b≠0) : ¬Function.Injective (planeF a b) := by
  intro H
  apply F_not_injective a b h
  intro x y hxy
  have hs := H (show planeF a b (planeComplex.symm x)=planeF a b (planeComplex.symm y) by
    simp only [planeF,LinearEquiv.apply_symm_apply,hxy])
  exact planeComplex.symm.injective hs

/-- Math Workspace anchor: h-2ea4c8f399a93ded
Exercise 24.2: actual flat affine conformal metric; the complex map gives
true real metric pullback and genuine smooth local inverses, but has
distinct points with identical image. -/
theorem exercise_24_2 (a b : ℝ) :
    (∀ p : P,sectionalCurvature (affineMetric a b) p (wholeSection p rfl)=0) ∧
    (a≠0 ∨ b≠0→
      (∀ z : ℂ, deriv (F a b) z=Complex.exp (ζ a b*z) ∧
        ∃ L : OpenPartialHomeomorph ℂ ℂ,z∈L.source ∧ (L:ℂ→ℂ)=F a b ∧
          ∀ w∈L.target,ContDiffAt ℂ ∞ L.symm w) ∧
      (∀ p : Plane, ∃ L : OpenPartialHomeomorph Plane Plane,p∈L.source ∧
        (L:Plane→Plane)=planeF a b ∧ ∀ q∈L.target,ContDiffAt ℝ ∞ L.symm q) ∧
      (∀ p : P,∀ u v : Tangent Plane p,
        @inner ℝ Plane _
          (nativeTangentEquiv (actualF a b p) (differential (actualF a b) (actualF_smooth a b) u):Plane)
          (nativeTangentEquiv (actualF a b p) (differential (actualF a b) (actualF_smooth a b) v):Plane)=
          (affineMetric a b).bilinear p u v) ∧
      ¬Function.Injective (planeF a b)) := by
  refine ⟨affine_gauss a b,fun h=>⟨?_,?_,actual_pullback_metric a b h,planeF_not_injective a b h⟩⟩
  · intro z
    exact ⟨F_derivative a b h z,localF a b h z,localF_source a b h z,localF_actual a b h z,
      localF_inverse_smooth a b h z⟩
  · intro p
    exact ⟨realLocal a b h p,realLocal_source a b h p,realLocal_actual a b h p,realLocal_inverse_smooth a b h p⟩

end
end MathLibrary.DifferentialGeometry.AffineConformal
