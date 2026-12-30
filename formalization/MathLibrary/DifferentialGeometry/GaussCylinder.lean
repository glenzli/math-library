import MathLibrary.DifferentialGeometry.FlatHyperplane
import MathLibrary.DifferentialGeometry.CylinderShape

namespace MathLibrary.DifferentialGeometry.GaussCylinder
open Set Module
open scoped Topology InnerProductSpace RealInnerProductSpace ContDiff Real BigOperators

noncomputable section
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.CurvatureExamples
  (vec3 vec3_0 vec3_1 vec3_2 cylinderRaw cylinderRaw_smooth)
open MathLibrary.DifferentialGeometry.CylinderShape
  (axisZ radial azimuth radial_unit azimuth_unit axis_unit frame_pairings raw_derivative_frame
    normal_param normal_fderiv horizontal horizontal_azimuth horizontal_axis)

abbrev Space := EuclideanSpace ℝ (Fin 3)

def basis0 : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
def basis1 : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 1

theorem basis_expansion (w : Plane) : w=w 0 • basis0+w 1 • basis1 := by
  ext j
  fin_cases j <;> simp [basis0,basis1,EuclideanSpace.basisFun_apply,PiLp.smul_apply,smul_eq_mul]

theorem plane_inner (w z : Plane) : ⟪w,z⟫_ℝ=w 0*z 0+w 1*z 1 := by
  change (∑ i : Fin 2,z i*star (w i))=_
  simp [Fin.sum_univ_two]
  ring

/-- The actual linear coordinate map taking the source (u,v) to
the previously verified cylinder coordinates (v,u/R). -/
def reparam (R : ℝ) : Plane→L[ℝ] Plane :=
  (EuclideanSpace.proj (1:Fin 2) : Plane→L[ℝ] ℝ).smulRight basis0+
    ((R⁻¹ • EuclideanSpace.proj (0:Fin 2) : Plane→L[ℝ] ℝ)).smulRight basis1

theorem reparam_read (R : ℝ) (w : Plane) : reparam R w=w 1 • basis0+(w 0/R) • basis1 := by
  unfold reparam
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm (w 0)]
  rfl

theorem reparam_zero (R : ℝ) (w : Plane) : reparam R w 0=w 1 := by
  rw [reparam_read]
  simp [basis0,basis1,EuclideanSpace.basisFun_apply,PiLp.smul_apply,smul_eq_mul]

theorem reparam_one (R : ℝ) (w : Plane) : reparam R w 1=w 0/R := by
  rw [reparam_read]
  simp [basis0,basis1,EuclideanSpace.basisFun_apply,PiLp.smul_apply,smul_eq_mul]

/-- The exact source immersion F(u,v)=(R cos(u/R),R sin(u/R),v). -/
def F (R : ℝ) (w : Plane) : Space := cylinderRaw R (reparam R w)

theorem F_read (R : ℝ) (w : Plane) :
    F R w=vec3 (R*Real.cos (w 0/R)) (R*Real.sin (w 0/R)) (w 1) := by
  rw [F,cylinderRaw,reparam_zero,reparam_one]

theorem F_smooth (R : ℝ) : ContDiff ℝ ∞ (F R) :=
  (cylinderRaw_smooth R).comp (reparam R).contDiff

theorem F_derivative (R : ℝ) (w : Plane) :
    fderiv ℝ (F R) w=(fderiv ℝ (cylinderRaw R) (reparam R w)).comp (reparam R) := by
  have H := ((cylinderRaw_smooth R).differentiable (by simp) (reparam R w)).hasFDerivAt.comp w
    (reparam R).hasFDerivAt
  exact H.fderiv

theorem F_derivative_read {R : ℝ} (hR : 0<R) (w z : Plane) :
    fderiv ℝ (F R) w z=z 0 • azimuth (reparam R w)+z 1 • axisZ := by
  rw [F_derivative,ContinuousLinearMap.comp_apply,reparam_read R z,map_add,map_smul,map_smul]
  obtain ⟨H₀,H₁⟩ := raw_derivative_frame R (reparam R w)
  change fderiv ℝ (cylinderRaw R) (reparam R w) basis0=axisZ at H₀
  change fderiv ℝ (cylinderRaw R) (reparam R w) basis1=R • azimuth (reparam R w) at H₁
  rw [H₀,H₁,smul_smul,div_mul_cancel₀ _ hR.ne',add_comm]

theorem F_coordinate_derivatives {R : ℝ} (hR : 0<R) (w : Plane) :
    fderiv ℝ (F R) w basis0=azimuth (reparam R w) ∧
    fderiv ℝ (F R) w basis1=axisZ := by
  rw [F_derivative_read hR,F_derivative_read hR]
  simp [basis0,basis1,EuclideanSpace.basisFun_apply]

/-- The actual pullback Euclidean metric is the given flat metric
for all tangent vectors: global isometric immersion. -/
theorem F_isometric {R : ℝ} (hR : 0<R) (w a b : Plane) :
    ⟪fderiv ℝ (F R) w a,fderiv ℝ (F R) w b⟫_ℝ=⟪a,b⟫_ℝ := by
  let q := reparam R w
  have haa : ⟪azimuth q,azimuth q⟫_ℝ=1 := by
    rw [real_inner_self_eq_norm_sq,azimuth_unit,one_pow]
  have hzz : ⟪axisZ,axisZ⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,axis_unit,one_pow]
  have haz : ⟪azimuth q,axisZ⟫_ℝ=0 := by rw [real_inner_comm]; exact (frame_pairings q).2.2
  have hza := (frame_pairings q).2.2
  rw [F_derivative_read hR,F_derivative_read hR,plane_inner]
  change ⟪a 0 • azimuth q+a 1 • axisZ,b 0 • azimuth q+b 1 • axisZ⟫_ℝ=_
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    haa,hzz,haz,hza]
  ring

theorem F_immersion {R : ℝ} (hR : 0<R) (w : Plane) :
    Function.Injective (fderiv ℝ (F R) w) := by
  intro a b h
  have hzero : fderiv ℝ (F R) w (a-b)=0 := by rw [map_sub,h,sub_self]
  have H := F_isometric hR w (a-b) (a-b)
  rw [hzero,inner_zero_left] at H
  exact sub_eq_zero.mp (inner_self_eq_zero.mp H.symm)

/-- Genuine outward radial unit normal along the source immersion. -/
def nu (R : ℝ) (w : Plane) : Space := CylinderShape.normal R (F R w)

theorem nu_read {R : ℝ} (hR : 0<R) (w : Plane) :
    nu R w=vec3 (Real.cos (w 0/R)) (Real.sin (w 0/R)) 0 := by
  rw [nu,F,normal_param hR,radial,reparam_one]

theorem nu_smooth (R : ℝ) : ContDiff ℝ ∞ (nu R) :=
  (CylinderShape.normal R).contDiff.comp (F_smooth R)

theorem nu_unit {R : ℝ} (hR : 0<R) (w : Plane) : ‖nu R w‖=1 := by
  rw [nu,F,normal_param hR,radial_unit]

theorem nu_orthogonal {R : ℝ} (hR : 0<R) (w z : Plane) :
    ⟪nu R w,fderiv ℝ (F R) w z⟫_ℝ=0 := by
  rw [nu,F,normal_param hR,F_derivative_read hR,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,
    (frame_pairings (reparam R w)).2.1,(frame_pairings (reparam R w)).1]
  ring

theorem nu_derivative {R : ℝ} (hR : 0<R) (w z : Plane) :
    fderiv ℝ (nu R) w z=(z 0/R) • azimuth (reparam R w) := by
  have H := (CylinderShape.normal R).hasFDerivAt.comp w
    ((F_smooth R).differentiable (by simp) w).hasFDerivAt
  have HH : fderiv ℝ (nu R) w=(CylinderShape.normal R).comp (fderiv ℝ (F R) w) := H.fderiv
  rw [HH,ContinuousLinearMap.comp_apply,F_derivative_read hR,map_add,map_smul,map_smul]
  have HA : CylinderShape.normal R (azimuth (reparam R w))=R⁻¹ • azimuth (reparam R w) := by
    rw [CylinderShape.normal,ContinuousLinearMap.smul_apply,horizontal_azimuth]
  have HZ : CylinderShape.normal R axisZ=0 := by
    rw [CylinderShape.normal,ContinuousLinearMap.smul_apply,horizontal_axis,smul_zero]
  rw [HA,HZ,smul_zero,add_zero,smul_smul,div_eq_mul_inv]

/-- True fixed diagonal shape operator on the source plane (u,v). -/
def S (R : ℝ) : Plane→L[ℝ] Plane :=
  ((-R⁻¹) • (EuclideanSpace.proj (0:Fin 2) : Plane→L[ℝ] ℝ)).smulRight basis0

theorem S_read (R : ℝ) (z : Plane) : S R z=(-R⁻¹*z 0) • basis0 := rfl

theorem S_coordinate_read (R : ℝ) (z : Plane) :
    S R z 0= -R⁻¹*z 0 ∧ S R z 1=0 := by
  rw [S_read]
  simp [basis0,EuclideanSpace.basisFun_apply,PiLp.smul_apply,smul_eq_mul]

theorem S_principal (R : ℝ) : S R basis0=(-R⁻¹) • basis0 ∧ S R basis1=0 := by
  rw [S_read,S_read]
  simp [basis0,basis1,EuclideanSpace.basisFun_apply]

/-- The negative true normal derivative is the differential of F
applied to precisely the prescribed shape on every tangent vector. -/
theorem actual_shape {R : ℝ} (hR : 0<R) (w z : Plane) :
    -(fderiv ℝ (nu R) w z)=fderiv ℝ (F R) w (S R z) := by
  rw [nu_derivative hR,F_derivative_read hR,(S_coordinate_read R z).1,(S_coordinate_read R z).2,
    zero_smul,add_zero,←neg_smul,div_eq_mul_inv]
  congr 1
  ring

def secondFundamental (R : ℝ) (a b : Plane) : ℝ := ⟪S R a,b⟫_ℝ

theorem secondFundamental_read (R : ℝ) (a b : Plane) :
    secondFundamental R a b=(-R⁻¹)*a 0*b 0 := by
  rw [secondFundamental,plane_inner,(S_coordinate_read R a).1,(S_coordinate_read R a).2,zero_mul,add_zero]

theorem S_self_adjoint (R : ℝ) (a b : Plane) : ⟪S R a,b⟫_ℝ=⟪a,S R b⟫_ℝ := by
  have H : ⟪a,S R b⟫_ℝ=⟪S R b,a⟫_ℝ := real_inner_comm _ _
  rw [H]
  change secondFundamental R a b=secondFundamental R b a
  rw [secondFundamental_read,secondFundamental_read]
  ring

/-- Actual flat Levi-Civita directional derivative in the source
Cartesian chart; use the exact differential commutator for C² fields. -/
def connection (Y : Plane→Plane) (x X : Plane) : Plane := fderiv ℝ Y x X

def baseCurvature (Z X Y : Plane→Plane) (x : Plane) : Plane :=
  connection (fun y=>connection Z y (Y y)) x (X x)-
    connection (fun y=>connection Z y (X y)) x (Y x)-
      connection Z x (VectorField.lieBracket ℝ X Y x)

theorem baseCurvature_zero (Z X Y : Plane→Plane) (x : Plane)
    (hZ : ContDiffAt ℝ 2 Z x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    baseCurvature Z X Y x=0 := by
  unfold baseCurvature connection
  have H := VectorField.fderiv_apply_lieBracket hZ (by simp) hY hX
  exact sub_eq_zero.mpr H.symm

theorem gauss_rhs_zero (R : ℝ) (X Y Z : Plane) :
    secondFundamental R Y Z • S R X-secondFundamental R X Z • S R Y=0 := by
  rw [secondFundamental_read,secondFundamental_read,S_read,S_read,smul_smul,smul_smul]
  module

theorem gauss (R : ℝ) (Z X Y : Plane→Plane) (x : Plane)
    (hZ : ContDiffAt ℝ 2 Z x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    baseCurvature Z X Y x=
      secondFundamental R (Y x) (Z x) • S R (X x)-
      secondFundamental R (X x) (Z x) • S R (Y x) := by
  rw [baseCurvature_zero Z X Y x hZ hX hY,gauss_rhs_zero]

def covShape (R : ℝ) (Y : Plane→Plane) (x X : Plane) : Plane :=
  connection (fun z=>S R (Y z)) x X-S R (connection Y x X)

theorem covShape_zero (R : ℝ) (Y : Plane→Plane) (x X : Plane) (hY : DifferentiableAt ℝ Y x) :
    covShape R Y x X=0 := by
  have H := (S R).hasFDerivAt.comp x hY.hasFDerivAt
  have HH : fderiv ℝ (fun z=>S R (Y z)) x=(S R).comp (fderiv ℝ Y x) := H.fderiv
  rw [covShape,connection,connection,HH,ContinuousLinearMap.comp_apply,sub_self]

theorem codazzi (R : ℝ) (X Y : Plane→Plane) (x : Plane)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    covShape R Y x (X x)=covShape R X x (Y x) := by
  rw [covShape_zero R Y x (X x) hY,covShape_zero R X x (Y x) hX]

/-- The original concrete map is globally smooth and immersed,
but its circumferential coordinate is actually periodic. -/
theorem F_periodic {R : ℝ} (hR : 0<R) (u v : ℝ) :
    F R (planePoint (u+2*π*R) v)=F R (planePoint u v) := by
  rw [F_read,F_read]
  have H : (u+2*π*R)/R=u/R+2*π := by field_simp [hR.ne']
  have C (x y : ℝ) : planePoint x y 0=x ∧ planePoint x y 1=y := by
    simp [planePoint,planeSingle]
  rw [(C _ _).1,(C _ _).1,(C _ _).2,(C _ _).2,H,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem F_not_injective {R : ℝ} (hR : 0<R) : ¬Function.Injective (F R) := by
  intro H
  have h := H (F_periodic hR 0 0)
  have H0 := congrArg (fun w : Plane=>w 0) h
  simp [planePoint,planeSingle] at H0
  nlinarith [Real.pi_pos,hR,mul_pos Real.pi_pos hR]

/-- Math Workspace anchor: h-7736ef3a0a684885
The source data truly satisfy Gauss-Codazzi; the concrete prescribed
circular cylinder is globally smooth and an isometric immersion,
with the actual outward normal and given diagonal shape. -/
theorem original_example {R : ℝ} (hR : 0<R) (w a b : Plane) :
    F R w=vec3 (R*Real.cos (w 0/R)) (R*Real.sin (w 0/R)) (w 1) ∧
    ⟪fderiv ℝ (F R) w a,fderiv ℝ (F R) w b⟫_ℝ=⟪a,b⟫_ℝ ∧
    Function.Injective (fderiv ℝ (F R) w) ∧ ‖nu R w‖=1 ∧
    ⟪nu R w,fderiv ℝ (F R) w a⟫_ℝ=0 ∧
    -(fderiv ℝ (nu R) w a)=fderiv ℝ (F R) w (S R a) ∧
    S R basis0=(-R⁻¹) • basis0 ∧ S R basis1=0 ∧ ¬Function.Injective (F R) :=
  ⟨F_read R w,F_isometric hR w a b,F_immersion hR w,nu_unit hR w,
    nu_orthogonal hR w a,actual_shape hR w a,(S_principal R).1,(S_principal R).2,F_not_injective hR⟩

end
end MathLibrary.DifferentialGeometry.GaussCylinder
