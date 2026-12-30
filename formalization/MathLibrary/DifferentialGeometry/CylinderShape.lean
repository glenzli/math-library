import MathLibrary.DifferentialGeometry.SidedTube

namespace MathLibrary.DifferentialGeometry.CylinderShape

open Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Topology Interval
open MathLibrary.DifferentialGeometry.CurvatureExamples
  (vec3 vec3_0 vec3_1 vec3_2 vec3_dot sphere_norm cylinderRaw cylinder_surface cylinder_raw_derivs cylinder_local_inverse cylinderRead longitudeDomain)
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (Space)

noncomputable section
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The actual straight circular cylinder in three-dimensional Euclidean
space, with no artificial caps or end surfaces. -/
def side (R : ℝ) : Set V := {x | x 0^2+x 1^2=R^2}

theorem param_mem (R : ℝ) (q : Plane) : cylinderRaw R q∈side R := cylinder_surface R q

theorem angle_exists (x y : ℝ) (h : x^2+y^2=1) :
    ∃ θ : ℝ, Real.cos θ=x ∧ Real.sin θ=y := by
  have hl : -1≤x := by nlinarith [sq_nonneg y]
  have hu : x≤1 := by nlinarith [sq_nonneg y]
  have hs : Real.sin (Real.arccos x)=|y| := by
    rw [Real.sin_arccos,show 1-x^2=y^2 by linarith,Real.sqrt_sq_eq_abs]
  by_cases hy : 0≤y
  · exact ⟨Real.arccos x,Real.cos_arccos hl hu,hs.trans (abs_of_nonneg hy)⟩
  · refine ⟨-Real.arccos x,?_,?_⟩
    · rw [Real.cos_neg,Real.cos_arccos hl hu]
    · rw [Real.sin_neg,hs,abs_of_neg (lt_of_not_ge hy),neg_neg]

theorem param_surj {R : ℝ} (hR : 0<R) (x : V) (hx : x∈side R) :
    ∃ q : Plane, cylinderRaw R q=x := by
  have hx' : x 0^2+x 1^2=R^2 := hx
  have H : (x 0/R)^2+(x 1/R)^2=1 := by
    field_simp [hR.ne']
    nlinarith
  obtain ⟨θ,hc,hs⟩ := angle_exists _ _ H
  refine ⟨planePoint (x 2) θ,?_⟩
  ext i
  fin_cases i
  · simp [cylinderRaw,planePoint,planeSingle,hc]
    field_simp [hR.ne']
  · simp [cylinderRaw,planePoint,planeSingle,hs]
    field_simp [hR.ne']
  · simp [cylinderRaw,planePoint,planeSingle]

def axisZ : V := vec3 0 0 1

def radial (q : Plane) : V := vec3 (Real.cos (q 1)) (Real.sin (q 1)) 0

def azimuth (q : Plane) : V := vec3 (-Real.sin (q 1)) (Real.cos (q 1)) 0

theorem radial_unit (q : Plane) : ‖radial q‖=1 := by
  exact sphere_norm ⟨radial q,by simp [radial,add_comm]⟩

theorem azimuth_unit (q : Plane) : ‖azimuth q‖=1 := by
  exact sphere_norm ⟨azimuth q,by simp [azimuth,Real.sin_sq_add_cos_sq]⟩

theorem axis_unit : ‖axisZ‖=1 := by
  exact sphere_norm ⟨axisZ,by simp [axisZ]⟩

theorem frame_pairings (q : Plane) :
    ⟪radial q,axisZ⟫_ℝ=0 ∧ ⟪radial q,azimuth q⟫_ℝ=0 ∧ ⟪axisZ,azimuth q⟫_ℝ=0 := by
  constructor
  · change ⟪vec3 (Real.cos (q 1)) (Real.sin (q 1)) 0,vec3 0 0 1⟫_ℝ=0
    rw [vec3_dot]
    ring
  · constructor
    · change ⟪vec3 (Real.cos (q 1)) (Real.sin (q 1)) 0,vec3 (-Real.sin (q 1)) (Real.cos (q 1)) 0⟫_ℝ=0
      rw [vec3_dot]
      ring
    · change ⟪vec3 0 0 1,vec3 (-Real.sin (q 1)) (Real.cos (q 1)) 0⟫_ℝ=0
      rw [vec3_dot]
      ring

def horizontal : V→L[ℝ] V :=
  ContinuousLinearMap.id ℝ V-(EuclideanSpace.proj (2:Fin 3) : V→L[ℝ] ℝ).smulRight axisZ

theorem horizontal_read (v : V) : horizontal v=vec3 (v 0) (v 1) 0 := by
  ext i
  fin_cases i <;> simp [horizontal,axisZ,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]

theorem horizontal_azimuth (q : Plane) : horizontal (azimuth q)=azimuth q := by
  rw [horizontal_read]
  simp [azimuth]

theorem horizontal_axis : horizontal axisZ=0 := by
  rw [horizontal_read]
  ext i
  fin_cases i <;> simp [axisZ]

/-- Math Workspace anchor: h-f4c70471bac8abbc
The actual exterior unit normal of a radius-R cylinder is the smooth
ambient horizontal projection divided by R, restricted to that surface. -/
def normal (R : ℝ) : V→L[ℝ] V := R⁻¹ • horizontal

theorem normal_param {R : ℝ} (hR : 0<R) (q : Plane) :
    normal R (cylinderRaw R q)=radial q := by
  rw [normal,ContinuousLinearMap.smul_apply,horizontal_read]
  ext i
  fin_cases i <;> simp [cylinderRaw,radial,PiLp.smul_apply,smul_eq_mul,hR.ne']

theorem normal_unit {R : ℝ} (hR : 0<R) (x : V) (hx : x∈side R) :
    ‖normal R x‖=1 := by
  obtain ⟨q,rfl⟩ := param_surj hR x hx
  rw [normal_param hR,radial_unit]

theorem normal_outward {R : ℝ} (hR : 0<R) (x : V) (hx : x∈side R) :
    ⟪normal R x,horizontal x⟫_ℝ=R := by
  obtain ⟨q,rfl⟩ := param_surj hR x hx
  rw [normal_param hR,horizontal_read]
  simp only [cylinderRaw,vec3_0,vec3_1,radial]
  rw [vec3_dot]
  calc
    _ = R*(Real.sin (q 1)^2+Real.cos (q 1)^2) := by ring
    _ = R := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem normal_fderiv (R : ℝ) (x v : V) :
    fderiv ℝ (normal R) x v=R⁻¹ • horizontal v := by
  rw [(normal R).hasFDerivAt.fderiv,normal,ContinuousLinearMap.smul_apply]

def shape (R : ℝ) (x : V) : V→L[ℝ] V := -fderiv ℝ (normal R) x

theorem shape_azimuth (R : ℝ) (x : V) (q : Plane) :
    shape R x (azimuth q)=(-R⁻¹) • azimuth q := by
  rw [shape,ContinuousLinearMap.neg_apply,normal_fderiv,horizontal_azimuth,neg_smul]

theorem shape_axis (R : ℝ) (x : V) : shape R x axisZ=0 := by
  rw [shape,ContinuousLinearMap.neg_apply,normal_fderiv,horizontal_axis,smul_zero,neg_zero]

theorem raw_derivative_frame (R : ℝ) (q : Plane) :
    fderiv ℝ (cylinderRaw R) q (EuclideanSpace.basisFun (Fin 2) ℝ 0)=axisZ ∧
    fderiv ℝ (cylinderRaw R) q (EuclideanSpace.basisFun (Fin 2) ℝ 1)=R • azimuth q := by
  obtain ⟨h0,h1⟩ := cylinder_raw_derivs R q
  refine ⟨h0,h1.trans ?_⟩
  ext i
  fin_cases i <;> simp [azimuth,PiLp.smul_apply,smul_eq_mul]

theorem tangent_frame {R : ℝ} (hR : 0<R) (q : Plane) :
    ⟪normal R (cylinderRaw R q),axisZ⟫_ℝ=0 ∧
    ⟪normal R (cylinderRaw R q),azimuth q⟫_ℝ=0 ∧
    ⟪axisZ,azimuth q⟫_ℝ=0 := by
  rw [normal_param hR]
  exact frame_pairings q

/-- The actual derivative image is exactly the two principal tangent
directions; check that no tangential direction is discarded. -/
theorem tangent_range {R : ℝ} (hR : 0<R) (q : Plane) :
    ∀ z : V, (∃ u : Plane, fderiv ℝ (cylinderRaw R) q u=z) ↔
      ∃ a b : ℝ, z=a • axisZ+b • azimuth q := by
  intro z
  let D := fderiv ℝ (cylinderRaw R) q
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  have hframe := raw_derivative_frame R q
  have H (u : Plane) : D u=(u 0) • axisZ+(R*u 1) • azimuth q := by
    have hU : u=u 0 • B 0+u 1 • B 1 := by
      ext j
      fin_cases j <;> simp [B,EuclideanSpace.basisFun_apply,PiLp.smul_apply,smul_eq_mul]
    calc
      D u = D (u 0 • B 0+u 1 • B 1) := congrArg D hU
      _ = _ := by
        rw [map_add,map_smul,map_smul,show D (B 0)=axisZ from hframe.1,
          show D (B 1)=R • azimuth q from hframe.2,smul_smul,mul_comm (u 1) R]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u 0,R*u 1,H u⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨planePoint a (b/R),?_⟩
    have hm : R*(b/R)=b := by field_simp [hR.ne']
    rw [H]
    simp [planePoint,planeSingle,hm]

/-- True normal offset of the actual embedded cylinder. -/
def offset (R t : ℝ) (x : V) : V := x+t • normal R x

theorem offset_param {R : ℝ} (hR : 0<R) (t : ℝ) (q : Plane) :
    offset R t (cylinderRaw R q)=cylinderRaw (R+t) q := by
  rw [offset,normal_param hR]
  ext i
  fin_cases i <;> simp [cylinderRaw,radial,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_mul]

theorem offset_normal {R t : ℝ} (hR : 0<R) (hRt : 0<R+t) (q : Plane) :
    normal (R+t) (offset R t (cylinderRaw R q))=normal R (cylinderRaw R q) := by
  rw [offset_param hR,normal_param hRt,normal_param hR]

theorem shifted_curvatures {R t : ℝ} (hR : 0<R) (hRt : 0<R+t) (q : Plane) :
    shape (R+t) (offset R t (cylinderRaw R q)) (azimuth q)=
      (-(R+t)⁻¹) • azimuth q ∧
    shape (R+t) (offset R t (cylinderRaw R q)) axisZ=0 ∧
    (-R⁻¹)/(1-t*(-R⁻¹))=-(R+t)⁻¹ := by
  refine ⟨shape_azimuth _ _ _,shape_axis _ _,?_⟩
  have H : 1-t*(-R⁻¹)=(R+t)/R := by field_simp [hR.ne']; ring
  rw [H]
  field_simp [hR.ne',hRt.ne']

/-- Actual induced area density of the cylindrical parameterization:
square root of the true two-by-two Gram determinant. -/
def areaJac (R : ℝ) (q : Plane) : ℝ :=
  let D := fderiv ℝ (cylinderRaw R) q
  let u := D (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let v := D (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  Real.sqrt (⟪u,u⟫_ℝ*⟪v,v⟫_ℝ-⟪u,v⟫_ℝ^2)

theorem area_jacobian {R : ℝ} (hR : 0<R) (q : Plane) : areaJac R q=R := by
  obtain ⟨h0,h1⟩ := raw_derivative_frame R q
  have H0 : ⟪axisZ,axisZ⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,axis_unit,one_pow]
  have H1 : ⟪(R • azimuth q),(R • azimuth q)⟫_ℝ=R^2 := by
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos hR,azimuth_unit,mul_one]
  have H2 : ⟪axisZ,(R • azimuth q)⟫_ℝ=0 := by rw [real_inner_smul_right,(frame_pairings q).2.2,mul_zero]
  rw [areaJac,h0,h1,H0,H1,H2,one_mul,zero_pow (by decide : (2:ℕ)≠0),sub_zero,Real.sqrt_sq hR.le]

theorem area_factor {R t : ℝ} (hR : 0<R) (hRt : 0<R+t) (q : Plane) :
    areaJac (R+t) q/areaJac R q=1+t/R := by
  rw [area_jacobian hRt,area_jacobian hR,add_div,div_self hR.ne']

/-- The standard local angular strip is genuinely injectively
parameterized. Any smaller height/angle rectangle in it is a genuine
cylinder patch rather than a multiple covering. -/
theorem local_patch_inj {R : ℝ} (hR : 0<R) :
    Set.InjOn (cylinderRaw R) {q : Plane | q 1∈longitudeDomain} := by
  intro x hx y hy H
  have H' := congrArg cylinderRead H
  rw [cylinder_local_inverse R hR x hx,cylinder_local_inverse R hR y hy] at H'
  exact H'

/-- Direct area integral on an actual axial-height and angular-width
coordinate patch of the embedded cylinder. -/
def patchArea (R a b α β : ℝ) : ℝ :=
  ∫ z in a..b,∫ θ in α..β,areaJac R (planePoint z θ)

theorem patch_area {R : ℝ} (hR : 0<R) (a b α β : ℝ) :
    patchArea R a b α β=R*(b-a)*(β-α) := by
  unfold patchArea
  simp_rw [area_jacobian hR,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem patch_ratio {R t a b α β : ℝ} (hR : 0<R) (hRt : 0<R+t)
    (hz : a<b) (hθ : α<β) :
    patchArea (R+t) a b α β/patchArea R a b α β=1+t/R := by
  rw [patch_area hRt,patch_area hR]
  have hz' : b-a≠0 := (sub_pos.mpr hz).ne'
  have hθ' : β-α≠0 := (sub_pos.mpr hθ).ne'
  field_simp [hR.ne',hz',hθ']

end
end MathLibrary.DifferentialGeometry.CylinderShape
