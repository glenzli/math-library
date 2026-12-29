import MathLibrary.DifferentialGeometry.SphereConjugate
import MathLibrary.DifferentialGeometry.PolarHolonomy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace MathLibrary.DifferentialGeometry.SphereLatitude
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory Bundle
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.WarpedSectional
open MathLibrary.DifferentialGeometry.CurvatureExamples
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.SphereConjugate
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples (plane_hasDeriv)
open MathLibrary.DifferentialGeometry.PolarHolonomy (loopTime)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space3" => EuclideanSpace ℝ (Fin 3)
abbrev Theta := ↥colatitudeDomain

def spinRaw (α : ℝ) (v : Space3) : Space3 :=
  vec3 (Real.cos α*v 0+Real.sin α*v 1) (-Real.sin α*v 0+Real.cos α*v 1) (v 2)

theorem spin_inverse (α : ℝ) (v : Space3) : spinRaw (-α) (spinRaw α v)=v := by
  ext i
  fin_cases i
  · change spinRaw (-α) (spinRaw α v) 0=v 0
    simp only [spinRaw,vec3_0,vec3_1,Real.sin_neg,Real.cos_neg]
    linear_combination v 0 * Real.sin_sq_add_cos_sq α
  · change spinRaw (-α) (spinRaw α v) 1=v 1
    simp only [spinRaw,vec3_0,vec3_1,Real.sin_neg,Real.cos_neg]
    linear_combination v 1 * Real.sin_sq_add_cos_sq α
  · rfl

/-- Genuine rotation about the original sphere's north-south axis. Each
rotated longitude chart is a real chart from the already verified atlas. -/
def spin (α : ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun := spinRaw α
  invFun := spinRaw (-α)
  left_inv := spin_inverse α
  right_inv v := by simpa only [neg_neg] using spin_inverse (-α) v
  map_add' v w := by
    ext i
    fin_cases i <;> simp [spinRaw,PiLp.add_apply] <;> ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp [spinRaw,PiLp.smul_apply,smul_eq_mul] <;> ring
  norm_map' v := by
    change ‖spinRaw α v‖=‖v‖
    have H : ‖spinRaw α v‖^2=‖v‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
      simp only [spinRaw,vec3_0,vec3_1,vec3_2]
      linear_combination (v 0^2+v 1^2)*Real.sin_sq_add_cos_sq α
    nlinarith [norm_nonneg (spinRaw α v),norm_nonneg v]

/-- The true sphere map, defined even at the poles for area integration. -/
def polarPoint (x y : ℝ) : UnitSphere :=
  sphereParam (LinearIsometryEquiv.refl ℝ Space3) (planePoint x y)

def latitude (θ : Theta) (t : ℝ) : UnitSphere := polarPoint θ t

theorem polarPoint_read (x y : ℝ) : (polarPoint x y:Space3)=
    vec3 (Real.sin x*Real.cos y) (Real.sin x*Real.sin y) (Real.cos x) := by
  change sphereRaw (planePoint x y)=_
  simp [sphereRaw,planePoint,planeSingle]

theorem latitude_periodic (θ : Theta) (t : ℝ) :
    latitude θ (t+2*Real.pi)=latitude θ t := by
  apply Subtype.ext
  simp [latitude,polarPoint_read,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem spin_latitude (θ : Theta) (α t : ℝ) :
    spin α (latitude θ t:Space3)=sphereRaw (planePoint θ (t-α)) := by
  change spinRaw α (latitude θ t:Space3)=_
  rw [latitude,polarPoint_read]
  ext i
  fin_cases i <;>
    simp [spinRaw,sphereRaw,planePoint,planeSingle,Real.cos_sub,Real.sin_sub] <;> ring

def latTime (α : ℝ) : Opens ℝ :=
  ⟨Ioo (α-Real.pi/2) (α+Real.pi/2),isOpen_Ioo⟩

theorem lat_center (t : ℝ) : t∈latTime t := by
  change t-Real.pi/2<t ∧ t<t+Real.pi/2
  constructor <;> linarith [Real.pi_pos]

theorem lat_span (θ : Theta) (α : ℝ) (t : ↥(latTime α)) :
    planePoint θ ((t:ℝ)-α)∈angularStrip := by
  change planePoint θ ((t:ℝ)-α) 0∈colatitudeDomain ∧
    planePoint θ ((t:ℝ)-α) 1∈longitudeDomain
  have e0 : planePoint θ ((t:ℝ)-α) 0=(θ:ℝ) := by simp [planePoint,planeSingle]
  have e1 : planePoint θ ((t:ℝ)-α) 1=(t:ℝ)-α := by simp [planePoint,planeSingle]
  rw [e0,e1]
  refine ⟨θ.property,?_⟩
  have h : α-Real.pi/2<(t:ℝ) ∧ (t:ℝ)<α+Real.pi/2 := t.property
  change -(Real.pi/2)<(t:ℝ)-α ∧ (t:ℝ)-α<Real.pi/2
  constructor <;> linarith

def latCurve (θ : Theta) (α : ℝ) : C1Curve angularStrip (latTime α) where
  x t := planePoint θ (t-α)
  maps t ht := lat_span θ α ⟨t,ht⟩
  c1 := by
    change ContDiffOn ℝ 1 (fun t : ℝ => (θ:ℝ) • planeSingle 0 1+
      (t-α) • planeSingle 1 1) _
    exact (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn

theorem latX (θ : Theta) (α : ℝ) (t : ↥(latTime α)) :
    ((point (latCurve θ α) t:↥angularStrip):Plane) 0=θ := by
  change planePoint θ ((t:ℝ)-α) 0=_
  simp [planePoint,planeSingle]

theorem lat_velocity (θ : Theta) (α t : ℝ) : deriv (latCurve θ α).x t=planePoint 0 1 :=
  (plane_hasDeriv (hasDerivAt_const t (θ:ℝ)) ((hasDerivAt_id t).sub_const α)).deriv

theorem lat_velocity_component (θ : Theta) (α t : ℝ) (i : Fin 2) :
    deriv (latCurve θ α).x t i=if i=1 then 1 else 0 := by
  rw [lat_velocity]
  fin_cases i <;> simp [planePoint,planeSingle]

theorem latitude_chart_param (θ : Theta) (α t : ℝ) :
    sphereParam (spin α) (planePoint θ (t-α))=latitude θ t := by
  apply Subtype.ext
  change (spin α).symm (sphereRaw (planePoint θ (t-α)))=_
  apply (spin α).injective
  rw [(spin α).apply_symm_apply,spin_latitude]

theorem latitude_smooth (θ : Theta) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ,Plane)) ∞ (latitude θ) := by
  intro t
  have hq := lat_span θ t ⟨t,lat_center t⟩
  have H : ContMDiffAt (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ (sphereParam (spin t))
      (planePoint θ (t-t)) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (sphereChart_mem (spin t))).contMDiffAt
      ((sphereChart (spin t)).open_target.mem_nhds hq)
  have Hq : ContDiff ℝ ∞ (fun u : ℝ => planePoint θ (u-t)) := by
    change ContDiff ℝ ∞ (fun u : ℝ => (θ:ℝ) • planeSingle 0 1+
      (u-t) • planeSingle 1 1)
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have HH := H.comp t (contMDiffAt_iff_contDiffAt.mpr (Hq.contDiffAt))
  convert HH using 1
  funext u
  exact (latitude_chart_param θ t u).symm

theorem latitude_lift_eq (θ : Theta) (α : ℝ) (t : ↥(latTime α)) :
    sphereChartParam (spin α) (point (latCurve θ α) t)=latitude θ t :=
  latitude_chart_param θ α t

def latLift (θ : Theta) (α : ℝ) (t : ↥(latTime α))
    (v : Tangent Plane (point (latCurve θ α) t)) : Tangent Plane (latitude θ t) :=
  tangentTransport (latitude_lift_eq θ α t)
    (differential (sphereChartParam (spin α)) (sphereChartParam_smooth (spin α)) v)

theorem latLift_ambient (θ : Theta) (α : ℝ) (t : ↥(latTime α))
    (v : Tangent Plane (point (latCurve θ α) t)) :
    ambientVector (latitude θ t) (latLift θ α t v)=
      ambientVector (sphereChartParam (spin α) (point (latCurve θ α) t))
        (differential (sphereChartParam (spin α)) (sphereChartParam_smooth (spin α)) v) :=
  transport_ambient (latitude_lift_eq θ α t) _

theorem latLift_add (θ : Theta) (α : ℝ) (t : ↥(latTime α))
    (v w : Tangent Plane (point (latCurve θ α) t)) :
    latLift θ α t (v+w)=latLift θ α t v+latLift θ α t w := by
  apply ambient_injective
  rw [ambient_linear,latLift_ambient,map_add,ambient_linear,latLift_ambient,latLift_ambient]

theorem latLift_smul (θ : Theta) (α : ℝ) (t : ↥(latTime α))
    (r : ℝ) (v : Tangent Plane (point (latCurve θ α) t)) :
    latLift θ α t (r • v)=r • latLift θ α t v := by
  apply ambient_injective
  rw [ambient_smul,latLift_ambient,map_smul,ambient_smul,latLift_ambient]

/-- True normalized coordinate frames, as actual ambient vectors. These
expressions agree on every overlapping translated longitude chart. -/
def E (θ : Theta) (t : ℝ) (i : Fin 2) : Space3 :=
  if i=0 then sphereDx (planePoint θ t)
  else vec3 (-Real.sin t) (Real.cos t) 0

theorem E_periodic (θ : Theta) (t : ℝ) (i : Fin 2) :
    E θ (t+2*Real.pi) i=E θ t i := by
  fin_cases i <;> simp [E,sphereDx,planePoint,planeSingle,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem E_inner (θ : Theta) (t : ℝ) (i j : Fin 2) :
    inner ℝ (E θ t i) (E θ t j)=if i=j then 1 else 0 := by
  have Hx := Real.sin_sq_add_cos_sq (θ:ℝ)
  have Ht := Real.sin_sq_add_cos_sq t
  let e := vec3 (Real.cos (θ:ℝ)*Real.cos t) (Real.cos (θ:ℝ)*Real.sin t) (-Real.sin (θ:ℝ))
  let f := vec3 (-Real.sin t) (Real.cos t) 0
  have he : E θ t 0=e := by simp [E,e,sphereDx,planePoint,planeSingle]
  have hf : E θ t 1=f := by rfl
  have h00 : inner ℝ e e=1 := by
    dsimp only [e]
    rw [vec3_dot]
    linear_combination Real.cos (θ:ℝ)^2*Ht+Hx
  have h01 : inner ℝ e f=0 := by
    dsimp only [e,f]
    rw [vec3_dot]
    ring
  have h10 : inner ℝ f e=0 := by rw [real_inner_comm,h01]
  have h11 : inner ℝ f f=1 := by
    dsimp only [f]
    rw [vec3_dot]
    nlinarith
  fin_cases i <;> fin_cases j
  · change inner ℝ (E θ t 0) (E θ t 0)=1
    rw [he,h00]
  · change inner ℝ (E θ t 0) (E θ t 1)=0
    rw [he,hf,h01]
  · change inner ℝ (E θ t 1) (E θ t 0)=0
    rw [he,hf,h10]
  · change inner ℝ (E θ t 1) (E θ t 1)=1
    rw [hf,h11]

theorem E_sin_pos (θ : Theta) : 0<Real.sin (θ:ℝ) :=
  Real.sin_pos_of_pos_of_lt_pi θ.property.1 θ.property.2

theorem local_basis_ambient (θ : Theta) (α : ℝ) (t : ↥(latTime α)) (i : Fin 2) :
    ambientVector (latitude θ t) (latLift θ α t (tangentBasis (point (latCurve θ α) t) i))=
      if i=0 then E θ t 0 else Real.sin (θ:ℝ) • E θ t 1 := by
  rw [latLift_ambient,chart_ambient_basis]
  change (spin α).symm (fderiv ℝ sphereRaw (planePoint θ ((t:ℝ)-α))
    (EuclideanSpace.basisFun (Fin 2) ℝ i))=_
  obtain ⟨H₀,H₁⟩ := sphere_raw_derivs (planePoint θ ((t:ℝ)-α))
  fin_cases i
  · change (spin α).symm (fderiv ℝ sphereRaw (planePoint θ ((t:ℝ)-α)) (EuclideanSpace.basisFun (Fin 2) ℝ 0))=E θ t 0
    rw [H₀]
    apply (spin α).injective
    rw [(spin α).apply_symm_apply]
    change sphereDx (planePoint θ ((t:ℝ)-α))=spinRaw α (E θ t 0)
    ext k
    fin_cases k <;> simp [E,sphereDx,spinRaw,planePoint,planeSingle,Real.cos_sub,Real.sin_sub] <;> ring
  · change (spin α).symm (fderiv ℝ sphereRaw (planePoint θ ((t:ℝ)-α)) (EuclideanSpace.basisFun (Fin 2) ℝ 1))=Real.sin (θ:ℝ) • E θ t 1
    rw [H₁]
    apply (spin α).injective
    rw [(spin α).apply_symm_apply]
    change sphereDy (planePoint θ ((t:ℝ)-α))=spinRaw α (Real.sin (θ:ℝ) • E θ t 1)
    ext k
    fin_cases k <;> simp [E,sphereDy,spinRaw,planePoint,planeSingle,PiLp.smul_apply,
      smul_eq_mul,Real.cos_sub,Real.sin_sub] <;> ring

def localFrame (θ : Theta) (α : ℝ) (t : ↥(latTime α)) (i : Fin 2) :
    Tangent Plane (point (latCurve θ α) t) :=
  if i=0 then tangentBasis (point (latCurve θ α) t) 0
  else (Real.sin (θ:ℝ))⁻¹ • tangentBasis (point (latCurve θ α) t) 1

theorem local_frame_ambient (θ : Theta) (α : ℝ) (t : ↥(latTime α)) (i : Fin 2) :
    ambientVector (latitude θ t) (latLift θ α t (localFrame θ α t i))=E θ t i := by
  fin_cases i
  · simpa [localFrame] using local_basis_ambient θ α t 0
  · change ambientVector (latitude θ t)
      (latLift θ α t ((Real.sin (θ:ℝ))⁻¹ • tangentBasis (point (latCurve θ α) t) 1))=E θ t 1
    rw [latLift_smul,ambient_smul,local_basis_ambient]
    simp [(E_sin_pos θ).ne',smul_smul]

def actualFrame (θ : Theta) (t : ℝ) (i : Fin 2) : Tangent Plane (latitude θ t) :=
  latLift θ t ⟨t,lat_center t⟩ (localFrame θ t ⟨t,lat_center t⟩ i)

theorem actual_frame_ambient (θ : Theta) (t : ℝ) (i : Fin 2) :
    ambientVector (latitude θ t) (actualFrame θ t i)=E θ t i :=
  local_frame_ambient θ t ⟨t,lat_center t⟩ i

theorem frame_glues (θ : Theta) (α : ℝ) (t : ↥(latTime α)) (i : Fin 2) :
    latLift θ α t (localFrame θ α t i)=actualFrame θ t i := by
  apply ambient_injective
  rw [local_frame_ambient,actual_frame_ambient]

theorem actual_frame_orthonormal (θ : Theta) (t : ℝ) (i j : Fin 2) :
    sphereMetric.bilinear (latitude θ t) (actualFrame θ t i) (actualFrame θ t j)=
      if i=j then 1 else 0 := by
  rw [sphere_metric_ambient,actual_frame_ambient,actual_frame_ambient,E_inner]

theorem frame_returns (θ : Theta) (t : ℝ) (i : Fin 2) :
    tangentTransport (latitude_periodic θ t) (actualFrame θ (t+2*Real.pi) i)=actualFrame θ t i := by
  apply ambient_injective
  rw [transport_ambient,actual_frame_ambient,actual_frame_ambient,E_periodic]

/-- Actual coordinate Levi-Civita derivatives of the true spherical metric:
Γ¹₂₂=−sinθ cosθ and Γ²₁₂=Γ²₂₁=cotθ; every other component vanishes. -/
theorem sinGamma_all (p : ↥angularStrip) (k i j : Fin 2) :
    christoffel sinWarp k i j p=
      if k=0 ∧ i=1 ∧ j=1 then -Real.sin ((p:Plane) 0)*Real.cos ((p:Plane) 0)
      else if k=1 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0))
        then Real.cos ((p:Plane) 0)/Real.sin ((p:Plane) 0) else 0 := by
  unfold sinWarp
  rw [warp_christoffel]
  split_ifs
  · change -(B (J:=longitudeDomain) warpSin p*B₁ warpSin p)=_
    rw [warpSin_B,warpSin_B₁]
    ring
  · change B₁ (J:=longitudeDomain) warpSin p*(B warpSin p)⁻¹=_
    rw [warpSin_B,warpSin_B₁,div_eq_mul_inv]
  · rfl

def sinFrameOne : CoordinateConnection.Field angularStrip := unit 0
def sinFrameTwo : CoordinateConnection.Field angularStrip :=
  scale (bi (J:=longitudeDomain) warpSin warpSinPos) (unit 1)

theorem sinFrameTwo_actual (p : ↥angularStrip) :
    realize sinFrameTwo p=(Real.sin ((p:Plane) 0))⁻¹ • tangentBasis p 1 := by
  unfold sinFrameTwo
  rw [scale_realization,unit_realization]
  change (B (J:=longitudeDomain) warpSin p)⁻¹ • _ = _
  rw [warpSin_B]

/-- True LC directional derivative, with respect to the actual longitude
coordinate field, equals cosθ times the actual normalized longitude field. -/
theorem longitude_nabla_colatitude (p : ↥angularStrip) :
    realize ((leviCivita sinWarp).nabla (unit 1) sinFrameOne) p=
      Real.cos ((p:Plane) 0) • realize sinFrameTwo p := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [realize_coordinate,sinFrameTwo_actual,map_smul,map_smul]
  change coefficients (leviCivita sinWarp) k 1 0 p=_
  rw [leviCivita_coefficients,sinGamma_all]
  fin_cases k <;> simp [Basis.repr_self,smul_eq_mul,div_eq_mul_inv,eq_comm]

def sinOmega (p : ↥angularStrip) : Cotangent Plane p :=
  Real.cos ((p:Plane) 0) • dx coordinates_mem (coordinates_source p) 1

theorem sinOmega_basis (p : ↥angularStrip) (i : Fin 2) :
    sinOmega p (tangentBasis p i)=if i=1 then Real.cos ((p:Plane) 0) else 0 := by
  fin_cases i <;> simp [sinOmega,tangentBasis,LinearMap.smul_apply,smul_eq_mul,dx_on_basis]

/-- The actual connection form is the genuine covariant-derivative pairing,
not a stipulated scalar angular rate. -/
theorem sinOmega_actual (p : ↥angularStrip) (X : CoordinateConnection.Field angularStrip) :
    sinOmega p (realize X p)=sinWarp.bilinear p
      (realize ((leviCivita sinWarp).nabla X sinFrameOne) p) (realize sinFrameTwo p) := by
  have H (k : Fin 2) : ((leviCivita sinWarp).nabla X sinFrameOne k) p=
      X 1 p * christoffel sinWarp k 1 0 p := by
    rw [nabla_formula]
    fin_cases k <;> simp [sinFrameOne,connectionFormula,leviCivita_coefficients,Fin.sum_univ_two,
      ContMDiffMap.coe_mul,sinGamma_PP,direction]
  rw [sinFrameTwo_actual]
  change _=warpTensor (J:=longitudeDomain) warpSin p _ _
  simp only [warp_reading,stripDx_coord]
  have Hd (i : Fin 2) (v : Tangent Plane p) :
      dx coordinates_mem (coordinates_source p) i v=(tangentBasis p).repr v i := by
    simp [dx,tangentBasis]
  simp only [sinOmega,LinearMap.smul_apply,smul_eq_mul,Hd,realize_coordinate,H,warpSin_B,
    map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply]
  rw [sinGamma_all,sinGamma_all]
  have hs := Real.sin_pos_of_pos_of_lt_pi p.property.1.1 p.property.1.2
  norm_num [div_eq_mul_inv]
  field_simp [hs.ne']

theorem lat_connection_rate (θ : Theta) (α : ℝ) (t : ↥(latTime α)) :
    sinOmega (point (latCurve θ α) t) (curveVelocity (latCurve θ α) t)=Real.cos (θ:ℝ) := by
  have H : curveVelocity (latCurve θ α) t=tangentBasis (point (latCurve θ α) t) 1 := by
    apply (tangentBasis (point (latCurve θ α) t)).repr.injective
    ext k
    rw [velocity_reading,lat_velocity_component,Basis.repr_self,Finsupp.single_apply]
    by_cases h:k=1 <;> simp [h,eq_comm]
  rw [H,sinOmega_basis,latX]
  rfl

theorem latitude_connection_integral (θ : Theta) :
    (∫ t in (0:ℝ)..2*Real.pi,
      sinOmega (point (latCurve θ t) ⟨t,lat_center t⟩)
        (curveVelocity (latCurve θ t) ⟨t,lat_center t⟩))=2*Real.pi*Real.cos (θ:ℝ) := by
  simp only [lat_connection_rate,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- Along a genuine longitude chart, true LC components reduce to the
two scalar rotation equations. -/
theorem lat_cov_read (θ : Theta) (α : ℝ) (V : AlongField (latCurve θ α))
    (t : ↥(latTime α)) (k : Fin 2) :
    covComponent (leviCivita sinWarp) (latCurve θ α) V t k=
      deriv (alongCoord (latCurve θ α) V.toFun k) t+
        if k=0 then -Real.sin (θ:ℝ)*Real.cos (θ:ℝ)*alongCoord (latCurve θ α) V.toFun 1 t
        else Real.cos (θ:ℝ)/Real.sin (θ:ℝ)*alongCoord (latCurve θ α) V.toFun 0 t := by
  unfold covComponent
  fin_cases k <;>
    simp [leviCivita_coefficients,lat_velocity_component,Fin.sum_univ_two,sinGamma_all,latX]

def phase (θ : Theta) (φ t : ℝ) : ℝ := φ-Real.cos (θ:ℝ)*t

def latComponents (θ : Theta) (φ : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if i=0 then Real.cos (phase θ φ t) else Real.sin (phase θ φ t)/Real.sin (θ:ℝ)

theorem latComponents_smooth (θ : Theta) (φ : ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ (latComponents θ φ i) := by
  have Hd : ContDiff ℝ ∞ (phase θ φ) := contDiff_const.sub (contDiff_const.mul contDiff_id)
  fin_cases i
  · simpa [latComponents] using Real.contDiff_cos.comp Hd
  · simpa [latComponents] using (Real.contDiff_sin.comp Hd).div_const (Real.sin (θ:ℝ))

def latField (θ : Theta) (φ α : ℝ) : AlongField (latCurve θ α) :=
  fieldFromComponents (latCurve θ α) (latComponents θ φ)
    (fun i => ((latComponents_smooth θ φ i).of_le (by simp)).contDiffOn)

theorem phase_deriv (θ : Theta) (φ t : ℝ) :
    HasDerivAt (phase θ φ) (-Real.cos (θ:ℝ)) t := by
  convert (hasDerivAt_const t φ).sub ((hasDerivAt_id t).const_mul (Real.cos (θ:ℝ))) using 1;
    simp

theorem latComponents_deriv (θ : Theta) (φ t : ℝ) (i : Fin 2) :
    deriv (latComponents θ φ i) t=
      if i=0 then Real.cos (θ:ℝ)*Real.sin (phase θ φ t)
      else -Real.cos (θ:ℝ)*Real.cos (phase θ φ t)/Real.sin (θ:ℝ) := by
  fin_cases i
  · have H := (Real.hasDerivAt_cos (phase θ φ t)).comp t (phase_deriv θ φ t)
    simpa [latComponents,Function.comp_def,mul_comm] using H.deriv
  · have H := ((Real.hasDerivAt_sin (phase θ φ t)).comp t (phase_deriv θ φ t)).div_const (Real.sin (θ:ℝ))
    change deriv (fun u=>Real.sin (phase θ φ u)/Real.sin (θ:ℝ)) t=
      -Real.cos (θ:ℝ)*Real.cos (phase θ φ t)/Real.sin (θ:ℝ)
    convert H.deriv using 1; ring

theorem latField_parallel (θ : Theta) (φ α : ℝ) (t : ↥(latTime α)) (i : Fin 2) :
    covComponent (leviCivita sinWarp) (latCurve θ α) (latField θ φ α) t i=0 := by
  rw [lat_cov_read]
  change deriv (alongCoord (latCurve θ α) (sectionFromComponents (latCurve θ α) (latComponents θ φ)) i) t+_=0
  rw [component_deriv,latComponents_deriv]
  simp only [latField,fieldFromComponents,section_coordinates]
  fin_cases i <;> simp [latComponents] <;> field_simp [(E_sin_pos θ).ne'] <;> ring

def actualParallel (θ : Theta) (φ t : ℝ) : Tangent Plane (latitude θ t) :=
  Real.cos (phase θ φ t) • actualFrame θ t 0+Real.sin (phase θ φ t) • actualFrame θ t 1

theorem local_field_glues (θ : Theta) (φ α : ℝ) (t : ↥(latTime α)) :
    latLift θ α t ((latField θ φ α).toFun t)=actualParallel θ φ t := by
  change latLift θ α t (sectionFromComponents (latCurve θ α) (latComponents θ φ) t)=_
  rw [sectionFromComponents,Fin.sum_univ_two,latLift_add,latLift_smul,latLift_smul]
  have H₀ : latLift θ α t (tangentBasis (point (latCurve θ α) t) 0)=actualFrame θ t 0 := by
    simpa [localFrame] using frame_glues θ α t 0
  have H₁ : latLift θ α t (tangentBasis (point (latCurve θ α) t) 1)=
      Real.sin (θ:ℝ) • actualFrame θ t 1 := by
    apply ambient_injective
    rw [local_basis_ambient,ambient_smul,actual_frame_ambient]
    simp
  rw [H₀,H₁,smul_smul]
  simp only [latComponents,if_true,show (1:Fin 2)≠0 by decide,if_false,div_mul_cancel₀ _ (E_sin_pos θ).ne',actualParallel]

/-- Being physically parallel uses genuine local sphere charts covering the
entire path, not a line of coordinates across a longitude seam. -/
def LatitudeParallel (θ : Theta) (V : ∀ t : ℝ, Tangent Plane (latitude θ t)) : Prop :=
  ∀ α : ℝ, ∃ Y : AlongField (latCurve θ α),
    (∀ t : ↥(latTime α), ∀ i, covComponent (leviCivita sinWarp) (latCurve θ α) Y t i=0) ∧
    ∀ t : ↥(latTime α), latLift θ α t (Y.toFun t)=V t

theorem actualParallel_is_parallel (θ : Theta) (φ : ℝ) :
    LatitudeParallel θ (actualParallel θ φ) := by
  intro α
  exact ⟨latField θ φ α,latField_parallel θ φ α,local_field_glues θ φ α⟩

def physicalRead (θ : Theta) (V : ∀ t : ℝ, Tangent Plane (latitude θ t)) (i : Fin 2) (t : ℝ) : ℝ :=
  sphereMetric.bilinear (latitude θ t) (V t) (actualFrame θ t i)

theorem actualParallel_reads (θ : Theta) (φ t : ℝ) :
    physicalRead θ (actualParallel θ φ) 0 t=Real.cos (phase θ φ t) ∧
    physicalRead θ (actualParallel θ φ) 1 t=Real.sin (phase θ φ t) := by
  constructor <;> simp [physicalRead,actualParallel,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    actual_frame_orthonormal]

theorem local_lift_reads (θ : Theta) (α : ℝ) (Y : AlongField (latCurve θ α)) (t : ↥(latTime α))
    (i : Fin 2) :
    sphereMetric.bilinear (latitude θ t) (latLift θ α t (Y.toFun t)) (actualFrame θ t i)=
      if i=0 then alongCoord (latCurve θ α) Y.toFun 0 t
      else Real.sin (θ:ℝ)*alongCoord (latCurve θ α) Y.toFun 1 t := by
  rw [← components_expand (latCurve θ α) Y.toFun t,sectionFromComponents,Fin.sum_univ_two,
    latLift_add,latLift_smul,latLift_smul,sphere_metric_ambient,ambient_linear,ambient_smul,ambient_smul,
    local_basis_ambient,local_basis_ambient,actual_frame_ambient]
  change inner ℝ
    (alongCoord (latCurve θ α) Y.toFun 0 t • E θ t 0+
      alongCoord (latCurve θ α) Y.toFun 1 t • (Real.sin (θ:ℝ) • E θ t 1)) (E θ t i)=_
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,E_inner,E_inner]
  fin_cases i <;> norm_num [mul_comm]

/-- Every physically parallel field satisfies these global scalar derivative
equations. Proof uses the actual local chart centered at each real time. -/
theorem physicalRead_ode (θ : Theta) (V : ∀ t : ℝ, Tangent Plane (latitude θ t))
    (hV : LatitudeParallel θ V) (t : ℝ) :
    HasDerivAt (physicalRead θ V 0) (Real.cos (θ:ℝ)*physicalRead θ V 1 t) t ∧
    HasDerivAt (physicalRead θ V 1) (-Real.cos (θ:ℝ)*physicalRead θ V 0 t) t := by
  obtain ⟨Y,Hpar,Hglue⟩ := hV t
  let t' : ↥(latTime t) := ⟨t,lat_center t⟩
  let a := alongCoord (latCurve θ t) Y.toFun 0
  let b := alongCoord (latCurve θ t) Y.toFun 1
  have Ha : physicalRead θ V 0 =ᶠ[𝓝 t] a := by
    filter_upwards [(latTime t).isOpen.mem_nhds (lat_center t)] with u hu
    change sphereMetric.bilinear (latitude θ u) (V u) (actualFrame θ u 0)=_
    rw [← Hglue ⟨u,hu⟩]
    simpa only [if_pos rfl] using local_lift_reads θ t Y ⟨u,hu⟩ 0
  have Hb : physicalRead θ V 1 =ᶠ[𝓝 t] fun u => Real.sin (θ:ℝ)*b u := by
    filter_upwards [(latTime t).isOpen.mem_nhds (lat_center t)] with u hu
    change sphereMetric.bilinear (latitude θ u) (V u) (actualFrame θ u 1)=_
    rw [← Hglue ⟨u,hu⟩]
    simpa only [if_neg (show (1:Fin 2)≠0 by decide)] using local_lift_reads θ t Y ⟨u,hu⟩ 1
  have DA := ((Y.c1 0).contDiffAt ((latTime t).isOpen.mem_nhds (lat_center t))).differentiableAt (by norm_num)
  have DB := ((Y.c1 1).contDiffAt ((latTime t).isOpen.mem_nhds (lat_center t))).differentiableAt (by norm_num)
  have H₀ := Hpar t' 0
  have H₁ := Hpar t' 1
  rw [lat_cov_read] at H₀ H₁
  change deriv a t+(-Real.sin (θ:ℝ)*Real.cos (θ:ℝ)*b t)=0 at H₀
  change deriv b t+Real.cos (θ:ℝ)/Real.sin (θ:ℝ)*a t=0 at H₁
  have da : deriv a t=Real.cos (θ:ℝ)*physicalRead θ V 1 t := by
    rw [Hb.eq_of_nhds]
    linarith
  have db : Real.sin (θ:ℝ)*deriv b t= -Real.cos (θ:ℝ)*physicalRead θ V 0 t := by
    rw [Ha.eq_of_nhds]
    field_simp [(E_sin_pos θ).ne'] at H₁
    linarith
  constructor
  · exact (da ▸ DA.hasDerivAt).congr_of_eventuallyEq Ha
  · exact (db ▸ DB.hasDerivAt.const_mul (Real.sin (θ:ℝ))).congr_of_eventuallyEq Hb

/-- Removing the explicitly calculated moving-frame angle gives a constant
pair, so *all* parallel fields have the same return rotation. -/
theorem parallel_rotation_unique (θ : Theta) (V : ∀ t : ℝ, Tangent Plane (latitude θ t))
    (hV : LatitudeParallel θ V) (T : ℝ) :
    physicalRead θ V 0 T=physicalRead θ V 0 0*Real.cos (Real.cos (θ:ℝ)*T)+
      physicalRead θ V 1 0*Real.sin (Real.cos (θ:ℝ)*T) ∧
    physicalRead θ V 1 T= -physicalRead θ V 0 0*Real.sin (Real.cos (θ:ℝ)*T)+
      physicalRead θ V 1 0*Real.cos (Real.cos (θ:ℝ)*T) := by
  let c := Real.cos (θ:ℝ)
  let a := physicalRead θ V 0
  let b := physicalRead θ V 1
  let f := fun t : ℝ => a t*Real.cos (c*t)-b t*Real.sin (c*t)
  let g := fun t : ℝ => a t*Real.sin (c*t)+b t*Real.cos (c*t)
  have D (t : ℝ) : HasDerivAt f 0 t ∧ HasDerivAt g 0 t := by
    obtain ⟨Ha,Hb⟩ := physicalRead_ode θ V hV t
    have Hc := (Real.hasDerivAt_cos (c*t)).comp t ((hasDerivAt_id t).const_mul c)
    have Hs := (Real.hasDerivAt_sin (c*t)).comp t ((hasDerivAt_id t).const_mul c)
    change HasDerivAt a (c*b t) t at Ha
    change HasDerivAt b (-c*a t) t at Hb
    constructor
    · convert (Ha.mul Hc).sub (Hb.mul Hs) using 1
      simp only [Function.comp_apply]
      ring
    · convert (Ha.mul Hs).add (Hb.mul Hc) using 1
      simp only [Function.comp_apply]
      ring
  have Z (h : ℝ→ℝ) (H : ∀ t, HasDerivAt h 0 t) : h T=h 0 := by
    have HI : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 T := continuous_const.intervalIntegrable _ _
    have HH := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) HI
    exact sub_eq_zero.mp (by simpa using HH.symm)
  have Hf := Z f (fun t => (D t).1)
  have Hg := Z g (fun t => (D t).2)
  change a T*Real.cos (c*T)-b T*Real.sin (c*T)=a 0*Real.cos (c*0)-b 0*Real.sin (c*0) at Hf
  change a T*Real.sin (c*T)+b T*Real.cos (c*T)=a 0*Real.sin (c*0)+b 0*Real.cos (c*0) at Hg
  simp at Hf Hg
  change a T=a 0*Real.cos (c*T)+b 0*Real.sin (c*T) ∧
    b T= -a 0*Real.sin (c*T)+b 0*Real.cos (c*T)
  constructor
  · linear_combination Real.cos (c*T)*Hf+Real.sin (c*T)*Hg-a T*Real.sin_sq_add_cos_sq (c*T)
  · linear_combination -Real.sin (c*T)*Hf+Real.cos (c*T)*Hg-b T*Real.sin_sq_add_cos_sq (c*T)


/-- Actual spherical cap, rather than a separately named numeric formula. -/
def northCap (θ : Theta) : Set UnitSphere :=
  {p | Real.cos (θ:ℝ)≤(p:Space3) 2}

def capParameter (θ : Theta) : Set (ℝ×ℝ) := Icc 0 (θ:ℝ) ×ˢ Ioc (-Real.pi) Real.pi

theorem cap_param_mem (θ : Theta) (x y : ℝ) (hx : x∈Icc 0 (θ:ℝ)) :
    polarPoint x y∈northCap θ := by
  change Real.cos (θ:ℝ)≤(polarPoint x y:Space3) 2
  rw [polarPoint_read,vec3_2]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hx.1 θ.property.2.le hx.2

/-- Every cap point is actually reached in one fundamental longitude
interval. The north pole is the only degenerate colatitude in this cap. -/
theorem cap_param_surj (θ : Theta) (p : UnitSphere) (hp : p∈northCap θ) :
    ∃ x y : ℝ, (x,y)∈capParameter θ ∧ polarPoint x y=p := by
  let x := Real.arccos ((p:Space3) 2)
  have Hnorm := p.property
  have Hz := z_abs_le_one p
  have hzlo : -1≤(p:Space3) 2 := (abs_le.mp Hz).1
  have hzhi : (p:Space3) 2≤1 := (abs_le.mp Hz).2
  have Hx0 : 0≤x := Real.arccos_nonneg _
  have Hxπ : x≤Real.pi := Real.arccos_le_pi _
  have Hxc : Real.cos x=(p:Space3) 2 := Real.cos_arccos hzlo hzhi
  have Hxθ : x≤(θ:ℝ) := by
    apply (Real.strictAntiOn_cos.le_iff_ge ⟨θ.property.1.le,θ.property.2.le⟩ ⟨Hx0,Hxπ⟩).mp
    rw [Hxc]
    exact hp
  have hs : 0≤Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi Hx0 Hxπ
  let z : ℂ := ((p:Space3) 0:ℂ)+((p:Space3) 1:ℂ)*Complex.I
  have Hzr : z.re=(p:Space3) 0 := by simp [z]
  have Hzi : z.im=(p:Space3) 1 := by simp [z]
  have Hzn : ‖z‖=Real.sin x := by
    have H := Complex.sq_norm z
    rw [Complex.normSq_apply,Hzr,Hzi] at H
    have Hsc := Real.sin_sq_add_cos_sq x
    rw [Hxc] at Hsc
    nlinarith [norm_nonneg z]
  refine ⟨x,Complex.arg z,⟨⟨Hx0,Hxθ⟩,Complex.arg_mem_Ioc z⟩,?_⟩
  apply Subtype.ext
  rw [polarPoint_read]
  ext i
  fin_cases i
  · change Real.sin x*Real.cos z.arg=(p:Space3) 0
    rw [← Hzn,Complex.norm_mul_cos_arg,Hzr]
  · change Real.sin x*Real.sin z.arg=(p:Space3) 1
    rw [← Hzn,Complex.norm_mul_sin_arg,Hzi]
  · exact Hxc

theorem cap_param_image (θ : Theta) :
    (fun q : ℝ×ℝ => polarPoint q.1 q.2) '' capParameter θ=northCap θ := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,h, rfl⟩
    exact cap_param_mem θ x y h.1
  · intro hp
    obtain ⟨x,y,h,he⟩ := cap_param_surj θ p hp
    exact ⟨(x,y),h,he⟩

/-- Intervals use the single representative in (−π,π]; thus there is no
positive-area overlap or duplicate parametrized sheet. -/
theorem cap_param_injective (θ : Theta) :
    InjOn (fun q : ℝ×ℝ => polarPoint q.1 q.2) (Ioc 0 (θ:ℝ) ×ˢ Ioc (-Real.pi) Real.pi) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu H
  have He := congrArg Subtype.val H
  change (polarPoint x y:Space3)=(polarPoint u v:Space3) at He
  rw [polarPoint_read,polarPoint_read] at He
  have Hc := congrArg (fun q : Space3 => q 2) He
  change Real.cos x=Real.cos u at Hc
  have Hxu : x=u := Real.injOn_cos ⟨hx.1.1.le,hx.1.2.trans θ.property.2.le⟩
    ⟨hu.1.1.le,hu.1.2.trans θ.property.2.le⟩ Hc
  subst u
  have Hs : 0<Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1.1 (hx.1.2.trans_lt θ.property.2)
  have Hr := congrArg (fun q : Space3 => q 0) He
  have Hi := congrArg (fun q : Space3 => q 1) He
  change Real.sin x*Real.cos y=Real.sin x*Real.cos v at Hr
  change Real.sin x*Real.sin y=Real.sin x*Real.sin v at Hi
  have hyc : Real.cos y=Real.cos v := mul_left_cancel₀ Hs.ne' Hr
  have hys : Real.sin y=Real.sin v := mul_left_cancel₀ Hs.ne' Hi
  have Hcomplex : ((Real.cos y:ℂ)+(Real.sin y:ℂ)*Complex.I)=
      (Real.cos v:ℂ)+(Real.sin v:ℂ)*Complex.I := by rw [hyc,hys]
  have Harg := congrArg Complex.arg Hcomplex
  simp only [Complex.ofReal_cos,Complex.ofReal_sin] at Harg
  have hy : y∈Ioc (-Real.pi) Real.pi := hx.2
  have hv : v∈Ioc (-Real.pi) Real.pi := hu.2
  rw [Complex.arg_cos_add_sin_mul_I hy,Complex.arg_cos_add_sin_mul_I hv] at Harg
  exact Prod.ext rfl Harg

theorem polarPoint_north (y : ℝ) : polarPoint 0 y=northPole := by
  apply Subtype.ext
  rw [polarPoint_read]
  simp [northPole]

/-- Genuine first fundamental area Jacobian of the actual spherical
parametrization. The two entries are the actual ambient coordinate
derivatives previously proved and the metric is their actual dot product. -/
def areaJacobian (x y : ℝ) : ℝ :=
  let q := planePoint x y
  Real.sqrt (inner ℝ (sphereDx q) (sphereDx q)*inner ℝ (sphereDy q) (sphereDy q)-
    (inner ℝ (sphereDx q) (sphereDy q))^2)

theorem area_jacobian_derivatives (x y : ℝ) :
    let q := planePoint x y
    let v := fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    let w := fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    areaJacobian x y=Real.sqrt (inner ℝ v v*inner ℝ w w-(inner ℝ v w)^2) := by
  dsimp only [areaJacobian]
  obtain ⟨H₀,H₁⟩ := sphere_raw_derivs (planePoint x y)
  rw [H₀,H₁]

theorem area_jacobian (x y : ℝ) (hx : x∈Icc 0 Real.pi) :
    areaJacobian x y=Real.sin x := by
  obtain ⟨H₀,H₁,H₂⟩ := sphere_dot_derivs (planePoint x y)
  unfold areaJacobian
  dsimp only
  rw [H₀,H₁,H₂]
  simp [planePoint,planeSingle,Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hx)]

/-- Actual parametric surface area of the genuine cap image. The single
longitude fundamental interval parametrizes every non-pole point once;
the polar edge collapses to the single genuine north pole and has density 0. -/
def capArea (θ : Theta) : ℝ :=
  ∫ x in (0:ℝ)..(θ:ℝ), ∫ y in (-Real.pi)..Real.pi, areaJacobian x y

theorem cap_area (θ : Theta) : capArea θ=2*Real.pi*(1-Real.cos (θ:ℝ)) := by
  unfold capArea
  calc
    _ = ∫ x in (0:ℝ)..(θ:ℝ), (2*Real.pi)*Real.sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le θ.property.1.le] at hx
      have hx' : x∈Icc 0 Real.pi := ⟨hx.1,hx.2.trans θ.property.2.le⟩
      have H (y : ℝ) : areaJacobian x y=Real.sin x := area_jacobian x y hx'
      simp_rw [H]
      rw [intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ = 2*Real.pi*(1-Real.cos (θ:ℝ)) := by
      rw [intervalIntegral.integral_const_mul,integral_sin,Real.cos_zero]

theorem latitude_chart_pole_singular (α : ℝ) :
    northPole∉(sphereChart (spin α)).source ∧ areaJacobian 0 α=0 := by
  constructor
  · change ¬0<spinRaw α (northPole:Space3) 0
    simp [spinRaw,northPole]
  · rw [area_jacobian 0 α ⟨le_rfl,Real.pi_pos.le⟩,Real.sin_zero]

/-- A real angle representative derived from the genuine parallel equation;
the class, not this individual real number, is the holonomy. -/
def latitudeHolonomy (θ : Theta) : AddCircle (2*Real.pi) :=
  ((-(2*Real.pi*Real.cos (θ:ℝ)):ℝ):AddCircle (2*Real.pi))

theorem holonomy_from_integral (θ : Theta) :
    latitudeHolonomy θ=
      ((-(∫ t in (0:ℝ)..2*Real.pi,
        sinOmega (point (latCurve θ t) ⟨t,lat_center t⟩)
          (curveVelocity (latCurve θ t) ⟨t,lat_center t⟩)) : ℝ):AddCircle (2*Real.pi)) := by
  rw [latitude_connection_integral]
  rfl

theorem holonomy_equals_cap (θ : Theta) :
    latitudeHolonomy θ=(capArea θ:AddCircle (2*Real.pi)) := by
  unfold latitudeHolonomy
  rw [cap_area,show 2*Real.pi*(1-Real.cos (θ:ℝ))=
    -(2*Real.pi*Real.cos (θ:ℝ))+2*Real.pi by ring,AddCircle.coe_add_period]

theorem actual_full_turn (θ : Theta) (φ : ℝ) :
    physicalRead θ (actualParallel θ φ) 0 (2*Real.pi)=
      Real.cos (φ-2*Real.pi*Real.cos (θ:ℝ)) ∧
    physicalRead θ (actualParallel θ φ) 1 (2*Real.pi)=
      Real.sin (φ-2*Real.pi*Real.cos (θ:ℝ)) := by
  rw [mul_comm (2*Real.pi) (Real.cos (θ:ℝ))]
  exact actualParallel_reads θ φ _

/-- Math Workspace anchor: h-d15535ad06858a9f
The actual positive longitude loop on the actual unit sphere, its true
Levi-Civita form, rotation and actual northern cap area. Every longitude
chart is genuine, and the translated chart basis glues across the seam. -/
theorem latitude_example (θ : Theta) :
    latitude θ (2*Real.pi)=latitude θ 0 ∧
    (∀ φ, LatitudeParallel θ (actualParallel θ φ)) ∧
    (∀ φ, physicalRead θ (actualParallel θ φ) 0 (2*Real.pi)=
      Real.cos (φ-2*Real.pi*Real.cos (θ:ℝ)) ∧
      physicalRead θ (actualParallel θ φ) 1 (2*Real.pi)=
      Real.sin (φ-2*Real.pi*Real.cos (θ:ℝ))) ∧
    capArea θ=2*Real.pi*(1-Real.cos (θ:ℝ)) ∧
    latitudeHolonomy θ=(capArea θ:AddCircle (2*Real.pi)) ∧
    (∀ p : UnitSphere, sphereGlobalK p=1) ∧
    (∀ α, northPole∉(sphereChart (spin α)).source) := by
  exact ⟨by simpa using latitude_periodic θ 0,actualParallel_is_parallel θ,actual_full_turn θ,
    cap_area θ,holonomy_equals_cap θ,sphereGlobalK_one,fun α=>(latitude_chart_pole_singular α).1⟩

def theta60 : Theta := ⟨Real.pi/3,by constructor <;> linarith [Real.pi_pos]⟩
def theta90 : Theta := ⟨Real.pi/2,by constructor <;> linarith [Real.pi_pos]⟩

theorem equator_actual_returns (φ : ℝ) :
    tangentTransport (show latitude theta90 (2*Real.pi)=latitude theta90 0 by
      simpa using latitude_periodic theta90 0) (actualParallel theta90 φ (2*Real.pi))=
      actualParallel theta90 φ 0 := by
  apply ambient_injective
  rw [transport_ambient]
  simp only [actualParallel,ambient_linear,ambient_smul,actual_frame_ambient]
  have H : Real.cos (theta90:ℝ)=0 := Real.cos_pi_div_two
  have Hp (i : Fin 2) := E_periodic theta90 0 i
  rw [zero_add] at Hp
  rw [Hp,Hp]
  simp [phase,H]

theorem latitude60_actual_reverses (φ : ℝ) :
    tangentTransport (show latitude theta60 (2*Real.pi)=latitude theta60 0 by
      simpa using latitude_periodic theta60 0) (actualParallel theta60 φ (2*Real.pi))=
      -actualParallel theta60 φ 0 := by
  apply ambient_injective
  rw [transport_ambient,← neg_one_smul ℝ (actualParallel theta60 φ 0),ambient_smul]
  simp only [actualParallel,ambient_linear,ambient_smul,actual_frame_ambient]
  have H : Real.cos (theta60:ℝ)=1/2 := Real.cos_pi_div_three
  have HP : phase theta60 φ (2*Real.pi)=φ-Real.pi := by unfold phase; rw [H]; ring
  rw [HP,Real.cos_sub_pi,Real.sin_sub_pi]
  have Hp (i : Fin 2) := E_periodic theta60 0 i
  rw [zero_add] at Hp
  rw [Hp,Hp]
  simp [phase,H,neg_smul]

/-- Math Workspace anchor: h-15df02432951c8c1
The original exercise's two exact actual latitude holonomies and cap
areas, including the nonzero area of the hemisphere despite zero rotation. -/
theorem latitude_exercise :
    (latitudeHolonomy theta60=((-Real.pi:ℝ):AddCircle (2*Real.pi))) ∧
    (latitudeHolonomy theta60=(Real.pi:AddCircle (2*Real.pi))) ∧
    capArea theta60=Real.pi ∧ latitudeHolonomy theta90=0 ∧
    capArea theta90=2*Real.pi ∧
    (∀ α, ∀ t : ↥(latTime α), sinOmega (point (latCurve theta60 α) t)
      (curveVelocity (latCurve theta60 α) t)=1/2) ∧
    (∀ α, ∀ t : ↥(latTime α), sinOmega (point (latCurve theta90 α) t)
      (curveVelocity (latCurve theta90 α) t)=0) := by
  have H60 : Real.cos (theta60:ℝ)=1/2 := Real.cos_pi_div_three
  have H90 : Real.cos (theta90:ℝ)=0 := Real.cos_pi_div_two
  have Ha : capArea theta60=Real.pi := by rw [cap_area,H60]; ring
  have Hb : capArea theta90=2*Real.pi := by rw [cap_area,H90]; ring
  refine ⟨?_,?_,Ha,?_,Hb,?_,?_⟩
  · unfold latitudeHolonomy
    rw [H60]
    congr 1
    ring
  · rw [holonomy_equals_cap,Ha]
  · unfold latitudeHolonomy
    rw [H90,mul_zero,neg_zero]
    rfl
  · intro α t
    rw [lat_connection_rate,H60]
  · intro α t
    rw [lat_connection_rate,H90]

end
end MathLibrary.DifferentialGeometry.SphereLatitude
