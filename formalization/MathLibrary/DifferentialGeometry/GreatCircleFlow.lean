import MathLibrary.DifferentialGeometry.OctantHolonomy
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace MathLibrary.DifferentialGeometry.GreatCircleFlow
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory Bundle
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv nativeTangent_velocity)
open MathLibrary.DifferentialGeometry.CurvatureExamples
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.SphereConjugate
open MathLibrary.DifferentialGeometry.OctantHolonomy

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space3" => EuclideanSpace ℝ (Fin 3)

/-- The genuine ambient unit tangent states. We prove below that this is
exactly the actual original sphere's unit curve-quotient tangent bundle. -/
def State := {s : Space3 × Space3 //
  inner ℝ s.1 s.1=1 ∧ inner ℝ s.2 s.2=1 ∧ inner ℝ s.1 s.2=0}

def stateX (s : State) : Space3 := s.val.1
def stateV (s : State) : Space3 := s.val.2

def makeState (x v : Space3) (hx : ‖x‖=1) (hv : ‖v‖=1) (h : inner ℝ x v=0) : State :=
  ⟨(x,v),by rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,hv,one_pow]; exact ⟨rfl,rfl,h⟩⟩

theorem state_x_unit (s : State) : inner ℝ (stateX s) (stateX s)=1 := s.property.1
theorem state_v_unit (s : State) : inner ℝ (stateV s) (stateV s)=1 := s.property.2.1
theorem state_orthogonal (s : State) : inner ℝ (stateX s) (stateV s)=0 := s.property.2.2
theorem state_orthogonal_symm (s : State) : inner ℝ (stateV s) (stateX s)=0 :=
  (real_inner_comm _ _).trans (state_orthogonal s)

theorem dot_explicit (v w : Space3) :
    inner ℝ v w= v 0*w 0+v 1*w 1+v 2*w 2 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three]
  change w 0*v 0+w 1*v 1+w 2*v 2=_
  ring

theorem cross_left (x v : Space3) : inner ℝ x (cross x v)=0 := by
  rw [dot_explicit]
  simp only [cross,vec3_0,vec3_1,vec3_2]
  ring

theorem cross_right (x v : Space3) : inner ℝ v (cross x v)=0 := by
  rw [dot_explicit]
  simp only [cross,vec3_0,vec3_1,vec3_2]
  ring

theorem cross_lagrange (x v : Space3) :
    inner ℝ (cross x v) (cross x v)=inner ℝ x x*inner ℝ v v-(inner ℝ x v)^2 := by
  simp only [dot_explicit,cross,vec3_0,vec3_1,vec3_2]
  ring

def stateN (s : State) : Space3 := cross (stateX s) (stateV s)

theorem state_n_unit (s : State) : inner ℝ (stateN s) (stateN s)=1 := by
  rw [stateN,cross_lagrange,state_x_unit,state_v_unit,state_orthogonal]
  norm_num

theorem state_xn (s : State) : inner ℝ (stateX s) (stateN s)=0 := cross_left _ _
theorem state_vn (s : State) : inner ℝ (stateV s) (stateN s)=0 := cross_right _ _
theorem state_nx (s : State) : inner ℝ (stateN s) (stateX s)=0 :=
  (real_inner_comm _ _).trans (state_xn s)
theorem state_nv (s : State) : inner ℝ (stateN s) (stateV s)=0 :=
  (real_inner_comm _ _).trans (state_vn s)

/-- Extend every orthonormal initial pair into an actual ambient linear
isometry, sending the original north pole and meridian tangent to x,v.
This avoids assuming that the curve belongs to a convenient special plane. -/
def frameRaw (s : State) (a : Space3) : Space3 :=
  a 0 • stateV s+a 1 • stateN s+a 2 • stateX s

theorem frame_inner (s : State) (a b : Space3) :
    inner ℝ (frameRaw s a) (frameRaw s b)=inner ℝ a b := by
  rw [dot_explicit a b]
  simp only [frameRaw,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    state_x_unit,state_v_unit,state_n_unit,state_orthogonal,state_orthogonal_symm,
    state_xn,state_vn,state_nx,state_nv]
  ring

def frameIsometry (s : State) : Space3 →ₗᵢ[ℝ] Space3 where
  toFun := frameRaw s
  map_add' a b := by
    ext i
    simp only [frameRaw,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  map_smul' r a := by
    ext i
    simp only [frameRaw,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' a := by
    have H := frame_inner s a a
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at H
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

def frame (s : State) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  LinearIsometryEquiv.ofSurjective (frameIsometry s)
    (LinearMap.surjective_of_injective (f:=(frameIsometry s).toLinearMap) (frameIsometry s).injective)

theorem frame_apply (s : State) (a : Space3) : frame s a=frameRaw s a := rfl

theorem frame_ex (s : State) : frame s ex=stateV s := by
  rw [frame_apply]
  simp [frameRaw,ex]
theorem frame_ey (s : State) : frame s ey=stateN s := by
  rw [frame_apply]
  simp [frameRaw,ey]
theorem frame_ez (s : State) : frame s ez=stateX s := by
  rw [frame_apply]
  simp [frameRaw,ez]

theorem meridian_coeff (t : ℝ) : (meridian t:Space3)=Real.cos t • ez+Real.sin t • ex := by
  ext i
  fin_cases i <;> simp [meridian,ez,ex,PiLp.add_apply,PiLp.smul_apply]

theorem tangent_coeff (t : ℝ) : edgeTvector t=(-Real.sin t) • ez+Real.cos t • ex := by
  ext i
  fin_cases i <;> simp [edgeTvector,ez,ex,PiLp.add_apply,PiLp.smul_apply]

def position (s : State) (t : ℝ) : Space3 :=
  Real.cos t • stateX s+Real.sin t • stateV s

def speedVector (s : State) (t : ℝ) : Space3 :=
  (-Real.sin t) • stateX s+Real.cos t • stateV s

/-- A global actual smooth path in the genuine sphere atlas. Its value is
the requested x cos t+v sin t; all t are allowed including poles. -/
def gamma (s : State) : ℝ→UnitSphere := edge (frame s)

theorem gamma_formula (s : State) (t : ℝ) : (gamma s t:Space3)=position s t := by
  change frame s (meridian t:Space3)=_
  rw [meridian_coeff,map_add,map_smul,map_smul,frame_ez,frame_ex]
  rfl

theorem gamma_smooth (s : State) : ContMDiff 𝓘(ℝ) (𝓘(ℝ,Plane)) ∞ (gamma s) :=
  edge_smooth (frame s)

theorem gamma_derivative (s : State) (t : ℝ) :
    HasDerivAt (sphereInclusion ∘ gamma s) (speedVector s t) t := by
  have H := ((Real.hasDerivAt_cos t).smul_const (stateX s)).add
    ((Real.hasDerivAt_sin t).smul_const (stateV s))
  change HasDerivAt (position s) (speedVector s t) t at H
  exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => gamma_formula s r)

theorem gamma_acceleration (s : State) (t : ℝ) :
    HasDerivAt (speedVector s) (-(position s t)) t := by
  have H := ((Real.hasDerivAt_sin t).neg.smul_const (stateX s)).add
    ((Real.hasDerivAt_cos t).smul_const (stateV s))
  convert H using 1
  simp [position,neg_smul,add_comm]

theorem gamma_speed_sq (s : State) (t : ℝ) :
    inner ℝ (speedVector s t) (speedVector s t)=1 := by
  simp only [speedVector,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    state_x_unit,state_v_unit,state_orthogonal,state_orthogonal_symm]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem gamma_pos_sq (s : State) (t : ℝ) :
    inner ℝ (position s t) (position s t)=1 := by
  rw [← gamma_formula,real_inner_self_eq_norm_sq,sphere_norm,one_pow]

theorem gamma_orthogonal (s : State) (t : ℝ) :
    inner ℝ (position s t) (speedVector s t)=0 := by
  simp only [position,speedVector,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    state_x_unit,state_v_unit,state_orthogonal,state_orthogonal_symm]
  ring

/-- True curve-quotient velocity, not an arbitrarily assumed vector in an
ambient plane. Every intersecting real chart gives this same tangent. -/
def gammaVelocity (s : State) (t : ℝ) : Tangent Plane (gamma s t) :=
  edgeVector (frame s) 1 0 t

theorem gamma_velocity_ambient (s : State) (t : ℝ) :
    ambientVector (gamma s t) (gammaVelocity s t)=speedVector s t := by
  change ambientVector (edge (frame s) t) (edgeVector (frame s) 1 0 t)=_
  rw [edgeVector_ambient,one_smul,zero_smul,add_zero,tangent_coeff,map_add,map_smul,map_smul,frame_ez,frame_ex]
  rfl

theorem gamma_velocity_real_derivative (s : State) (t : ℝ) :
    ambientVector (gamma s t) (gammaVelocity s t)=deriv (sphereInclusion ∘ gamma s) t := by
  rw [gamma_velocity_ambient,(gamma_derivative s t).deriv]

theorem gamma_speed_metric (s : State) (t : ℝ) :
    sphereMetric.bilinear (gamma s t) (gammaVelocity s t) (gammaVelocity s t)=1 := by
  rw [sphere_metric_ambient,gamma_velocity_ambient,gamma_speed_sq]

theorem gamma_chart_velocity (s : State) (α : ℝ) (t : ↥(timeDomain α)) :
    edgeLift (frame s) α t (curveVelocity (chartArc α).toC1Curve t)=gammaVelocity s t := by
  apply ambient_injective
  rw [chartArc_T_actual,edge_velocity_ambient]
  change _=ambientVector (edge (frame s) t) (edgeVector (frame s) 1 0 t)
  rw [edgeVector_ambient,one_smul,zero_smul,add_zero]

/-- The actual pullback of the original metric by the real chart containing
any given time is sinWarp, whose true Levi-Civita acceleration vanishes.
A chart is not assumed to contain the entire great circle. -/
theorem gamma_actual_geodesic (s : State) (α : ℝ) :
    (∀ t : ↥(timeDomain α), sphereChartParam (edgeChart (frame s) α)
      (point (chartArc α).toC1Curve t)=gamma s t) ∧
    (∀ (q : ↥angularStrip) (v w : Tangent Plane q),
      sinWarp.bilinear q v w=
        sphereMetric.bilinear (sphereChartParam (edgeChart (frame s) α) q)
          (differential (sphereChartParam (edgeChart (frame s) α))
            (sphereChartParam_smooth (edgeChart (frame s) α)) v)
          (differential (sphereChartParam (edgeChart (frame s) α))
            (sphereChartParam_smooth (edgeChart (frame s) α)) w)) ∧
    IsGeodesic sinWarp (chartArc α) :=
  ⟨fun t=>edge_lift_eq (frame s) α t,
    sphere_actual_pullback (edgeChart (frame s) α),chartArc_geodesic α⟩

theorem every_time_in_geodesic_chart (s : State) (t : ℝ) :
    ∃ α : ℝ, (t∈timeDomain α) ∧
      sphereParam (edgeChart (frame s) α)
        (MathLibrary.DifferentialGeometry.OneFormPullback.planePoint (t+α) 0)=gamma s t ∧
      IsGeodesic sinWarp (chartArc α) :=
  ⟨Real.pi/2-t,centered_member t,edge_chart_param (frame s) _ t,chartArc_geodesic _⟩

theorem gamma_initial (s : State) :
    (gamma s 0:Space3)=stateX s ∧ ambientVector (gamma s 0) (gammaVelocity s 0)=stateV s := by
  rw [gamma_formula,gamma_velocity_ambient]
  simp [position,speedVector]

/-- The explicit state map is intrinsically closed on the actual unit
tangent states, because both vector norms and tangency are verified. -/
def flow (t : ℝ) (s : State) : State :=
  ⟨(position s t,speedVector s t),gamma_pos_sq s t,gamma_speed_sq s t,gamma_orthogonal s t⟩

theorem flow_formula (t : ℝ) (s : State) :
    (flow t s).val=(position s t,speedVector s t) := rfl

theorem flow_zero (s : State) : flow 0 s=s := by
  apply Subtype.ext
  apply Prod.ext
  · change position s 0=stateX s
    simp [position]
  · change speedVector s 0=stateV s
    simp [speedVector]

theorem flow_add (t r : ℝ) (s : State) : flow (t+r) s=flow t (flow r s) := by
  apply Subtype.ext
  apply Prod.ext
  · change position s (t+r)=Real.cos t • position s r+Real.sin t • speedVector s r
    ext i
    simp only [position,speedVector,Real.cos_add,Real.sin_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change speedVector s (t+r)=(-Real.sin t) • position s r+Real.cos t • speedVector s r
    ext i
    simp only [position,speedVector,Real.cos_add,Real.sin_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring

theorem flow_inverse (t : ℝ) (s : State) : flow (-t) (flow t s)=s := by
  rw [← flow_add,neg_add_cancel,flow_zero]

theorem flow_cos_read (s : State) (t : ℝ) :
    inner ℝ (position s t) (stateX s)=Real.cos t := by
  rw [position,inner_add_left,real_inner_smul_left,real_inner_smul_left,state_x_unit,state_orthogonal_symm]
  ring

theorem flow_sin_read (s : State) (t : ℝ) :
    inner ℝ (position s t) (stateV s)=Real.sin t := by
  rw [position,inner_add_left,real_inner_smul_left,real_inner_smul_left,state_orthogonal,state_v_unit]
  ring

theorem flow_return_iff (s : State) (t : ℝ) :
    flow t s=s ↔ Real.cos t=1 ∧ Real.sin t=0 := by
  constructor
  · intro h
    have hx : position s t=stateX s := congrArg (fun z : State=>stateX z) h
    constructor
    · rw [← flow_cos_read s t,hx,state_x_unit]
    · rw [← flow_sin_read s t,hx,state_orthogonal]
  · rintro ⟨hc,hs⟩
    apply Subtype.ext
    apply Prod.ext
    · change position s t=stateX s
      simp [position,hc,hs]
    · change speedVector s t=stateV s
      simp [speedVector,hc,hs]

theorem flow_all_periods (s : State) (t : ℝ) :
    flow t s=s ↔ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=t := by
  rw [flow_return_iff]
  constructor
  · intro h
    exact (Real.cos_eq_one_iff t).mp h.1
  · intro h
    have hc := (Real.cos_eq_one_iff t).mpr h
    have hs := Real.sin_sq_add_cos_sq t
    rw [hc,one_pow] at hs
    exact ⟨hc,by nlinarith⟩

theorem flow_full_period (s : State) : flow (2*Real.pi) s=s := by
  rw [flow_return_iff,Real.cos_two_pi,Real.sin_two_pi]
  exact ⟨rfl,rfl⟩

theorem flow_antipodal (s : State) :
    (flow Real.pi s).val=(-stateX s,-stateV s) := by
  change (position s Real.pi,speedVector s Real.pi)=_
  simp [position,speedVector]

theorem no_shorter_positive_period (s : State) (t : ℝ) (ht : 0<t) (h : flow t s=s) :
    2*Real.pi≤t := by
  by_contra hn
  have hlt : t<2*Real.pi := lt_of_not_ge hn
  have hcos := ((flow_return_iff s t).mp h).1
  have H := (Real.cos_eq_one_iff_of_lt_of_lt (show -(2*Real.pi)<t by linarith [Real.pi_pos]) hlt).mp hcos
  linarith

/-- Every genuine curve-quotient tangent is represented by an actual
ambient orthogonal vector: differentiate the sphere constraint along a
representative and use the genuine manifold chain rule. -/
theorem tangent_ambient_orthogonal (p : UnitSphere) (v : Tangent Plane p) :
    inner ℝ (p:Space3) (ambientVector p v)=0 := by
  refine Quotient.inductionOn v ?_
  intro γ
  change inner ℝ (p:Space3) (ambientVector p (cls γ))=0
  have hγ := γ.smooth.contMDiffAt (γ.domain_open.mem_nhds γ.zero_mem)
  have hd := hγ.mdifferentiableAt (by simp)
  have hi := sphereInclusion_smooth.mdifferentiableAt (by simp) (x:=γ.toFun 0)
  have HF := mfderiv_comp 0 hi hd
  have HH := congrArg (fun A => A (1:ℝ)) HF
  change mfderiv 𝓘(ℝ) (𝓘(ℝ,Space3)) (sphereInclusion ∘ γ.toFun) 0 1 =
    mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) sphereInclusion (γ.toFun 0)
      (mfderiv 𝓘(ℝ) (𝓘(ℝ,Plane)) γ.toFun 0 1) at HH
  rw [γ.at_zero] at HH
  have HV := nativeTangent_velocity γ
  have HV' := congrArg (fun a : Plane =>
    (mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) sphereInclusion p) a) HV
  have Hread := HH.trans HV'.symm
  change _=ambientVector p (cls γ) at Hread
  rw [mfderiv_eq_fderiv] at Hread
  change (fderiv ℝ (sphereInclusion ∘ γ.toFun) 0) (1:ℝ)=_ at Hread
  rw [fderiv_apply_one_eq_deriv] at Hread
  have Hsmooth := (sphereInclusion_smooth.contMDiffAt.comp 0 hγ).contDiffAt
  have Hder : HasDerivAt (sphereInclusion ∘ γ.toFun) (ambientVector p (cls γ)) 0 := by
    rw [← Hread]
    exact (Hsmooth.differentiableAt (by simp)).hasDerivAt
  have Hconst (r : ℝ) : inner ℝ ((sphereInclusion ∘ γ.toFun) r) ((sphereInclusion ∘ γ.toFun) r)=1 := by
    change inner ℝ ((γ.toFun r):Space3) ((γ.toFun r):Space3)=1
    rw [real_inner_self_eq_norm_sq,sphere_norm,one_pow]
  have H0 : HasDerivAt (fun r=>inner ℝ ((sphereInclusion ∘ γ.toFun) r)
    ((sphereInclusion ∘ γ.toFun) r)) 0 0 := by
    simpa only [Hconst] using hasDerivAt_const (0:ℝ) (1:ℝ)
  have H := (Hder.inner ℝ Hder).unique H0
  change inner ℝ ((γ.toFun 0):Space3) (ambientVector p (cls γ))+
    inner ℝ (ambientVector p (cls γ)) ((γ.toFun 0):Space3)=0 at H
  rw [γ.at_zero] at H
  have Hsymm := real_inner_comm (p:Space3) (ambientVector p (cls γ))
  linarith

/-- The exact actual original unit-tangent space, expressed using the
source's genuine curve quotients and induced Riemannian metric. -/
def TrueUnitState := {q : Σ p : UnitSphere, Tangent Plane p //
  sphereMetric.bilinear q.1 q.2 q.2=1}

def toState (q : TrueUnitState) : State :=
  ⟨((q.val.1:Space3),ambientVector q.val.1 q.val.2),by
    refine ⟨?_,?_,tangent_ambient_orthogonal q.val.1 q.val.2⟩
    · rw [real_inner_self_eq_norm_sq,sphere_norm,one_pow]
    · rw [← sphere_metric_ambient]
      exact q.property⟩

def fromState (s : State) : TrueUnitState :=
  ⟨⟨gamma s 0,gammaVelocity s 0⟩,gamma_speed_metric s 0⟩

theorem toState_fromState (s : State) : toState (fromState s)=s := by
  apply Subtype.ext
  apply Prod.ext
  · exact (gamma_initial s).1
  · exact (gamma_initial s).2

theorem toState_injective : Function.Injective toState := by
  rintro ⟨⟨p,v⟩,hp⟩ ⟨⟨q,w⟩,hq⟩ H
  have Hp : p=q := Subtype.ext (congrArg (fun z : State=>stateX z) H)
  subst q
  have Hv : v=w := ambient_injective p (congrArg (fun z : State=>stateV z) H)
  subst w
  rfl

theorem fromState_toState (q : TrueUnitState) : fromState (toState q)=q :=
  toState_injective (toState_fromState (toState q))

def actualStateEquiv : TrueUnitState ≃ State where
  toFun := toState
  invFun := fromState
  left_inv := fromState_toState
  right_inv := toState_fromState

/-- The actual geodesic flow on true unit tangent states. -/
def actualFlow (t : ℝ) (q : TrueUnitState) : TrueUnitState :=
  fromState (flow t (toState q))

theorem actualFlow_is_curve (t : ℝ) (s : State) :
    actualFlow t (fromState s)=⟨⟨gamma s t,gammaVelocity s t⟩,gamma_speed_metric s t⟩ := by
  apply toState_injective
  rw [actualFlow,toState_fromState,toState_fromState]
  apply Subtype.ext
  apply Prod.ext
  · exact (gamma_formula s t).symm
  · exact (gamma_velocity_ambient s t).symm

theorem actualFlow_zero (q : TrueUnitState) : actualFlow 0 q=q := by
  rw [actualFlow,flow_zero,fromState_toState]

theorem actualFlow_add (t r : ℝ) (q : TrueUnitState) : actualFlow (t+r) q=actualFlow t (actualFlow r q) := by
  unfold actualFlow
  rw [toState_fromState,flow_add]

theorem actualFlow_periods (q : TrueUnitState) (t : ℝ) :
    actualFlow t q=q ↔ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=t := by
  rw [← flow_all_periods (toState q)]
  constructor
  · intro h
    have H := congrArg toState h
    rwa [actualFlow,toState_fromState] at H
  · intro h
    rw [actualFlow,h,fromState_toState]

/-- Math Workspace anchor: h-bfaafa01d965a316
Original Exercise 20.1: each oriented actual unit tangent orbit is the
explicit great circle and its actual flow has least positive period 2π. -/
theorem sphere_flow_exercise (s : State) :
    (∀ t : ℝ, (gamma s t:Space3)=position s t ∧
      HasDerivAt (sphereInclusion ∘ gamma s) (speedVector s t) t ∧
      HasDerivAt (speedVector s) (-position s t) t ∧
      sphereMetric.bilinear (gamma s t) (gammaVelocity s t) (gammaVelocity s t)=1) ∧
    (∀ t : ℝ, ∃ α : ℝ, t∈timeDomain α ∧
      sphereParam (edgeChart (frame s) α)
        (MathLibrary.DifferentialGeometry.OneFormPullback.planePoint (t+α) 0)=gamma s t ∧
      IsGeodesic sinWarp (chartArc α)) ∧
    ((gamma s 0:Space3)=stateX s ∧ ambientVector (gamma s 0) (gammaVelocity s 0)=stateV s) ∧
    (∀ t : ℝ, actualFlow t (fromState s)=⟨⟨gamma s t,gammaVelocity s t⟩,gamma_speed_metric s t⟩) ∧
    flow (2*Real.pi) s=s ∧ (∀ t : ℝ, 0<t → flow t s=s → 2*Real.pi≤t) ∧
    (flow Real.pi s).val=(-stateX s,-stateV s) :=
  ⟨fun t=>⟨gamma_formula s t,gamma_derivative s t,gamma_acceleration s t,gamma_speed_metric s t⟩,
    every_time_in_geodesic_chart s,gamma_initial s,fun t=>actualFlow_is_curve t s,
    flow_full_period s,no_shorter_positive_period s,flow_antipodal s⟩

end
end MathLibrary.DifferentialGeometry.GreatCircleFlow
