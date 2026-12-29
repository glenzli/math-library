import MathLibrary.DifferentialGeometry.BoundaryGeodesicCurvature
import MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.DifferentialGeometry.OctantHolonomy
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory Bundle
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.WarpedSectional
open MathLibrary.DifferentialGeometry.CurvatureExamples
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.SphereConjugate
open MathLibrary.DifferentialGeometry.SphereLatitude

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space3" => EuclideanSpace ℝ (Fin 3)

/-- Genuine radius-R sphere, with the actual radius embedding obtained
from the verified genuine unit sphere by ambient dilation. -/
abbrev RadiusSphere (R : ℝ) := {p : Space3 // p 0^2+p 1^2+p 2^2=R^2}

def radiusEmbedding (R : ℝ) (p : UnitSphere) : Space3 := R • (p:Space3)

theorem radius_embedding_smooth (R : ℝ) :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) ∞ (radiusEmbedding R) := by
  let L : Space3 →L[ℝ] Space3 := R • ContinuousLinearMap.id ℝ Space3
  exact L.contDiff.contMDiff.comp sphereInclusion_smooth

def radiusPoint (R : ℝ) (p : UnitSphere) : RadiusSphere R :=
  ⟨radiusEmbedding R p,by
    have H := p.property
    simp [radiusEmbedding,PiLp.smul_apply,smul_eq_mul]
    linear_combination R^2*H⟩

def unitPoint (R : ℝ) (hR : 0<R) (p : RadiusSphere R) : UnitSphere :=
  ⟨R⁻¹ • (p:Space3),by
    have H := p.property
    simp [PiLp.smul_apply,smul_eq_mul]
    field_simp [hR.ne']
    exact H⟩

def radiusHomeo (R : ℝ) (hR : 0<R) : UnitSphere ≃ₜ RadiusSphere R where
  toFun := radiusPoint R
  invFun := unitPoint R hR
  left_inv p := by
    apply Subtype.ext
    change R⁻¹ • (R • (p:Space3))=(p:Space3)
    rw [smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  right_inv p := by
    apply Subtype.ext
    change R • (R⁻¹ • (p:Space3))=(p:Space3)
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk _

/-- The differential of the actual radius embedding, in every genuine
quotient tangent fiber, is the scaled differential of the actual inclusion. -/
theorem radius_component_differential (R : ℝ) (p : UnitSphere) (v : Tangent Plane p) (k : Fin 3) :
    dFunction (embeddingComponent (radiusEmbedding R) k)
      (embeddingComponent_smooth (radiusEmbedding R) (radius_embedding_smooth R) k) p v=
      R*dFunction (embeddingComponent sphereInclusion k)
        (embeddingComponent_smooth sphereInclusion sphereInclusion_smooth k) p v := by
  let e := chartAt Plane p
  have he : e∈maximalAtlas (𝓘(ℝ,Plane)) ∞ UnitSphere := chart_mem_maximalAtlas p
  have hp : p∈e.source := mem_chart_source Plane p
  rw [dFunction,localDf_coordinate (he:=he) (hp:=hp),dFunction,localDf_coordinate (he:=he) (hp:=hp)]
  have H : ContDiffOn ℝ ∞ (embeddingComponent sphereInclusion k ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((embeddingComponent_smooth sphereInclusion sphereInclusion_smooth k).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas he))
  have Hd := ((H.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)).hasFDerivAt
  have HS := Hd.const_mul R
  change HasFDerivAt (embeddingComponent (radiusEmbedding R) k ∘ e.symm) _ (e p) at HS
  rw [HS.fderiv]
  rfl

theorem radius_field_read (R : ℝ) (p : UnitSphere) (v w : Tangent Plane p) :
    inducedField (radiusEmbedding R) (radius_embedding_smooth R) p v w=
      R^2*sphereMetric.bilinear p v w := by
  change _ = R^2 * inducedField sphereInclusion sphereInclusion_smooth p v w
  rw [induced_reading,induced_reading,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [radius_component_differential,radius_component_differential]
  ring

def radiusMetric (R : ℝ) (hR : 0<R) : RiemannianMetric (ι:=Fin 2) (M:=UnitSphere) where
  bilinear := inducedField (radiusEmbedding R) (radius_embedding_smooth R)
  symmetric p v w := by rw [radius_field_read,radius_field_read,sphereMetric.symmetric]
  positive p v hv := by rw [radius_field_read]; exact mul_pos (sq_pos_of_pos hR) (sphereMetric.positive p v hv)
  smooth := induced_smooth _ _

theorem radius_metric_ambient (R : ℝ) (hR : 0<R) (p : UnitSphere) (v w : Tangent Plane p) :
    (radiusMetric R hR).bilinear p v w=
      inner ℝ (R • ambientVector p v) (R • ambientVector p w) := by
  change inducedField (radiusEmbedding R) (radius_embedding_smooth R) p v w=_
  rw [radius_field_read,sphere_metric_ambient,real_inner_smul_left,real_inner_smul_right]
  ring

def radiusChartMetric (R : ℝ) (hR : 0<R) : Metric angularStrip :=
  constantScaled sinWarp R hR

theorem radius_chart_actual (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3)
    (q : ↥angularStrip) (v w : Tangent Plane q) :
    (radiusChartMetric R hR).bilinear q v w=
      (radiusMetric R hR).bilinear (sphereChartParam A q)
        (differential (sphereChartParam A) (sphereChartParam_smooth A) v)
        (differential (sphereChartParam A) (sphereChartParam_smooth A) w) := by
  change constantScaledField sinWarp R q v w=
    inducedField (radiusEmbedding R) (radius_embedding_smooth R) _ _ _
  rw [constantScaled_reading,radius_field_read,sphere_actual_pullback]

theorem radius_connection (R : ℝ) (hR : 0<R) :
    leviCivita (radiusChartMetric R hR)=leviCivita sinWarp :=
  constantScaled_connection sinWarp R hR

theorem radius_K (R : ℝ) (hR : 0<R) (q : ↥angularStrip) :
    sectionalCurvature (radiusChartMetric R hR) q (wholeSection q rfl)=(R^2)⁻¹ := by
  unfold radiusChartMetric
  rw [constantScaled_sectional,sin_warp_K,mul_one]

def ex : Space3 := vec3 1 0 0
def ey : Space3 := vec3 0 1 0
def ez : Space3 := vec3 0 0 1

def cycleRaw (v : Space3) : Space3 := vec3 (v 2) (v 0) (v 1)
def cycleInv (v : Space3) : Space3 := vec3 (v 1) (v 2) (v 0)

/-- Genuine orientation-preserving cyclic permutation of the three
coordinate axes. The positive octant boundary traverses z→x→y→z. -/
def cycle : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun := cycleRaw
  invFun := cycleInv
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' r v := by ext i; fin_cases i <;> rfl
  norm_map' v := by
    change ‖cycleRaw v‖=‖v‖
    have H : ‖cycleRaw v‖^2=‖v‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
      simp [cycleRaw]
      ring
    nlinarith [norm_nonneg v,norm_nonneg (cycleRaw v)]

theorem cycle_ex : cycle ex=ey := by ext i; fin_cases i <;> rfl
theorem cycle_ey : cycle ey=ez := by ext i; fin_cases i <;> rfl
theorem cycle_ez : cycle ez=ex := by ext i; fin_cases i <;> rfl
theorem cycle_three (v : Space3) : cycle (cycle (cycle v))=v := by ext i; fin_cases i <;> rfl

def sphereRotate (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : UnitSphere) : UnitSphere :=
  ⟨A (p:Space3),norm_sphere _ (by rw [A.norm_map,sphere_norm])⟩

def edge (A : Space3 ≃ₗᵢ[ℝ] Space3) (t : ℝ) : UnitSphere := sphereRotate A (meridian t)
def edgeChart (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  A.symm.trans (rotation α)

theorem edge_chart_param (A : Space3 ≃ₗᵢ[ℝ] Space3) (α t : ℝ) :
    sphereParam (edgeChart A α) (planePoint (t+α) 0)=edge A t := by
  apply Subtype.ext
  change A ((rotation α).symm (sphereRaw (planePoint (t+α) 0)))=A (meridian t:Space3)
  exact congrArg A (congrArg Subtype.val (meridian_chart_param α t))

theorem edge_smooth (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ,Plane)) ∞ (edge A) := by
  intro t
  let α := Real.pi/2-t
  have ht : t∈timeDomain α := centered_member t
  have hq := meridian_span α ⟨t,ht⟩
  have H : ContMDiffAt (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ (sphereParam (edgeChart A α))
      (planePoint (t+α) 0) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (sphereChart_mem (edgeChart A α))).contMDiffAt
      ((sphereChart (edgeChart A α)).open_target.mem_nhds hq)
  have Hq : ContDiff ℝ ∞ (fun u : ℝ => planePoint (u+α) 0) :=
    ((contDiff_id.add contDiff_const).smul contDiff_const).add contDiff_const
  have HH := H.comp t (contMDiffAt_iff_contDiffAt.mpr (Hq.contDiffAt))
  convert HH using 1
  funext u
  exact (edge_chart_param A α u).symm

theorem edge_lift_eq (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α)) :
    sphereChartParam (edgeChart A α) (point (chartArc α).toC1Curve t)=edge A t :=
  edge_chart_param A α t

def edgeLift (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α))
    (v : Tangent Plane (point (chartArc α).toC1Curve t)) : Tangent Plane (edge A t) :=
  tangentTransport (edge_lift_eq A α t) (differential (sphereChartParam (edgeChart A α))
    (sphereChartParam_smooth (edgeChart A α)) v)

theorem edgeLift_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α))
    (v : Tangent Plane (point (chartArc α).toC1Curve t)) :
    ambientVector (edge A t) (edgeLift A α t v)=
    ambientVector (sphereChartParam (edgeChart A α) (point (chartArc α).toC1Curve t))
      (differential (sphereChartParam (edgeChart A α)) (sphereChartParam_smooth (edgeChart A α)) v) :=
  transport_ambient (edge_lift_eq A α t) _

theorem edgeLift_add (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α))
    (v w : Tangent Plane (point (chartArc α).toC1Curve t)) :
    edgeLift A α t (v+w)=edgeLift A α t v+edgeLift A α t w := by
  apply ambient_injective
  rw [ambient_linear,edgeLift_ambient,map_add,ambient_linear,edgeLift_ambient,edgeLift_ambient]

theorem edgeLift_smul (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α))
    (r : ℝ) (v : Tangent Plane (point (chartArc α).toC1Curve t)) :
    edgeLift A α t (r • v)=r • edgeLift A α t v := by
  apply ambient_injective
  rw [ambient_smul,edgeLift_ambient,map_smul,ambient_smul,edgeLift_ambient]

theorem edge_basis_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α)) (i : Fin 2) :
    ambientVector (edge A t) (edgeLift A α t (tangentBasis (point (chartArc α).toC1Curve t) i))=
      A (ambientVector (meridian t) (chartLift α t (tangentBasis (point (chartArc α).toC1Curve t) i))) := by
  rw [edgeLift_ambient,chart_ambient_basis,chartLift_ambient_basis]
  rfl

def edgeTvector (t : ℝ) : Space3 := vec3 (Real.cos t) 0 (-Real.sin t)
def edgeNvector : Space3 := ey

theorem edge_velocity_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α)) :
    ambientVector (edge A t) (edgeLift A α t (tangentBasis (point (chartArc α).toC1Curve t) 0))=
      A (edgeTvector t) := by
  rw [edge_basis_ambient,← chartArc_T_actual,local_velocity_ambient]
  rfl

theorem edge_normal_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α)) :
    ambientVector (edge A t)
      (edgeLift A α t ((Real.sin (t+α))⁻¹ • tangentBasis (point (chartArc α).toC1Curve t) 1))=
      A edgeNvector := by
  rw [edgeLift_smul,ambient_smul,edge_basis_ambient,← map_smul,← ambient_smul,← chartLift_smul]
  have Hn := normalField_actual α (fun _ => (1:ℝ)) contDiff_const t
  change (normalField α (fun _ => (1:ℝ)) contDiff_const).toFun t=(1/Real.sin (t+α)) • _ at Hn
  rw [one_div] at Hn
  rw [← Hn,local_field_ambient]
  simp [edgeNvector,ey,normalBasis]

/-- Real chart components of a transported vector: constant along the
meridional tangent and constant along the genuine parallel normal. -/
def edgeComp (α u v : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if i=0 then u else v/Real.sin (t+α)

theorem edgeComp_c1 (α u v : ℝ) (i : Fin 2) :
    ContDiffOn ℝ 1 (edgeComp α u v i) (timeDomain α) := by
  fin_cases i
  · exact contDiffOn_const
  · change ContDiffOn ℝ 1 (fun t => v/Real.sin (t+α)) (timeDomain α)
    exact contDiffOn_const.div
      (Real.contDiff_sin.comp (contDiff_id.add contDiff_const)).contDiffOn
      (fun t ht => (Real.sin_pos_of_pos_of_lt_pi (angle_positive α ⟨t,ht⟩).1 (angle_positive α ⟨t,ht⟩).2).ne')

def edgeField (α u v : ℝ) : AlongField (chartArc α).toC1Curve :=
  fieldFromComponents (chartArc α).toC1Curve (edgeComp α u v) (edgeComp_c1 α u v)

theorem edgeField_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (α u v : ℝ) (t : ↥(timeDomain α)) :
    ambientVector (edge A t) (edgeLift A α t ((edgeField α u v).toFun t))=
      A (u • edgeTvector t+v • edgeNvector) := by
  change ambientVector (edge A t) (edgeLift A α t (sectionFromComponents _ (edgeComp α u v) t))=_
  rw [sectionFromComponents,Fin.sum_univ_two]
  change ambientVector (edge A t)
    (edgeLift A α t (u • tangentBasis (point (chartArc α).toC1Curve t) 0+
      (v/Real.sin (t+α)) • tangentBasis (point (chartArc α).toC1Curve t) 1))=_
  rw [div_eq_mul_inv,← smul_smul,edgeLift_add,edgeLift_smul,edgeLift_smul,ambient_linear,
    ambient_smul,ambient_smul,edge_velocity_ambient,edge_normal_ambient,map_add,map_smul,map_smul]

theorem edge_cov_read (R : ℝ) (hR : 0<R) (α : ℝ) (Y : AlongField (chartArc α).toC1Curve)
    (t : ↥(timeDomain α)) (i : Fin 2) :
    covComponent (leviCivita (radiusChartMetric R hR)) (chartArc α).toC1Curve Y t i=
      deriv (alongCoord (chartArc α).toC1Curve Y.toFun i) t+
        if i=0 then 0 else Real.cos (t+α)/Real.sin (t+α)*
          alongCoord (chartArc α).toC1Curve Y.toFun 1 t := by
  rw [radius_connection]
  unfold covComponent
  fin_cases i <;>
    simp [leviCivita_coefficients,chartArc_velocity_component,Fin.sum_univ_two,
      sinGamma_PP,sinGamma_PQ,chartArc_x]

theorem edgeField_parallel (R : ℝ) (hR : 0<R) (α u v : ℝ) (t : ↥(timeDomain α)) (i : Fin 2) :
    covComponent (leviCivita (radiusChartMetric R hR)) (chartArc α).toC1Curve (edgeField α u v) t i=0 := by
  rw [edge_cov_read]
  change deriv (alongCoord (chartArc α).toC1Curve (sectionFromComponents _ (edgeComp α u v)) i) t+_=_
  rw [component_deriv]
  simp only [edgeField,fieldFromComponents,section_coordinates]
  fin_cases i
  · change deriv (fun _:ℝ=>u) (t:ℝ)+0=0
    simp
  · change deriv (fun r => v/Real.sin (r+α)) (t:ℝ)+Real.cos (t+α)/Real.sin (t+α)*(v/Real.sin (t+α))=0
    have hsin : Real.sin ((t:ℝ)+α)≠0 := (Real.sin_pos_of_pos_of_lt_pi
      (angle_positive α t).1 (angle_positive α t).2).ne'
    have HDsin : HasDerivAt (fun r => Real.sin (r+α)) (Real.cos (t+α)) (t:ℝ) := by
      convert (Real.hasDerivAt_sin ((t:ℝ)+α)).comp (t:ℝ) ((hasDerivAt_id (t:ℝ)).add_const α) using 1
      simp
    have H := (hasDerivAt_const (t:ℝ) v).div HDsin hsin
    change HasDerivAt (fun r => v/Real.sin (r+α)) _ (t:ℝ) at H
    rw [H.deriv]
    field_simp [hsin]
    ring

/-- Unique globally glued actual tangent field from a transported real
pair, constructed using actual charts and independently verified ambient
readings on every overlap. -/
def edgeVector (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v t : ℝ) : Tangent Plane (edge A t) :=
  let α := Real.pi/2-t
  let τ : ↥(timeDomain α) := ⟨t,centered_member t⟩
  edgeLift A α τ ((edgeField α u v).toFun τ)

theorem edgeVector_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v t : ℝ) :
    ambientVector (edge A t) (edgeVector A u v t)=A (u • edgeTvector t+v • edgeNvector) :=
  edgeField_ambient A (Real.pi/2-t) u v ⟨t,centered_member t⟩

theorem edgeField_glues (A : Space3 ≃ₗᵢ[ℝ] Space3) (α u v : ℝ) (t : ↥(timeDomain α)) :
    edgeLift A α t ((edgeField α u v).toFun t)=edgeVector A u v t := by
  apply ambient_injective
  rw [edgeField_ambient,edgeVector_ambient]

def IsEdgeParallel (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3)
    (V : ∀ t : ℝ, Tangent Plane (edge A t)) : Prop :=
  ∀ α : ℝ, ∃ Y : AlongField (chartArc α).toC1Curve,
    (∀ t : ↥(timeDomain α), ∀ i,
      covComponent (leviCivita (radiusChartMetric R hR)) (chartArc α).toC1Curve Y t i=0) ∧
    ∀ t : ↥(timeDomain α), edgeLift A α t (Y.toFun t)=V t

theorem edgeVector_parallel (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v : ℝ) :
    IsEdgeParallel R hR A (edgeVector A u v) := by
  intro α
  exact ⟨edgeField α u v,edgeField_parallel R hR α u v,edgeField_glues A α u v⟩

/-- The arclength-rescaled true great-circle acceleration is zero. In
every actual angular chart the meridian is genuinely geodesic; scaling
the actual radius metric leaves its genuine LC connection unchanged. -/
theorem edge_geodesic (R : ℝ) (hR : 0<R) (α : ℝ) :
    IsGeodesic (radiusChartMetric R hR) (chartArc α) := by
  intro t
  change covDerivative (leviCivita (radiusChartMetric R hR)) (chartArc α).toC1Curve (velocityAlong (chartArc α)) t=0
  rw [radius_connection]
  exact chartArc_geodesic α t

theorem edge_direction_parallel (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    IsEdgeParallel R hR A (edgeVector A 1 0) := edgeVector_parallel R hR A 1 0


theorem edge_basis1_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (t : ↥(timeDomain α)) :
    ambientVector (edge A t)
      (edgeLift A α t (tangentBasis (point (chartArc α).toC1Curve t) 1))=
      Real.sin (t+α) • A edgeNvector := by
  have H := edge_normal_ambient A α t
  rw [edgeLift_smul,ambient_smul] at H
  have hs := (Real.sin_pos_of_pos_of_lt_pi (angle_positive α t).1 (angle_positive α t).2).ne'
  rw [← H,smul_smul,mul_inv_cancel₀ hs,one_smul]

theorem edge_local_ambient (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (Y : AlongField (chartArc α).toC1Curve)
    (t : ↥(timeDomain α)) :
    ambientVector (edge A t) (edgeLift A α t (Y.toFun t))=
      A (alongCoord (chartArc α).toC1Curve Y.toFun 0 t • edgeTvector t+
        (Real.sin (t+α)*alongCoord (chartArc α).toC1Curve Y.toFun 1 t) • edgeNvector) := by
  rw [← components_expand (chartArc α).toC1Curve Y.toFun t,sectionFromComponents,Fin.sum_univ_two,
    edgeLift_add,edgeLift_smul,edgeLift_smul,ambient_linear,ambient_smul,ambient_smul,
    edge_velocity_ambient,edge_basis1_ambient,map_add,map_smul,map_smul,smul_smul,mul_comm]

theorem edgeT_norm (t : ℝ) : inner ℝ (edgeTvector t) (edgeTvector t)=1 := by
  unfold edgeTvector
  rw [vec3_dot]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem edgeN_norm : inner ℝ edgeNvector edgeNvector=1 := by
  unfold edgeNvector ey
  rw [vec3_dot]
  norm_num

theorem edgeTN_orthogonal (t : ℝ) : inner ℝ (edgeTvector t) edgeNvector=0 := by
  unfold edgeTvector edgeNvector ey
  rw [vec3_dot]
  ring

def edgeRead (A : Space3 ≃ₗᵢ[ℝ] Space3) (V : ∀ t : ℝ, Tangent Plane (edge A t)) (i : Fin 2)
    (t : ℝ) : ℝ :=
  inner ℝ (ambientVector (edge A t) (V t)) (A (if i=0 then edgeTvector t else edgeNvector))

theorem edge_local_reads (A : Space3 ≃ₗᵢ[ℝ] Space3) (α : ℝ) (Y : AlongField (chartArc α).toC1Curve)
    (t : ↥(timeDomain α)) (i : Fin 2) :
    inner ℝ (ambientVector (edge A t) (edgeLift A α t (Y.toFun t)))
      (A (if i=0 then edgeTvector t else edgeNvector))=
      if i=0 then alongCoord (chartArc α).toC1Curve Y.toFun 0 t
      else Real.sin (t+α)*alongCoord (chartArc α).toC1Curve Y.toFun 1 t := by
  rw [edge_local_ambient,A.inner_map_map,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  fin_cases i
  · change alongCoord (chartArc α).toC1Curve Y.toFun 0 t * inner ℝ (edgeTvector t) (edgeTvector t) +
      (Real.sin (t+α)*alongCoord (chartArc α).toC1Curve Y.toFun 1 t) * inner ℝ edgeNvector (edgeTvector t)=_
    have H : inner ℝ edgeNvector (edgeTvector t)=0 := (real_inner_comm _ _).trans (edgeTN_orthogonal t)
    rw [edgeT_norm,H]
    norm_num
  · change alongCoord (chartArc α).toC1Curve Y.toFun 0 t * inner ℝ (edgeTvector t) edgeNvector +
      (Real.sin (t+α)*alongCoord (chartArc α).toC1Curve Y.toFun 1 t) * inner ℝ edgeNvector edgeNvector=_
    rw [edgeTN_orthogonal,edgeN_norm]
    norm_num

theorem edgeVector_reads (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v t : ℝ) :
    edgeRead A (edgeVector A u v) 0 t=u ∧ edgeRead A (edgeVector A u v) 1 t=v := by
  unfold edgeRead
  rw [edgeVector_ambient]
  constructor
  · change inner ℝ (A (u • edgeTvector t+v • edgeNvector)) (A (edgeTvector t))=u
    have H : inner ℝ edgeNvector (edgeTvector t)=0 := (real_inner_comm _ _).trans (edgeTN_orthogonal t)
    rw [A.inner_map_map,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      edgeT_norm,H]
    ring
  · change inner ℝ (A (u • edgeTvector t+v • edgeNvector)) (A edgeNvector)=v
    rw [A.inner_map_map,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      edgeTN_orthogonal,edgeN_norm]
    ring

/-- Any genuine parallel field has constant physical meridional and
normal components, independently of which real angular chart is used. -/
theorem edgeRead_derivative_zero (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3)
    (V : ∀ t : ℝ, Tangent Plane (edge A t)) (hV : IsEdgeParallel R hR A V) (t : ℝ) :
    HasDerivAt (edgeRead A V 0) 0 t ∧ HasDerivAt (edgeRead A V 1) 0 t := by
  let α := Real.pi/2-t
  have ht : t∈timeDomain α := centered_member t
  let τ : ↥(timeDomain α) := ⟨t,ht⟩
  obtain ⟨Y,Hpar,Hglue⟩ := hV α
  let a := alongCoord (chartArc α).toC1Curve Y.toFun 0
  let b := alongCoord (chartArc α).toC1Curve Y.toFun 1
  have Ha : edgeRead A V 0 =ᶠ[𝓝 t] a := by
    filter_upwards [(timeDomain α).isOpen.mem_nhds ht] with r hr
    unfold edgeRead
    rw [← Hglue ⟨r,hr⟩]
    simpa only [if_pos rfl] using edge_local_reads A α Y ⟨r,hr⟩ 0
  have Hb : edgeRead A V 1 =ᶠ[𝓝 t] fun r=>Real.sin (r+α)*b r := by
    filter_upwards [(timeDomain α).isOpen.mem_nhds ht] with r hr
    unfold edgeRead
    rw [← Hglue ⟨r,hr⟩]
    simpa only [if_neg (show (1:Fin 2)≠0 by decide)] using edge_local_reads A α Y ⟨r,hr⟩ 1
  have DA := ((Y.c1 0).contDiffAt ((timeDomain α).isOpen.mem_nhds ht)).differentiableAt (by norm_num)
  have DB := ((Y.c1 1).contDiffAt ((timeDomain α).isOpen.mem_nhds ht)).differentiableAt (by norm_num)
  have H₀ := Hpar τ 0
  have H₁ := Hpar τ 1
  rw [edge_cov_read] at H₀ H₁
  change deriv a t+0=0 at H₀
  change deriv b t+Real.cos (t+α)/Real.sin (t+α)*b t=0 at H₁
  rw [add_zero] at H₀
  have Hsin : HasDerivAt (fun s : ℝ=>Real.sin (s+α)) (Real.cos (t+α)) t := by
    convert (Real.hasDerivAt_sin (t+α)).comp t ((hasDerivAt_id t).add_const α) using 1
    simp
  have Hs : Real.sin (t+α)≠0 := (Real.sin_pos_of_pos_of_lt_pi (angle_positive α τ).1 (angle_positive α τ).2).ne'
  have Hdb : Real.cos (t+α)*b t+Real.sin (t+α)*deriv b t=0 := by
    field_simp [Hs] at H₁
    linarith
  constructor
  · exact (H₀ ▸ DA.hasDerivAt).congr_of_eventuallyEq Ha
  · have Hp := Hsin.mul DB.hasDerivAt
    change HasDerivAt (fun r=>Real.sin (r+α)*b r) _ t at Hp
    rw [Hdb] at Hp
    exact Hp.congr_of_eventuallyEq Hb

theorem edgeRead_constant (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3)
    (V : ∀ t : ℝ, Tangent Plane (edge A t)) (hV : IsEdgeParallel R hR A V) (t : ℝ) (i : Fin 2) :
    edgeRead A V i t=edgeRead A V i 0 := by
  have HD (s : ℝ) : HasDerivAt (edgeRead A V i) 0 s := by
    fin_cases i
    · exact (edgeRead_derivative_zero R hR A V hV s).1
    · exact (edgeRead_derivative_zero R hR A V hV s).2
  have HI : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 t := continuous_const.intervalIntegrable _ _
  have HH := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>HD s) HI
  exact sub_eq_zero.mp (by simpa using HH.symm)

theorem edge_parallel_unique (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3)
    (V : ∀ t : ℝ, Tangent Plane (edge A t)) (hV : IsEdgeParallel R hR A V) (t : ℝ) :
    V t=edgeVector A (edgeRead A V 0 0) (edgeRead A V 1 0) t := by
  let α := Real.pi/2-t
  let τ : ↥(timeDomain α) := ⟨t,centered_member t⟩
  obtain ⟨Y,_,Hglue⟩ := hV α
  have H₀ : edgeRead A V 0 t=alongCoord (chartArc α).toC1Curve Y.toFun 0 t := by
    unfold edgeRead
    rw [← Hglue τ]
    exact edge_local_reads A α Y τ 0
  have H₁ : edgeRead A V 1 t=Real.sin (t+α)*alongCoord (chartArc α).toC1Curve Y.toFun 1 t := by
    unfold edgeRead
    rw [← Hglue τ]
    exact edge_local_reads A α Y τ 1
  apply ambient_injective
  rw [edgeVector_ambient,← edgeRead_constant R hR A V hV t 0,
    ← edgeRead_constant R hR A V hV t 1,H₀,H₁,← Hglue τ]
  exact edge_local_ambient A α Y τ

/-- Adjacent quarter meridians meet in actual common vertices. Their
parallel tangent/normal bases are related by the true coordinate-axis
rotation, with no angle or holonomy assumed. -/
def nextEdge (A : Space3 ≃ₗᵢ[ℝ] Space3) : Space3 ≃ₗᵢ[ℝ] Space3 := cycle.trans A

theorem edgeT_start : edgeTvector 0=ex := by simp [edgeTvector,ex]
theorem edgeT_end : edgeTvector (Real.pi/2)= -ez := by
  ext i
  fin_cases i <;> simp [edgeTvector,ez,PiLp.neg_apply,Real.sin_pi_div_two,Real.cos_pi_div_two]

theorem meridian_start : (meridian 0:Space3)=ez := by simp [meridian,ez]
theorem meridian_end : (meridian (Real.pi/2):Space3)=ex := by simp [meridian,ex]

theorem edge_end_next (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    edge A (Real.pi/2)=edge (nextEdge A) 0 := by
  apply Subtype.ext
  change A (meridian (Real.pi/2):Space3)=A (cycle (meridian 0:Space3))
  rw [meridian_start,meridian_end,cycle_ez]

theorem edge_join (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v : ℝ) :
    tangentTransport (edge_end_next A) (edgeVector A u v (Real.pi/2))=
      edgeVector (nextEdge A) v (-u) 0 := by
  apply ambient_injective
  rw [transport_ambient,edgeVector_ambient,edgeVector_ambient,edgeT_start,edgeT_end]
  change A (u • -ez+v • ey)=A (cycle (v • ex+(-u) • ey))
  congr 1
  rw [map_add,map_smul,map_smul,cycle_ex,cycle_ey,smul_neg,neg_smul]
  abel

theorem next_three (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    nextEdge (nextEdge (nextEdge A))=A := by
  apply LinearIsometryEquiv.ext
  intro v
  change A (cycle (cycle (cycle v)))=A v
  rw [cycle_three]

theorem edge_third_returns (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    edge (nextEdge (nextEdge A)) (Real.pi/2)=edge A 0 := by
  rw [edge_end_next,next_three]

theorem edge_third_transport (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v : ℝ) :
    tangentTransport (edge_third_returns A) (edgeVector (nextEdge (nextEdge A)) (-u) (-v) (Real.pi/2))=
      edgeVector A (-v) u 0 := by
  apply ambient_injective
  rw [transport_ambient,edgeVector_ambient,edgeVector_ambient,edgeT_end,edgeT_start]
  change A (cycle (cycle ((-u) • -ez+(-v) • ey)))=A ((-v) • ex+u • ey)
  simp only [map_add,map_smul,map_neg,cycle_ez,cycle_ey,cycle_ex,smul_neg,neg_smul,neg_neg]
  abel

/-- The actual positive loop, assembled from the three true parallel
fields on three actual geodesic quarter circles. Its return map on the
initial physical meridian/left-normal basis is exactly (u,v)↦(−v,u). -/
theorem positive_octant_transport (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v : ℝ) :
    IsEdgeParallel R hR A (edgeVector A u v) ∧
    IsEdgeParallel R hR (nextEdge A) (edgeVector (nextEdge A) v (-u)) ∧
    IsEdgeParallel R hR (nextEdge (nextEdge A)) (edgeVector (nextEdge (nextEdge A)) (-u) (-v)) ∧
    tangentTransport (edge_end_next A) (edgeVector A u v (Real.pi/2))=
      edgeVector (nextEdge A) v (-u) 0 ∧
    tangentTransport (edge_end_next (nextEdge A)) (edgeVector (nextEdge A) v (-u) (Real.pi/2))=
      edgeVector (nextEdge (nextEdge A)) (-u) (-v) 0 ∧
    tangentTransport (edge_third_returns A) (edgeVector (nextEdge (nextEdge A)) (-u) (-v) (Real.pi/2))=
      edgeVector A (-v) u 0 := by
  refine ⟨edgeVector_parallel R hR A u v,edgeVector_parallel R hR _ _ _,
    edgeVector_parallel R hR _ _ _,edge_join A u v,?_,edge_third_transport A u v⟩
  simpa only using edge_join (nextEdge A) v (-u)

/-- Actual reversed angular meridian chart, t=−s. The parallel equation is
checked under this reverse parameter, so the inverse loop is not a
separately stipulated rotation. -/
def reverseTime (α : ℝ) : Opens ℝ :=
  ⟨(fun s : ℝ => -s) ⁻¹' (timeDomain α:Set ℝ),(timeDomain α).isOpen.preimage continuous_neg⟩

def reverseChartArc (α : ℝ) : C1Curve angularStrip (reverseTime α) where
  x s := planePoint (-s+α) 0
  maps s hs := meridian_span α ⟨-s,hs⟩
  c1 := by
    change ContDiffOn ℝ 1 (fun s : ℝ => (-s+α) • planeSingle 0 1+(0:ℝ) • planeSingle 1 1) _
    exact (((contDiff_id.neg.add contDiff_const).smul contDiff_const).add contDiff_const).contDiffOn

theorem reverseArc_velocity (α s : ℝ) : deriv (reverseChartArc α).x s=planePoint (-1) 0 :=
  (MathLibrary.DifferentialGeometry.GeodesicPlaneExamples.plane_hasDeriv
    (((hasDerivAt_id s).neg).add_const α) (hasDerivAt_const s (0:ℝ))).deriv

theorem reverseArc_vel_component (α s : ℝ) (i : Fin 2) :
    deriv (reverseChartArc α).x s i=if i=0 then -1 else 0 := by
  rw [reverseArc_velocity]
  fin_cases i <;> simp [planePoint,planeSingle]

def reverseField (α u v : ℝ) : AlongField (reverseChartArc α) :=
  fieldFromComponents (reverseChartArc α) (fun i s=>edgeComp α u v i (-s))
    (fun i => (edgeComp_c1 α u v i).comp contDiff_id.neg.contDiffOn (fun _ hs=>hs))

theorem reverse_field_parallel (R : ℝ) (hR : 0<R) (α u v : ℝ) (s : ↥(reverseTime α)) (i : Fin 2) :
    covComponent (leviCivita (radiusChartMetric R hR)) (reverseChartArc α) (reverseField α u v) s i=0 := by
  rw [radius_connection]
  unfold covComponent
  change deriv (alongCoord (reverseChartArc α) (sectionFromComponents _ (fun i s=>edgeComp α u v i (-s))) i) s+_=_
  rw [component_deriv]
  simp only [reverseField,fieldFromComponents,section_coordinates,leviCivita_coefficients,reverseArc_vel_component,
    Fin.sum_univ_two,sinGamma_PP,sinGamma_PQ]
  have Hx : ((point (reverseChartArc α) s:↥angularStrip):Plane) 0= -(s:ℝ)+α := by
    change planePoint (-(s:ℝ)+α) 0 0=_
    simp [planePoint,planeSingle]
  rw [Hx]
  fin_cases i
  · simp [edgeComp]
  · simp [edgeComp]
    change deriv (fun r=>v/Real.sin (-r+α)) (s:ℝ)+
      -(Real.cos (-(s:ℝ)+α)/Real.sin (-(s:ℝ)+α)*(v/Real.sin (-(s:ℝ)+α)))=0
    let τ : ↥(timeDomain α) := ⟨-(s:ℝ),s.property⟩
    have hs := (Real.sin_pos_of_pos_of_lt_pi (angle_positive α τ).1 (angle_positive α τ).2).ne'
    have HD : HasDerivAt (fun r : ℝ=>Real.sin (-r+α)) (-Real.cos (-(s:ℝ)+α)) (s:ℝ) := by
      convert (Real.hasDerivAt_sin (-(s:ℝ)+α)).comp (s:ℝ) (((hasDerivAt_id (s:ℝ)).neg).add_const α) using 1
      simp
    have H := (hasDerivAt_const (s:ℝ) v).div HD hs
    change HasDerivAt (fun r=>v/Real.sin (-r+α)) _ (s:ℝ) at H
    rw [H.deriv]
    field_simp [hs]
    ring

theorem reverse_field_glues (A : Space3 ≃ₗᵢ[ℝ] Space3) (α u v : ℝ) (s : ↥(reverseTime α)) :
    edgeLift A α ⟨-(s:ℝ),s.property⟩ ((reverseField α u v).toFun s)=edgeVector A u v (-(s:ℝ)) := by
  exact edgeField_glues A α u v ⟨-(s:ℝ),s.property⟩


theorem positive_octant_rotation (φ : ℝ) :
    (-Real.sin φ,Real.cos φ)=(Real.cos (φ+Real.pi/2),Real.sin (φ+Real.pi/2)) := by
  simp [Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two]

/-- The inverse of the actual return map is the return map on traversing
the same uniquely determined parallel solutions in reverse order. -/
theorem reverse_octant_rotation (u v : ℝ) :
    (fun p : ℝ×ℝ => (p.2,-p.1)) ((fun p : ℝ×ℝ => (-p.2,p.1)) (u,v))=(u,v) ∧
    (fun p : ℝ×ℝ => (-p.2,p.1)) ((fun p : ℝ×ℝ => (p.2,-p.1)) (u,v))=(u,v) := by
  simp

/-- Reverse the very same three actual parallel solutions with their genuine
endpoint identifications.  The reversed fields satisfy the reversed LC
equation by `reverse_field_parallel` and `reverse_field_glues`. -/
theorem negative_octant_actual (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v : ℝ) :
    (∀ (α : ℝ) (s : ↥(reverseTime α)) (i : Fin 2),
      covComponent (leviCivita (radiusChartMetric R hR)) (reverseChartArc α)
        (reverseField α (-v) u) s i=0 ∧
      covComponent (leviCivita (radiusChartMetric R hR)) (reverseChartArc α)
        (reverseField α (-u) (-v)) s i=0 ∧
      covComponent (leviCivita (radiusChartMetric R hR)) (reverseChartArc α)
        (reverseField α v (-u)) s i=0) ∧
    tangentTransport (edge_third_returns A) (edgeVector (nextEdge (nextEdge A)) (-v) u (Real.pi/2))=
      edgeVector A u v 0 ∧
    tangentTransport (edge_end_next (nextEdge A)) (edgeVector (nextEdge A) (-u) (-v) (Real.pi/2))=
      edgeVector (nextEdge (nextEdge A)) (-v) u 0 ∧
    tangentTransport (edge_end_next A) (edgeVector A v (-u) (Real.pi/2))=
      edgeVector (nextEdge A) (-u) (-v) 0 := by
  refine ⟨?_,?_,?_,edge_join A v (-u)⟩
  · intro α s i
    exact ⟨reverse_field_parallel R hR α (-v) u s i,
      reverse_field_parallel R hR α (-u) (-v) s i,reverse_field_parallel R hR α v (-u) s i⟩
  · simpa only [neg_neg] using edge_third_transport A v (-u)
  · simpa only [neg_neg] using edge_join (nextEdge A) (-u) (-v)

/-- Read the oriented angle of the actual returned initial unit tangent using
its original ambient orthonormal frame. On radius R this is the identical
angle after normalization of the physical frame by R. -/
def physicalAngle (A : Space3 ≃ₗᵢ[ℝ] Space3) (V : Tangent Plane (edge A 0)) : ℝ :=
  let c := inner ℝ (ambientVector (edge A 0) V) (A (edgeTvector 0))
  let s := inner ℝ (ambientVector (edge A 0) V) (A edgeNvector)
  if s<0 then -Real.arccos c else Real.arccos c

theorem physicalAngle_read (A : Space3 ≃ₗᵢ[ℝ] Space3) (u v : ℝ) :
    physicalAngle A (edgeVector A u v 0)=(if v<0 then -Real.arccos u else Real.arccos u) := by
  obtain ⟨H₀,H₁⟩ := edgeVector_reads A u v 0
  change inner ℝ (ambientVector (edge A 0) (edgeVector A u v 0)) (A (edgeTvector 0))=u at H₀
  change inner ℝ (ambientVector (edge A 0) (edgeVector A u v 0)) (A edgeNvector)=v at H₁
  unfold physicalAngle
  rw [H₀,H₁]

def octantHolonomy : AddCircle (2*Real.pi) :=
  let A := LinearIsometryEquiv.refl ℝ Space3
  (physicalAngle A (tangentTransport (edge_third_returns A)
    (edgeVector (nextEdge (nextEdge A)) (-1) (-0) (Real.pi/2))) : ℝ)

def reverseOctantHolonomy : AddCircle (2*Real.pi) :=
  let A := LinearIsometryEquiv.refl ℝ Space3
  (physicalAngle A (edgeVector A 0 (-1) 0) : ℝ)

theorem octant_holonomy_positive : octantHolonomy=(Real.pi/2:ℝ) := by
  unfold octantHolonomy
  dsimp only
  rw [edge_third_transport,physicalAngle_read]
  norm_num [Real.arccos_zero]

theorem reverse_holonomy_value : reverseOctantHolonomy=((-Real.pi/2):ℝ) := by
  unfold reverseOctantHolonomy
  dsimp only
  rw [physicalAngle_read]
  norm_num [Real.arccos_zero]
  rw [← AddCircle.coe_neg]
  congr 1
  ring

theorem reverse_holonomy_negative : reverseOctantHolonomy= -octantHolonomy := by
  rw [reverse_holonomy_value,octant_holonomy_positive,neg_div,AddCircle.coe_neg]

/-- The angle uses the actual radius metric and actual tangent vectors. -/
def cornerAngle (R : ℝ) (hR : 0<R) (p : UnitSphere) (v w : Tangent Plane p) : ℝ :=
  Real.arccos ((radiusMetric R hR).bilinear p v w /
    (Real.sqrt ((radiusMetric R hR).bilinear p v v)*
      Real.sqrt ((radiusMetric R hR).bilinear p w w)))

theorem edge_frame_angles (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3) (t : ℝ) :
    (radiusMetric R hR).bilinear (edge A t) (edgeVector A 1 0 t) (edgeVector A 1 0 t)=R^2 ∧
    (radiusMetric R hR).bilinear (edge A t) (edgeVector A 0 1 t) (edgeVector A 0 1 t)=R^2 ∧
    (radiusMetric R hR).bilinear (edge A t) (edgeVector A 1 0 t) (edgeVector A 0 1 t)=0 := by
  constructor
  · rw [radius_metric_ambient,edgeVector_ambient]
    simp only [one_smul,zero_smul,add_zero,real_inner_smul_left,real_inner_smul_right,A.inner_map_map,edgeT_norm]
    ring
  constructor
  · rw [radius_metric_ambient,edgeVector_ambient]
    simp only [one_smul,zero_smul,zero_add,real_inner_smul_left,real_inner_smul_right,A.inner_map_map,edgeN_norm]
    ring
  · rw [radius_metric_ambient,edgeVector_ambient,edgeVector_ambient]
    simp [real_inner_smul_left,real_inner_smul_right,A.inner_map_map,edgeTN_orthogonal]

theorem corner_real_angle (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    cornerAngle R hR (edge (nextEdge A) 0)
      (tangentTransport (edge_end_next A) (edgeVector A (-1) 0 (Real.pi/2)))
      (edgeVector (nextEdge A) 1 0 0)=Real.pi/2 := by
  rw [edge_join,neg_neg]
  obtain ⟨H₀,H₁,H₂⟩ := edge_frame_angles R hR (nextEdge A) 0
  unfold cornerAngle
  rw [(radiusMetric R hR).symmetric _ (edgeVector (nextEdge A) 0 1 0) (edgeVector (nextEdge A) 1 0 0),
    H₂,zero_div,Real.arccos_zero]


/-- True unit-speed parametrization of every quarter great circle on the
arbitrary radius sphere. The source's zero geodesic curvature is thus
the *arclength* equation in genuine chart metrics, not a name for an arc. -/
def meridianArcTime (R : ℝ) (α : ℝ) : Opens ℝ :=
  ⟨(fun s : ℝ => s/R) ⁻¹' (timeDomain α:Set ℝ),
    (timeDomain α).isOpen.preimage (continuous_id.div_const R)⟩

def meridianArc (R : ℝ) (α : ℝ) : C2Curve angularStrip (meridianArcTime R α) where
  x s := planePoint (s/R+α) 0
  maps s hs := meridian_span α ⟨s/R,hs⟩
  c1 := by
    change ContDiffOn ℝ 1 (fun s : ℝ => (s/R+α) • planeSingle 0 1+(0:ℝ) • planeSingle 1 1) _
    exact (((contDiff_id.div_const R).add contDiff_const).smul contDiff_const).add contDiff_const |>.contDiffOn
  c2 := by
    change ContDiffOn ℝ 2 (fun s : ℝ => (s/R+α) • planeSingle 0 1+(0:ℝ) • planeSingle 1 1) _
    exact (((contDiff_id.div_const R).add contDiff_const).smul contDiff_const).add contDiff_const |>.contDiffOn

theorem meridianArc_actual (A : Space3 ≃ₗᵢ[ℝ] Space3) (R α : ℝ) (s : ↥(meridianArcTime R α)) :
    sphereChartParam (edgeChart A α) (point (meridianArc R α).toC1Curve s)=edge A (s/R) :=
  edge_chart_param A α (s/R)

theorem meridianArc_velocity (R α s : ℝ) : deriv (meridianArc R α).x s=planePoint R⁻¹ 0 := by
  simpa only [one_div] using
    (MathLibrary.DifferentialGeometry.GeodesicPlaneExamples.plane_hasDeriv
      (((hasDerivAt_id s).div_const R).add_const α) (hasDerivAt_const s (0:ℝ))).deriv

theorem meridianArc_velocity_component (R α s : ℝ) (i : Fin 2) :
    deriv (meridianArc R α).x s i=if i=0 then R⁻¹ else 0 := by
  rw [meridianArc_velocity]
  fin_cases i <;> simp [planePoint,planeSingle]

theorem meridianArc_unit_tangent (R α : ℝ) (s : ↥(meridianArcTime R α)) :
    curveVelocity (meridianArc R α).toC1Curve s=R⁻¹ • tangentBasis (point (meridianArc R α).toC1Curve s) 0 := by
  apply (tangentBasis (point (meridianArc R α).toC1Curve s)).repr.injective
  ext i
  rw [velocity_reading,meridianArc_velocity_component,map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
  by_cases h:i=0 <;> simp [h,eq_comm]

theorem meridianArc_unit_speed (R : ℝ) (hR : 0<R) (α : ℝ) (s : ↥(meridianArcTime R α)) :
    MathLibrary.DifferentialGeometry.GeodesicSpeed.speed (radiusChartMetric R hR)
      (meridianArc R α).toC1Curve s=1 := by
  rw [MathLibrary.DifferentialGeometry.GeodesicSpeed.speed,
    MathLibrary.DifferentialGeometry.GeodesicSpeed.speedSquared_actual,meridianArc_unit_tangent]
  change Real.sqrt (constantScaledField sinWarp R _ _ _)=1
  rw [constantScaled_reading]
  change Real.sqrt (R^2*warpTensor warpSin (point (meridianArc R α).toC1Curve s) _ _)=1
  rw [warp_reading]
  simp [map_smul,stripDx_basis]
  field_simp [hR.ne']

theorem meridianArc_geodesic (R : ℝ) (hR : 0<R) (α : ℝ) :
    IsGeodesic (radiusChartMetric R hR) (meridianArc R α) := by
  rw [geodesic_equation]
  intro t k
  simp [meridianArc_velocity_component,radiusChartMetric,constantScaled_christoffel,sinGamma_PP]

/-- Since the source's arclength geodesic acceleration is genuinely zero,
the actual metric pairing with the positive quarter-turn tangent is zero. -/
theorem edge_no_geodesic_curvature (R : ℝ) (hR : 0<R) (α : ℝ)
    (s : ↥(meridianArcTime R α)) (N : AlongSection (meridianArc R α).toC1Curve) :
    (radiusChartMetric R hR).bilinear (point (meridianArc R α).toC1Curve s)
      (covDerivative (leviCivita (radiusChartMetric R hR)) (meridianArc R α).toC1Curve
        (velocityAlong (meridianArc R α)) s) (N s)=0 := by
  have Hg := meridianArc_geodesic R hR α s
  change covDerivative (leviCivita (radiusChartMetric R hR)) (meridianArc R α).toC1Curve
      (velocityAlong (meridianArc R α)) s=0 at Hg
  rw [Hg,map_zero,LinearMap.zero_apply]

/-- The three genuine meridian arcs lie on the boundary of this exact
octant of the unit sphere, whose dilation is the radius-R octant. -/
def octant : Set UnitSphere := {p | ∀ i, 0≤(p:Space3) i}

def radiusOctant (R : ℝ) : Set (RadiusSphere R) := {p | ∀ i, 0≤(p:Space3) i}

theorem radius_octant_actual (R : ℝ) (hR : 0<R) :
    radiusHomeo R hR '' octant=radiusOctant R := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    intro i
    change 0≤R*(q:Space3) i
    exact mul_nonneg hR.le (hq i)
  · intro hp
    refine ⟨(radiusHomeo R hR).symm p,?_,(radiusHomeo R hR).apply_symm_apply p⟩
    intro i
    change 0≤R⁻¹*(p:Space3) i
    exact mul_nonneg (inv_nonneg.mpr hR.le) (hp i)

theorem base_edge_in_octant (t : ℝ) (ht : t∈Icc 0 (Real.pi/2)) :
    edge (LinearIsometryEquiv.refl ℝ Space3) t∈octant := by
  intro i
  change 0≤(meridian t:Space3) i
  fin_cases i
  · exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  · exact le_rfl
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩

theorem cycle_preserves_octant (p : UnitSphere) (hp : p∈octant) :
    sphereRotate cycle p∈octant := by
  intro i
  change 0≤cycleRaw (p:Space3) i
  fin_cases i
  · exact hp 2
  · exact hp 0
  · exact hp 1

theorem actual_three_edges_in_octant (t : ℝ) (ht : t∈Icc 0 (Real.pi/2)) :
    let A := LinearIsometryEquiv.refl ℝ Space3
    edge A t∈octant ∧ edge (nextEdge A) t∈octant ∧ edge (nextEdge (nextEdge A)) t∈octant := by
  dsimp only
  have H := base_edge_in_octant t ht
  exact ⟨H,cycle_preserves_octant _ H,cycle_preserves_octant _ (cycle_preserves_octant _ H)⟩

theorem edge_ambient_normal_points_left :
    edgeNvector 1=1 ∧ cycle edgeNvector 2=1 ∧ cycle (cycle edgeNvector) 0=1 := by
  change ey 1=1 ∧ cycle ey 2=1 ∧ cycle (cycle ey) 0=1
  rw [cycle_ey,cycle_ez]
  exact ⟨rfl,rfl,rfl⟩

def cross (v w : Space3) : Space3 :=
  vec3 (v 1*w 2-v 2*w 1) (v 2*w 0-v 0*w 2) (v 0*w 1-v 1*w 0)

theorem base_edge_positive (t : ℝ) : cross (edgeTvector t) edgeNvector=(meridian t:Space3) := by
  ext i
  fin_cases i <;> simp [cross,edgeTvector,edgeNvector,ey,meridian]

theorem cycle_cross (v w : Space3) : cross (cycle v) (cycle w)=cycle (cross v w) := by
  ext i
  fin_cases i <;> rfl

/-- The exact unit octant is covered by this actual sphere parameter
rectangle. The north pole is the single collapsed edge, all other
points are reached once. -/
def octantRectangle : Set (ℝ×ℝ) := Icc 0 (Real.pi/2) ×ˢ Icc 0 (Real.pi/2)

theorem octant_param_mem (x y : ℝ) (hx : x∈Icc 0 (Real.pi/2)) (hy : y∈Icc 0 (Real.pi/2)) :
    polarPoint x y∈octant := by
  intro i
  rw [polarPoint_read]
  have hx' := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have hy' := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2,Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩
  have hc' := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  fin_cases i
  · exact mul_nonneg hx' hc
  · exact mul_nonneg hx' hy'
  · exact hc'

theorem octant_param_surj (p : UnitSphere) (hp : p∈octant) :
    ∃ x y : ℝ, (x,y)∈octantRectangle ∧ polarPoint x y=p := by
  let x := Real.arccos ((p:Space3) 2)
  have Hnorm := p.property
  have Hz := z_abs_le_one p
  have Hx0 : 0≤x := Real.arccos_nonneg _
  have Hxπ : x≤Real.pi/2 := Real.arccos_le_pi_div_two.mpr (hp 2)
  have Hxc : Real.cos x=(p:Space3) 2 := Real.cos_arccos (by linarith [hp 2]) (abs_le.mp Hz).2
  by_cases h : x=0
  · have Hz1 : (p:Space3) 2=1 := by simpa [h] using Hxc.symm
    have Hx1 : (p:Space3) 0=0 := by nlinarith
    have Hy1 : (p:Space3) 1=0 := by nlinarith
    refine ⟨0,0,⟨⟨le_rfl,by positivity⟩,⟨le_rfl,by positivity⟩⟩,?_⟩
    apply Subtype.ext
    rw [polarPoint_read]
    ext i
    fin_cases i <;> simp [Hx1,Hy1,Hz1]
  · have Hxs : 0<Real.sin x := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne Hx0 (Ne.symm h))
      (by linarith [Hxπ,Real.pi_pos])
    have Hsc := Real.sin_sq_add_cos_sq x
    rw [Hxc] at Hsc
    have Hxy : Real.sin x^2=(p:Space3) 0^2+(p:Space3) 1^2 := by linarith
    have Hratio0 : 0≤(p:Space3) 0/Real.sin x := div_nonneg (hp 0) Hxs.le
    have Hratio1 : (p:Space3) 0/Real.sin x≤1 := by
      rw [div_le_one Hxs]
      nlinarith [hp 0,sq_nonneg ((p:Space3) 1)]
    let y := Real.arccos ((p:Space3) 0/Real.sin x)
    have Hy0 : 0≤y := Real.arccos_nonneg _
    have Hyπ : y≤Real.pi/2 := Real.arccos_le_pi_div_two.mpr Hratio0
    have Hyc : Real.cos y=(p:Space3) 0/Real.sin x := Real.cos_arccos (by linarith) Hratio1
    have Hxp : Real.sin x*Real.cos y=(p:Space3) 0 := by rw [Hyc]; field_simp [Hxs.ne']
    have Hys : 0≤Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi Hy0 (by linarith [Hyπ,Real.pi_pos])
    have Hysq : (Real.sin x*Real.sin y)^2=((p:Space3) 1)^2 := by
      calc
        _ = Real.sin x^2- (Real.sin x*Real.cos y)^2 := by
          linear_combination Real.sin x^2*Real.sin_sq_add_cos_sq y
        _ = _ := by rw [Hxy,Hxp]; ring
    have Hyp : Real.sin x*Real.sin y=(p:Space3) 1 := by
      nlinarith [mul_nonneg Hxs.le Hys,hp 1]
    refine ⟨x,y,⟨⟨Hx0,Hxπ⟩,⟨Hy0,Hyπ⟩⟩,?_⟩
    apply Subtype.ext
    rw [polarPoint_read]
    ext i
    fin_cases i
    · exact Hxp
    · exact Hyp
    · exact Hxc

theorem octant_param_image :
    (fun q : ℝ×ℝ=>polarPoint q.1 q.2) '' octantRectangle=octant := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact octant_param_mem x y h.1 h.2
  · intro hp
    obtain ⟨x,y,h,he⟩ := octant_param_surj p hp
    exact ⟨(x,y),h,he⟩

theorem octant_param_injective :
    InjOn (fun q : ℝ×ℝ=>polarPoint q.1 q.2) (Ioc 0 (Real.pi/2) ×ˢ Icc 0 (Real.pi/2)) := by
  apply (cap_param_injective theta90).mono
  intro q h
  exact ⟨h.1,⟨by linarith [h.2.1,Real.pi_pos],by linarith [h.2.2,Real.pi_pos]⟩⟩

def scaledSphereRaw (R : ℝ) (q : Plane) : Space3 := R • sphereRaw q

theorem scaledSphereRaw_derivative (R : ℝ) (q v : Plane) :
    fderiv ℝ (scaledSphereRaw R) q v=R • fderiv ℝ sphereRaw q v := by
  let L : Space3 →L[ℝ] Space3 := R • ContinuousLinearMap.id ℝ Space3
  have H := L.hasFDerivAt.comp q ((sphereRaw_smooth.differentiable (by simp) q).hasFDerivAt)
  change HasFDerivAt (scaledSphereRaw R) _ q at H
  rw [H.fderiv]
  rfl

def scaledAreaJacobian (R x y : ℝ) : ℝ :=
  let q := planePoint x y
  let v := fderiv ℝ (scaledSphereRaw R) q (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let w := fderiv ℝ (scaledSphereRaw R) q (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  Real.sqrt (inner ℝ v v*inner ℝ w w-(inner ℝ v w)^2)

theorem scaled_area_jacobian (R x y : ℝ) :
    scaledAreaJacobian R x y=R^2*areaJacobian x y := by
  unfold scaledAreaJacobian
  dsimp only
  rw [scaledSphereRaw_derivative,scaledSphereRaw_derivative]
  obtain ⟨H₀,H₁⟩ := sphere_raw_derivs (planePoint x y)
  rw [H₀,H₁]
  simp only [real_inner_smul_left,real_inner_smul_right]
  unfold areaJacobian
  dsimp only
  rw [show
    R*(R*inner ℝ (sphereDx (planePoint x y)) (sphereDx (planePoint x y)))*
      (R*(R*inner ℝ (sphereDy (planePoint x y)) (sphereDy (planePoint x y))))-
    (R*(R*inner ℝ (sphereDx (planePoint x y)) (sphereDy (planePoint x y))))^2 =
    R^4*(inner ℝ (sphereDx (planePoint x y)) (sphereDx (planePoint x y))*
      inner ℝ (sphereDy (planePoint x y)) (sphereDy (planePoint x y))-
      (inner ℝ (sphereDx (planePoint x y)) (sphereDy (planePoint x y)))^2) by ring]
  rw [Real.sqrt_mul (by positivity),show R^4=(R^2)^2 by ring,Real.sqrt_sq (sq_nonneg R)]

def octantArea (R : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..Real.pi/2, ∫ y in (0:ℝ)..Real.pi/2, scaledAreaJacobian R x y

theorem octant_area (R : ℝ) : octantArea R=Real.pi*R^2/2 := by
  unfold octantArea
  calc
    _ = ∫ x in (0:ℝ)..Real.pi/2, (Real.pi/2*R^2)*Real.sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by positivity : 0≤Real.pi/2)] at hx
      have hxπ : x∈Icc 0 Real.pi := ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩
      have H (y : ℝ) : scaledAreaJacobian R x y=R^2*Real.sin x := by
        rw [scaled_area_jacobian,area_jacobian x y hxπ]
      simp_rw [H]
      rw [intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_sin,Real.cos_zero,Real.cos_pi_div_two]
      ring

def radiusGlobalK (R : ℝ) (p : UnitSphere) := (R^2)⁻¹*sphereGlobalK p

theorem radiusGlobalK_actual (R : ℝ) (hR : 0<R) (A : Space3 ≃ₗᵢ[ℝ] Space3) (q : ↥angularStrip) :
    radiusGlobalK R (sphereChartParam A q)=sectionalCurvature (radiusChartMetric R hR) q (wholeSection q rfl) := by
  rw [radius_K,radiusGlobalK,sphereGlobalK_one,mul_one]

def octantCurvatureIntegral (R : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..Real.pi/2, ∫ y in (0:ℝ)..Real.pi/2,
    radiusGlobalK R (polarPoint x y)*scaledAreaJacobian R x y

theorem octant_curvature_integral (R : ℝ) (hR : 0<R) :
    octantCurvatureIntegral R=Real.pi/2 := by
  have H (x y : ℝ) : radiusGlobalK R (polarPoint x y)*scaledAreaJacobian R x y=areaJacobian x y := by
    rw [radiusGlobalK,sphereGlobalK_one,mul_one,scaled_area_jacobian,← mul_assoc,inv_mul_cancel₀ (sq_pos_of_pos hR).ne',one_mul]
  unfold octantCurvatureIntegral
  simp_rw [H]
  have HH (x y : ℝ) : scaledAreaJacobian 1 x y=areaJacobian x y := by
    rw [scaled_area_jacobian]; norm_num
  have HE := octant_area 1
  unfold octantArea at HE
  simp_rw [HH] at HE
  simpa using HE

/-- Math Workspace anchor: h-0fd4f087b4ef2d2f
Original Ex19.3: actual radius-R spherical octant, its three true
geodesic quarter-circle edges and actual three right corners, its true
surface area, curvature integral and actual positive boundary holonomy. -/
theorem octant_exercise (R : ℝ) (hR : 0<R) :
    (∀ α, IsGeodesic (radiusChartMetric R hR) (meridianArc R α)) ∧
    (∀ A : Space3 ≃ₗᵢ[ℝ] Space3, cornerAngle R hR (edge (nextEdge A) 0)
      (tangentTransport (edge_end_next A) (edgeVector A (-1) 0 (Real.pi/2)))
      (edgeVector (nextEdge A) 1 0 0)=Real.pi/2) ∧
    octantArea R=Real.pi*R^2/2 ∧ octantCurvatureIntegral R=Real.pi/2 ∧
    (∀ A : Space3 ≃ₗᵢ[ℝ] Space3, ∀ u v : ℝ,
      tangentTransport (edge_third_returns A) (edgeVector (nextEdge (nextEdge A)) (-u) (-v) (Real.pi/2))=
        edgeVector A (-v) u 0) ∧
    octantHolonomy=(Real.pi/2:ℝ) ∧ reverseOctantHolonomy= -octantHolonomy :=
  ⟨meridianArc_geodesic R hR,corner_real_angle R hR,octant_area R,octant_curvature_integral R hR,
    edge_third_transport,octant_holonomy_positive,reverse_holonomy_negative⟩

end
end MathLibrary.DifferentialGeometry.OctantHolonomy
