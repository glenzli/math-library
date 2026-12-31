import MathLibrary.DifferentialGeometry.ExponentialWeightedWarp
import MathLibrary.DifferentialGeometry.CircleMetrics

namespace MathLibrary.DifferentialGeometry.UnitCircleWeightedWarp
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Matrix Module InnerProductSpace
open scoped Topology ContDiff Manifold Matrix BigOperators InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms (coordBasis dx dx_on_basis)
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean tangentBasis)
open MathLibrary.DifferentialGeometry.LeviCivita (Metric leviCivita)
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
  (curvatureAt curvatureAt_smul_first curvatureAt_smul_second curvatureAt_same)
open MathLibrary.DifferentialGeometry.RicciCurvature
  (ricci curvatureEndo ricciEndo scalarCurvature MetricON)
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.GaussianWeightedBochner (hessian)
open MathLibrary.DifferentialGeometry.ExponentialWeightedWarp
  (E basis basis_pair basis_norm axis weight weight_coordinate weight_laplacian weight_norm_sq
   scale scale_coordinate scale_positive scale_hasFDeriv scale_hessian scale_laplacian
   scale_gradient_norm H V SourceWarpRicci horizontal_eigen vertical_eigen scalar_read scalar_formula)
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
abbrev C := RadiusCircle 1

/-- The original *unit* circle, with the previously constructed
smooth actual Euclidean first fundamental form, not an abstract
one-dimensional placeholder. Its angular-coordinate tangent is unit. -/
def angleUnit (z : C) : Tangent Axis z :=
  coordBasis (angleChart_mem 1 z) (circle_center_source 1 z) 0

theorem angle_unit_norm (z : C) :
    (circleMetric 1).bilinear z (angleUnit z) (angleUnit z)=1 := by
  rw [circle_angular_reading 1 z z (circle_center_source 1 z),angleUnit,dx_on_basis]
  norm_num

/-- In every actual one-dimensional local metric chart (in particular,
every true angular chart of the unit circle), the actual LC curvature
vanishes on *all* tangent vectors, from first-slot alternation. -/
theorem one_dim_curvature {U : Opens (Euclidean 1)} [Nonempty ↥U]
    (g : Metric U) (p : U) (u v w : Tangent (Euclidean 1) p) :
    curvatureAt (leviCivita g) p u v w=0 := by
  let B := tangentBasis p
  have hu : B.repr u 0 • B 0=u := by
    simpa only [Fin.sum_univ_one] using B.sum_repr u
  have hv : B.repr v 0 • B 0=v := by
    simpa only [Fin.sum_univ_one] using B.sum_repr v
  rw [←hu,←hv,curvatureAt_smul_first,curvatureAt_smul_second,curvatureAt_same,smul_zero,smul_zero]

theorem one_dim_ricci {U : Opens (Euclidean 1)} [Nonempty ↥U]
    (g : Metric U) (p : U) (v w : Tangent (Euclidean 1) p) :
    ricci g p v w=0 := by
  have H0 : curvatureEndo g p v w=0 := by
    ext u
    exact one_dim_curvature g p u v w
  rw [ricci,H0,map_zero]

/-- Actual horizontal split and true circle-quotient tangent fiber. -/
abbrev Split (z : C) := E 1 × Tangent Axis z

/-- Literal pointwise source metric dx²+dy²+exp(2x)dθ² (the fiber pairing
comes from the actual unit circle's induced metric). -/
def warpPair (x : E 1) (z : C) (u v : Split z) : ℝ :=
  inner ℝ u.1 v.1+(scale 1 1 x)^2*(circleMetric 1).bilinear z u.2 v.2

def frame (x : E 1) (z : C) (i : Fin 3) : Split z :=
  ![(basis 1 0,0),(basis 1 1,0),(0,(scale 1 1 x)⁻¹ • angleUnit z)] i

theorem frame_orthonormal (x : E 1) (z : C) (i j : Fin 3) :
    warpPair x z (frame x z i) (frame x z j)=if i=j then 1 else 0 := by
  have ha := (scale_positive 1 1 x).ne'
  fin_cases i <;> fin_cases j <;>
    simp [warpPair,frame,basis_pair,basis_norm,angle_unit_norm,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp [ha]

theorem axis_coordinate (v : E 1) :
    inner ℝ (axis 1 1) v=v 0 := by
  rw [axis,one_smul,basis]
  exact EuclideanSpace.basisFun_inner (Fin 2) ℝ v 0

/-- The actual logarithmic differential is dx on all directions,
which was an explicit step in the paired solution. -/
theorem logarithmic_differential (x v : E 1) :
    fderiv ℝ (scale 1 1) x v/scale 1 1 x=v 0 := by
  rw [(scale_hasFDeriv 1 1 x).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,
    innerSL_apply_apply,axis_coordinate]
  field_simp [(scale_positive 1 1 x).ne']

theorem exact_hessian_ratio (x v w : E 1) :
    hessian (scale 1 1) x v w/scale 1 1 x=v 0*w 0 := by
  rw [scale_hessian,axis_coordinate,axis_coordinate]
  field_simp [(scale_positive 1 1 x).ne']

section Actual
variable {U : Opens (Euclidean 3)} [Nonempty ↥U]
variable (G : Metric U) (p : U) (x : E 1) (z : C)
variable (B : Basis (Fin 3) ℝ (Tangent (Euclidean 3) p))
variable (e : Tangent (Euclidean 3) p ≃ₗ[ℝ] Split z)

/-- Actual source chart metric realizes the specific circle warped
metric through the genuine linear tangent split, and its adapted frame
realizes the above concrete vectors. Orthogonality is then proved. -/
structure SourceMetric : Prop where
  metric : ∀ u v,G.bilinear p u v=warpPair x z (e u) (e v)
  frame_eq : ∀ i,e (B i)=frame x z i

omit [Nonempty ↥U] in
theorem actual_metric_on (M : SourceMetric G p x z B e) : MetricON G p B := by
  intro i j
  rw [M.metric,M.frame_eq,M.frame_eq,frame_orthonormal]

/-- The concrete fixed source problem and all paired computations,
including the true trace and the check of the earlier scalar formula.
The already derived warped-product curvature formula (52.4–52.5) is an
explicit source premise for the actual metric; no claim is made here
to derive that general geometric theorem a second time.
Math Workspace anchor: h-6c0be122b0475743 -/
theorem original_exercise (M : SourceMetric G p x z B e)
    (S : SourceWarpRicci (m:=1) (k:=1) G p x 1 B) :
    weight 1 1 1 x= -x 0 ∧ scale 1 1 x=Real.exp (x 0) ∧
    (∀ v,fderiv ℝ (scale 1 1) x v/scale 1 1 x=v 0) ∧
    (∀ v w,hessian (scale 1 1) x v w/scale 1 1 x=v 0*w 0) ∧
    Laplacian.laplacian (scale 1 1) x/scale 1 1 x=1 ∧
    ricciEndo G p (H (m:=1) (k:=1) p B 0)=(-1:ℝ) • H (m:=1) (k:=1) p B 0 ∧
    ricciEndo G p (H (m:=1) (k:=1) p B 1)=0 ∧
    ricciEndo G p (V (m:=1) (k:=1) p B 0)=(-1:ℝ) • V (m:=1) (k:=1) p B 0 ∧
    scalarCurvature G p= -2 ∧
    ‖gradient (weight 1 1 1) x‖^2=1 ∧
    Laplacian.laplacian (weight 1 1 1) x=0 ∧
    scalarCurvature G p=0+2*Laplacian.laplacian (weight 1 1 1) x-
      (1+1/(1:ℝ))*‖gradient (weight 1 1 1) x‖^2+0 := by
  have hb := actual_metric_on G p x z B e M
  refine ⟨?_,?_,logarithmic_differential x,exact_hessian_ratio x,?_,?_,?_,?_,?_,?_,
    weight_laplacian 1 1 1 x,?_⟩
  · simpa using weight_coordinate 1 1 1 x
  · simpa using scale_coordinate 1 1 x
  · rw [scale_laplacian]
    simp [(scale_positive 1 1 x).ne']
  · simpa using horizontal_eigen (m:=1) (k:=1) G p x 1 B hb S (0:Fin 2)
  · simpa using horizontal_eigen (m:=1) (k:=1) G p x 1 B hb S (1:Fin 2)
  · simpa using vertical_eigen (m:=1) (k:=1) G p x 1 B hb S (0:Fin 1)
  · have HS := scalar_read (m:=1) (k:=1) G p x 1 B hb S
    norm_num at HS
    exact HS
  · simpa using weight_norm_sq 1 1 1 x
  · simpa using scalar_formula (m:=1) (k:=1) G p x 1 B (by decide) hb S

end Actual
end
end MathLibrary.DifferentialGeometry.UnitCircleWeightedWarp
