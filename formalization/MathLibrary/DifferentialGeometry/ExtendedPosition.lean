import MathLibrary.DifferentialGeometry.GaussCylinder
import MathLibrary.DifferentialGeometry.CodazziParallel

namespace MathLibrary.DifferentialGeometry.ExtendedPosition
open Set Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CodazziParallel (ShapeMatrix shape selfAdjoint pair_smul_right)

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

abbrev VF (U : Opens (Euclidean n)) := CoordinateConnection.Field U
abbrev Extended (U : Opens (Euclidean n)) := VF U × Scalar U × Scalar U

/-- The actual tangent component is the complete smooth-field
coordinate representation of the curve-quotient tangent section.
The two other components are genuine smooth real sections. -/
def realizeExtended (V : Extended U) (p : U) : Tangent (Euclidean n) p × ℝ × ℝ :=
  (realize V.1 p,V.2.1 p,V.2.2 p)

theorem realizeExtended_coordinates (V : Extended U) (p : U) (i : Fin n) :
    (tangentBasis p).repr (realizeExtended V p).1 i=V.1 i p := realize_coordinate _ _ _

/-- The actual positive or Lorentz pairing on the extended tangent
fiber, expressed in the genuine local coordinates. -/
def extendedPair (g : Metric U) (eps : ℝ) (V W : Extended U) : Scalar U :=
  pairing (metricTensor g) V.1 W.1+V.2.1*W.2.1+eps • (V.2.2*W.2.2)

theorem extendedPair_actual (g : Metric U) (eps : ℝ) (V W : Extended U) (p : U) :
    extendedPair g eps V W p=
      (metricTensor g).bilinear p (realizeExtended V p).1 (realizeExtended W p).1+
      (realizeExtended V p).2.1*(realizeExtended W p).2.1+
      eps*(realizeExtended V p).2.2*(realizeExtended W p).2.2 := by
  simp only [extendedPair,ContMDiffMap.coe_add,ContMDiffMap.coe_mul,ContMDiffMap.coe_smul,
    Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,pairing_actual,realizeExtended]
  ring

def hForm (g : Metric U) (A : ShapeMatrix U) (X Y : VF U) : Scalar U :=
  pairing (metricTensor g) (shape A X) Y

theorem hForm_actual (g : Metric U) (A : ShapeMatrix U) (X Y : VF U) (p : U) :
    hForm g A X Y p=(metricTensor g).bilinear p (realize (shape A X) p) (realize Y p) :=
  pairing_actual _ _ _ _

theorem hForm_symm (g : Metric U) (A : ShapeMatrix U) (hA : selfAdjoint g A) (X Y : VF U) :
    hForm g A X Y=hForm g A Y X := by
  rw [hForm,hForm,hA X Y,pairing_symm (metricTensor g) X (shape A Y)]

theorem hForm_smul_right (g : Metric U) (A : ShapeMatrix U) (r : ℝ) (X Y : VF U) :
    hForm g A X (r • Y)=r • hForm g A X Y :=
  pair_smul_right g r (shape A X) Y

theorem hForm_zero_right (g : Metric U) (A : ShapeMatrix U) (X : VF U) :
    hForm g A X 0=0 := by
  unfold hForm pairing
  simp

theorem metric_zero_right (g : Metric U) (X : VF U) :
    pairing (metricTensor g) X 0=0 := by
  unfold pairing
  simp

omit [Nonempty ↥U] in theorem scale_zero (X : VF U) : scale (0:Scalar U) X=0 := by
  funext i
  simp [scale]

omit [Nonempty ↥U] in theorem scale_one (X : VF U) : scale (1:Scalar U) X=X := by
  funext i
  simp [scale]

omit [Nonempty ↥U] in theorem scale_const (r : ℝ) (X : VF U) : scale (r • (1:Scalar U)) X=r • X := by
  funext i
  simp [scale,Pi.smul_apply]

theorem direction_zero (X : VF U) : direction X (0:Scalar U)=0 := by simp [direction]
theorem direction_one (X : VF U) : direction X (1:Scalar U)=0 := by simp [direction]

/-- The literal source extension (40.4) of the previously constructed
true Levi-Civita connection. Each component is a genuine smooth
section, including all nonconstant scalar sections. -/
def D (g : Metric U) (A : ShapeMatrix U) (k eps : ℝ)
    (X : VF U) (V : Extended U) : Extended U :=
  ((leviCivita g).nabla X V.1-scale V.2.1 (shape A X)+scale (k • V.2.2) X,
    direction X V.2.1+hForm g A X V.1,
    direction X V.2.2-(eps*k) • pairing (metricTensor g) X V.1)

def normal0 (U : Opens (Euclidean n)) : Extended U := (0,1,0)
def position0 (U : Opens (Euclidean n)) : Extended U := (0,0,1)
def tangentSection (Y : VF U) : Extended U := (Y,0,0)

theorem D_position (g : Metric U) (A : ShapeMatrix U) (k eps : ℝ) (X : VF U) :
    D g A k eps X (position0 U)=tangentSection (k • X) := by
  change ((leviCivita g).nabla X (0:VF U)-scale (0:Scalar U) (shape A X)+
      scale (k • (1:Scalar U)) X,direction X 0+hForm g A X 0,
      direction X 1-(eps*k) • pairing (metricTensor g) X 0)=_
  rw [map_zero,scale_zero,sub_zero,zero_add,scale_const,direction_zero,hForm_zero_right,
    zero_add,direction_one,metric_zero_right,smul_zero,sub_zero]
  rfl

theorem D_normal (g : Metric U) (A : ShapeMatrix U) (k eps : ℝ) (X : VF U) :
    D g A k eps X (normal0 U)=tangentSection (-shape A X) := by
  change ((leviCivita g).nabla X (0:VF U)-scale (1:Scalar U) (shape A X)+
      scale (k • (0:Scalar U)) X,direction X 1+hForm g A X 0,
      direction X 0-(eps*k) • pairing (metricTensor g) X 0)=_
  rw [map_zero,scale_one,zero_sub,smul_zero,scale_zero,add_zero,direction_one,
    hForm_zero_right,zero_add,direction_zero,metric_zero_right,smul_zero,sub_zero]
  rfl

theorem D_tangent_scaled (g : Metric U) (A : ShapeMatrix U) (k eps r : ℝ) (X Y : VF U) :
    D g A k eps X (tangentSection (r • Y))=
      (r • (leviCivita g).nabla X Y,r • hForm g A X Y,
      (-eps*k*r) • pairing (metricTensor g) X Y) := by
  change ((leviCivita g).nabla X (r • Y)-scale (0:Scalar U) (shape A X)+
      scale (k • (0:Scalar U)) X,direction X 0+hForm g A X (r • Y),
      direction X 0-(eps*k) • pairing (metricTensor g) X (r • Y))=_
  rw [map_smul,scale_zero,sub_zero,smul_zero,scale_zero,add_zero,direction_zero,
    zero_add,hForm_smul_right,pair_smul_right g r X Y,zero_sub,←neg_smul,smul_smul]
  rw [show -(eps*k)*r= -eps*k*r by ring]

/-- Actual extension curvature, using the true connection and actual
coordinate Lie bracket of the smooth fields. -/
def curvature (g : Metric U) (A : ShapeMatrix U) (k eps : ℝ)
    (X Y : VF U) (V : Extended U) : Extended U :=
  D g A k eps X (D g A k eps Y V)-D g A k eps Y (D g A k eps X V)-
    D g A k eps (bracket X Y) V

theorem curvature_position_formula (g : Metric U) (A : ShapeMatrix U) (k eps : ℝ)
    (X Y : VF U) :
    curvature g A k eps X Y (position0 U)=
      (k • ((leviCivita g).nabla X Y-(leviCivita g).nabla Y X-bracket X Y),
       k • (hForm g A X Y-hForm g A Y X),
       (-eps*k^2) • (pairing (metricTensor g) X Y-pairing (metricTensor g) Y X)) := by
  rw [curvature,D_position,D_position,D_tangent_scaled,D_tangent_scaled,D_position]
  apply Prod.ext
  · change k • (leviCivita g).nabla X Y-k • (leviCivita g).nabla Y X-
      k • bracket X Y=k • ((leviCivita g).nabla X Y-(leviCivita g).nabla Y X-bracket X Y)
    rw [smul_sub,smul_sub]
  · apply Prod.ext
    · change k • hForm g A X Y-k • hForm g A Y X-0=k • (hForm g A X Y-hForm g A Y X)
      rw [sub_zero,smul_sub]
    · change (-eps*k*k) • pairing (metricTensor g) X Y-(-eps*k*k) •
        pairing (metricTensor g) Y X-0=(-eps*k^2) •
          (pairing (metricTensor g) X Y-pairing (metricTensor g) Y X)
      rw [sub_zero,smul_sub,show -eps*k*k= -eps*k^2 by ring]

/-- In particular no Gauss or Codazzi assumption is used: this is
pure torsion-freeness of the true Levi-Civita connection, self
adjointness of S and symmetry of the actual metric. -/
theorem curvature_position_zero (g : Metric U) (A : ShapeMatrix U)
    (hA : selfAdjoint g A) (k eps : ℝ) (X Y : VF U) :
    curvature g A k eps X Y (position0 U)=0 := by
  have ht := (leviCivita_properties g).1 X Y
  rw [curvature_position_formula,ht,sub_self,hForm_symm g A hA X Y,sub_self,
    pairing_symm (metricTensor g) X Y,sub_self]
  simp

/-- Curvature statement in the source's actual sphere or hyperbolic
parameters. The preceding theorem works for every k and epsilon, so
it does not need a sign or curvature assumption for this direction. -/
def magnitude (c : ℝ) : ℝ := Real.sqrt |c|
def signature (c : ℝ) : ℝ := if 0<c then 1 else -1

theorem signed_curvature {c : ℝ} (hc : c≠0) :
    signature c*(magnitude c)^2=c := by
  rw [magnitude,Real.sq_sqrt (abs_nonneg _),signature]
  by_cases h : 0<c
  · rw [if_pos h,abs_of_pos h,one_mul]
  · rw [if_neg h,abs_of_neg (lt_of_le_of_ne (le_of_not_gt h) hc),neg_one_mul,neg_neg]

/-- Math Workspace anchor: h-ec2d3b80a90e44ac
The genuine extended connection on all smooth sections of the actual
coordinate tangent-plus-two-lines bundle, evaluated on the two
designated unit sections, and its identically zero position curvature. -/
theorem original_exercise (g : Metric U) (A : ShapeMatrix U) (hA : selfAdjoint g A)
    (c : ℝ) (hc : c≠0) (X Y : VF U) :
    D g A (magnitude c) (signature c) X (position0 U)=tangentSection (magnitude c • X) ∧
    D g A (magnitude c) (signature c) X (normal0 U)=tangentSection (-shape A X) ∧
    curvature g A (magnitude c) (signature c) X Y (position0 U)=0 ∧
    signature c*(magnitude c)^2=c :=
  ⟨D_position g A _ _ X,D_normal g A _ _ X,curvature_position_zero g A hA _ _ X Y,
    signed_curvature hc⟩

end
end MathLibrary.DifferentialGeometry.ExtendedPosition
