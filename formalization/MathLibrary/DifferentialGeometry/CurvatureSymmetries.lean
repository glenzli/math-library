import MathLibrary.DifferentialGeometry.GeodesicArcLength

namespace MathLibrary.DifferentialGeometry.CurvatureSymmetries
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

/-- Actual Lie bracket Jacobi identity on the full module of smooth sections.
This follows by cancellation of the genuine differential operators, not by
postulating a Lie algebra structure for the fields. -/
theorem bracket_jacobi_actual (X Y Z : VField U) :
    bracket X (bracket Y Z) + bracket Y (bracket Z X) + bracket Z (bracket X Y) = 0 := by
  funext k
  change (direction X (bracket Y Z k) - direction (bracket Y Z) (X k)) +
    (direction Y (bracket Z X k) - direction (bracket Z X) (Y k)) +
    (direction Z (bracket X Y k) - direction (bracket X Y) (Z k)) = 0
  rw [bracket_commutator Y Z,bracket_commutator Z X,bracket_commutator X Y]
  change direction X (direction Y (Z k)-direction Z (Y k)) -
    (direction Y (direction Z (X k))-direction Z (direction Y (X k))) +
    (direction Y (direction Z (X k)-direction X (Z k)) -
      (direction Z (direction X (Y k))-direction X (direction Z (Y k)))) +
    (direction Z (direction X (Y k)-direction Y (X k)) -
      (direction X (direction Y (Z k))-direction Y (direction X (Z k)))) = 0
  have h (A : VField U) (f g : Scalar U) :
      direction A (f-g) = direction A f-direction A g :=
    (directionLinear A).map_sub f g
  rw [h X,h Y,h Z]
  ring

/-- Actual first Bianchi identity for every torsion-free connection on
the actual smooth fields, by exactly the bracket-cyclic calculation. -/
theorem bianchi_fields (c : Connection U) (hc : TorsionFree c) (X Y Z : VField U) :
    curvature c X Y Z + curvature c Y Z X + curvature c Z X Y = 0 := by
  calc
    _ = (c.nabla X (c.nabla Y Z) - c.nabla X (c.nabla Z Y) - c.nabla (bracket Y Z) X) +
        (c.nabla Y (c.nabla Z X) - c.nabla Y (c.nabla X Z) - c.nabla (bracket Z X) Y) +
        (c.nabla Z (c.nabla X Y) - c.nabla Z (c.nabla Y X) - c.nabla (bracket X Y) Z) := by
      unfold curvature
      abel
    _ = (c.nabla X (bracket Y Z) - c.nabla (bracket Y Z) X) +
        (c.nabla Y (bracket Z X) - c.nabla (bracket Z X) Y) +
        (c.nabla Z (bracket X Y) - c.nabla (bracket X Y) Z) := by
      rw [← map_sub, hc Y Z,← map_sub,hc Z X,← map_sub,hc X Y]
    _ = _ := by rw [hc X (bracket Y Z),hc Y (bracket Z X),hc Z (bracket X Y),bracket_jacobi_actual]

private theorem pairing_sub_left (g : SmoothTensor U) (X Y Z : VField U) :
    pairing g (X-Y) Z = pairing g X Z-pairing g Y Z := by
  have H := pairing_add_left g (X-Y) Y Z
  rw [sub_add_cancel] at H
  exact eq_sub_of_add_eq H.symm
private theorem pairing_sub_right (g : SmoothTensor U) (X Y Z : VField U) :
    pairing g X (Y-Z) = pairing g X Y-pairing g X Z := by
  have H := pairing_add_right g X (Y-Z) Z
  rw [sub_add_cancel] at H
  exact eq_sub_of_add_eq H.symm

/-- Actual metric compatibility forces skewness in the last two positions
of the four-slot curvature tensor by differentiating the genuine scalar pairing. -/
theorem curvature_metric_skew (c : Connection U) (g : SmoothTensor U) (hc : MetricCompatible c g)
    (X Y Z W : VField U) :
    pairing g (curvature c X Y Z) W + pairing g Z (curvature c X Y W) = 0 := by
  have HXY : direction X (direction Y (pairing g Z W)) =
      (pairing g (c.nabla X (c.nabla Y Z)) W + pairing g (c.nabla Y Z) (c.nabla X W)) +
      (pairing g (c.nabla X Z) (c.nabla Y W) + pairing g Z (c.nabla X (c.nabla Y W))) := by
    rw [hc Y Z W,direction_add_right,hc X (c.nabla Y Z) W,hc X Z (c.nabla Y W)]
  have HYX : direction Y (direction X (pairing g Z W)) =
      (pairing g (c.nabla Y (c.nabla X Z)) W + pairing g (c.nabla X Z) (c.nabla Y W)) +
      (pairing g (c.nabla Y Z) (c.nabla X W) + pairing g Z (c.nabla Y (c.nabla X W))) := by
    rw [hc X Z W,direction_add_right,hc Y (c.nabla X Z) W,hc Y Z (c.nabla X W)]
  have H := bracket_commutator X Y (pairing g Z W)
  rw [HXY,HYX,hc (bracket X Y) Z W] at H
  simp only [curvature,pairing_sub_left,pairing_sub_right]
  linear_combination -H

/-- Actual four-slot field expression, defined with the real metric and
the real covariant curvature operator (reuses the previous chapter's curvature). -/
def fieldCurvature4 (g : Metric U) (X Y Z W : VField U) : Scalar U :=
  pairing (metricTensor g) (curvature (leviCivita g) X Y Z) W

theorem fieldCurvature4_first_skew (g : Metric U) (X Y Z W : VField U) :
    fieldCurvature4 g Y X Z W = -fieldCurvature4 g X Y Z W := by
  unfold fieldCurvature4
  rw [curvature_antisymm]
  have H := pairing_add_left (metricTensor g) (curvature (leviCivita g) X Y Z)
    (-curvature (leviCivita g) X Y Z) W
  rw [add_neg_cancel] at H
  have H0 := pairing_add_left (metricTensor g) (0:VField U) 0 W
  rw [zero_add] at H0
  have hh : pairing (metricTensor g) (0:VField U) W = 0 := by linear_combination -H0
  rw [hh] at H
  linear_combination -H

theorem fieldCurvature4_last_skew (g : Metric U) (X Y Z W : VField U) :
    fieldCurvature4 g X Y W Z = -fieldCurvature4 g X Y Z W := by
  have H := curvature_metric_skew (leviCivita g) (metricTensor g)
    (leviCivita_properties g).2 X Y Z W
  rw [pairing_symm (metricTensor g) Z (curvature (leviCivita g) X Y W)] at H
  unfold fieldCurvature4
  linear_combination H

/-- A genuine smooth field extending any actual tangent vector, via the
existing coordinate-tangent basis. Its value at p is exactly v. -/
def extendTangent (p : U) (v : Tangent (Euclidean n) p) : VField U :=
  fun i => realScalar ((tangentBasis p).repr v i)
theorem extendTangent_value (p : U) (v : Tangent (Euclidean n) p) :
    realize (extendTangent p v) p = v := by
  apply (tangentBasis p).repr.injective
  ext i
  rw [realize_coordinate,extendTangent,realScalar_apply]

/-- The genuine pointwise curvature, valued in the actual curve-quotient
tangent space, defined from actual smooth representatives. -/
def curvatureAt (c : Connection U) (p : U) (u v w : Tangent (Euclidean n) p) :
    Tangent (Euclidean n) p :=
  realize (curvature c (extendTangent p u) (extendTangent p v) (extendTangent p w)) p

theorem curvatureAt_fields (c : Connection U) (p : U) (X Y Z : VField U) :
    curvatureAt c p (realize X p) (realize Y p) (realize Z p) =
      realize (curvature c X Y Z) p := by
  unfold curvatureAt
  exact curvature_pointwise c p _ _ _ _ _ _
    (extendTangent_value p _) (extendTangent_value p _) (extendTangent_value p _)

theorem curvatureAt_add_first (c : Connection U) (p : U) (u u' v w : Tangent (Euclidean n) p) :
    curvatureAt c p (u+u') v w = curvatureAt c p u v w+curvatureAt c p u' v w := by
  let X := extendTangent p u
  let X' := extendTangent p u'
  let Y := extendTangent p v
  let Z := extendTangent p w
  have H := curvatureAt_fields c p (X+X') Y Z
  rw [realize_add,curvature_add_first,realize_add] at H
  change curvatureAt c p (realize X p+realize X' p) (realize Y p) (realize Z p)=_ at H
  rw [← curvatureAt_fields c p X Y Z,← curvatureAt_fields c p X' Y Z] at H
  simpa [X,X',Y,Z,extendTangent_value] using H

theorem curvatureAt_add_second (c : Connection U) (p : U) (u v v' w : Tangent (Euclidean n) p) :
    curvatureAt c p u (v+v') w = curvatureAt c p u v w+curvatureAt c p u v' w := by
  let X := extendTangent p u
  let Y := extendTangent p v
  let Y' := extendTangent p v'
  let Z := extendTangent p w
  have H := curvatureAt_fields c p X (Y+Y') Z
  rw [realize_add,curvature_add_second,realize_add] at H
  rw [← curvatureAt_fields c p X Y Z,← curvatureAt_fields c p X Y' Z] at H
  simpa [X,Y,Y',Z,extendTangent_value] using H

theorem curvatureAt_add_third (c : Connection U) (p : U) (u v w w' : Tangent (Euclidean n) p) :
    curvatureAt c p u v (w+w') = curvatureAt c p u v w+curvatureAt c p u v w' := by
  let X := extendTangent p u
  let Y := extendTangent p v
  let Z := extendTangent p w
  let Z' := extendTangent p w'
  have H := curvatureAt_fields c p X Y (Z+Z')
  rw [realize_add,curvature_add_third,realize_add] at H
  rw [← curvatureAt_fields c p X Y Z,← curvatureAt_fields c p X Y Z'] at H
  simpa [X,Y,Z,Z',extendTangent_value] using H

theorem curvatureAt_smul_first (c : Connection U) (p : U) (a : ℝ) (u v w : Tangent (Euclidean n) p) :
    curvatureAt c p (a • u) v w = a • curvatureAt c p u v w := by
  let X := extendTangent p u
  let Y := extendTangent p v
  let Z := extendTangent p w
  have H := curvatureAt_fields c p (scale (realScalar a) X) Y Z
  rw [scale_realization,realScalar_apply,curvature_scale_first,scale_realization,realScalar_apply,
    ← curvatureAt_fields c p X Y Z] at H
  simpa [X,Y,Z,extendTangent_value] using H

theorem curvatureAt_smul_second (c : Connection U) (p : U) (a : ℝ) (u v w : Tangent (Euclidean n) p) :
    curvatureAt c p u (a • v) w = a • curvatureAt c p u v w := by
  let X := extendTangent p u
  let Y := extendTangent p v
  let Z := extendTangent p w
  have H := curvatureAt_fields c p X (scale (realScalar a) Y) Z
  rw [scale_realization,realScalar_apply,curvature_scale_second,scale_realization,realScalar_apply,
    ← curvatureAt_fields c p X Y Z] at H
  simpa [X,Y,Z,extendTangent_value] using H

theorem curvatureAt_smul_third (c : Connection U) (p : U) (a : ℝ) (u v w : Tangent (Euclidean n) p) :
    curvatureAt c p u v (a • w) = a • curvatureAt c p u v w := by
  let X := extendTangent p u
  let Y := extendTangent p v
  let Z := extendTangent p w
  have H := curvatureAt_fields c p X Y (scale (realScalar a) Z)
  rw [scale_realization,realScalar_apply,curvature_scale_third,scale_realization,realScalar_apply,
    ← curvatureAt_fields c p X Y Z] at H
  simpa [X,Y,Z,extendTangent_value] using H

/-- Smooth coordinate components of the genuine pointwise tensor are exactly
the components of the already actual smooth field curvature. -/
theorem curvatureAt_coord (c : Connection U) (p : U) (i j k l : Fin n) :
    (tangentBasis p).repr (curvatureAt c p (tangentBasis p i) (tangentBasis p j) (tangentBasis p k)) l =
      curvature c (unit i) (unit j) (unit k) l p := by
  have H := curvatureAt_fields c p (unit i) (unit j) (unit k)
  rw [unit_realization,unit_realization,unit_realization] at H
  rw [H,realize_coordinate]

theorem curvatureAt_coord_smooth (c : Connection U) (i j k l : Fin n) :
    ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,ℝ)) ∞ (fun p : U =>
      (tangentBasis p).repr (curvatureAt c p (tangentBasis p i) (tangentBasis p j) (tangentBasis p k)) l) := by
  have H : (fun p : U => (tangentBasis p).repr
      (curvatureAt c p (tangentBasis p i) (tangentBasis p j) (tangentBasis p k)) l) =
      fun p : U => curvature c (unit i) (unit j) (unit k) l p := funext (fun p => curvatureAt_coord c p i j k l)
  rw [H]
  exact (curvature c (unit i) (unit j) (unit k) l).contMDiff

theorem realize_neg (X : VField U) (p : U) : realize (-X) p = -realize X p := by
  apply (tangentBasis p).repr.injective
  ext i
  rw [realize_coordinate,map_neg,Finsupp.neg_apply,realize_coordinate]
  rfl

theorem curvatureAt_first_skew (c : Connection U) (p : U) (u v w : Tangent (Euclidean n) p) :
    curvatureAt c p v u w = -curvatureAt c p u v w := by
  rw [curvatureAt,curvatureAt,curvature_antisymm,realize_neg]

theorem curvatureAt_same (c : Connection U) (p : U) (u w : Tangent (Euclidean n) p) :
    curvatureAt c p u u w=0 := by
  rw [curvatureAt,curvature_same]
  apply (tangentBasis p).repr.injective
  ext i
  rw [realize_coordinate,map_zero,Finsupp.zero_apply]
  rfl

/-- Math Workspace anchor: h-df3ef08f223164fc
The actual first Bianchi identity on the genuine pointwise tangent spaces. -/
theorem curvatureAt_bianchi (g : Metric U) (p : U) (u v w : Tangent (Euclidean n) p) :
    curvatureAt (leviCivita g) p u v w +
      curvatureAt (leviCivita g) p v w u + curvatureAt (leviCivita g) p w u v=0 := by
  unfold curvatureAt
  rw [← realize_add,← realize_add,
    bianchi_fields (leviCivita g) (leviCivita_properties g).1]
  apply (tangentBasis p).repr.injective
  ext i
  rw [realize_coordinate,map_zero,Finsupp.zero_apply]
  rfl

/-- The source's genuine four-slot expression on actual tangent vectors. -/
def curvature4 (g : Metric U) (p : U) (u v w z : Tangent (Euclidean n) p) : ℝ :=
  g.bilinear p (curvatureAt (leviCivita g) p u v w) z

theorem curvature4_fields (g : Metric U) (p : U) (X Y Z W : VField U) :
    curvature4 g p (realize X p) (realize Y p) (realize Z p) (realize W p) =
      fieldCurvature4 g X Y Z W p := by
  rw [curvature4,curvatureAt_fields,fieldCurvature4,pairing_actual]
  rfl

theorem curvature4_first_skew (g : Metric U) (p : U) (u v w z : Tangent (Euclidean n) p) :
    curvature4 g p v u w z = -curvature4 g p u v w z := by
  unfold curvature4
  rw [curvatureAt_first_skew,map_neg,LinearMap.neg_apply]

theorem curvature4_last_skew (g : Metric U) (p : U) (u v w z : Tangent (Euclidean n) p) :
    curvature4 g p u v z w = -curvature4 g p u v w z := by
  let X := extendTangent p u
  let Y := extendTangent p v
  let Z := extendTangent p w
  let W := extendTangent p z
  have H := congrArg (fun f : Scalar U => f p) (fieldCurvature4_last_skew g X Y Z W)
  change fieldCurvature4 g X Y W Z p = -fieldCurvature4 g X Y Z W p at H
  rw [← curvature4_fields,← curvature4_fields] at H
  simpa [X,Y,Z,W,extendTangent_value] using H

theorem curvature4_cyclic (g : Metric U) (p : U) (u v w z : Tangent (Euclidean n) p) :
    curvature4 g p u v w z+curvature4 g p v w u z+curvature4 g p w u v z=0 := by
  unfold curvature4
  have H := congrArg (fun V => g.bilinear p V z) (curvatureAt_bianchi g p u v w)
  simpa only [map_add,LinearMap.add_apply,map_zero,LinearMap.zero_apply] using H

theorem curvature4_add_first (g : Metric U) (p : U) (u u' v w z : Tangent (Euclidean n) p) :
    curvature4 g p (u+u') v w z=curvature4 g p u v w z+curvature4 g p u' v w z := by
  simp [curvature4,curvatureAt_add_first,map_add,LinearMap.add_apply]
theorem curvature4_add_second (g : Metric U) (p : U) (u v v' w z : Tangent (Euclidean n) p) :
    curvature4 g p u (v+v') w z=curvature4 g p u v w z+curvature4 g p u v' w z := by
  simp [curvature4,curvatureAt_add_second,map_add,LinearMap.add_apply]
theorem curvature4_add_third (g : Metric U) (p : U) (u v w w' z : Tangent (Euclidean n) p) :
    curvature4 g p u v (w+w') z=curvature4 g p u v w z+curvature4 g p u v w' z := by
  simp [curvature4,curvatureAt_add_third,map_add,LinearMap.add_apply]
theorem curvature4_add_fourth (g : Metric U) (p : U) (u v w z z' : Tangent (Euclidean n) p) :
    curvature4 g p u v w (z+z')=curvature4 g p u v w z+curvature4 g p u v w z' := by
  simp [curvature4,map_add]
theorem curvature4_smul_first (g : Metric U) (p : U) (a : ℝ) (u v w z : Tangent (Euclidean n) p) :
    curvature4 g p (a • u) v w z=a*curvature4 g p u v w z := by
  simp [curvature4,curvatureAt_smul_first,map_smul,LinearMap.smul_apply,smul_eq_mul]
theorem curvature4_smul_second (g : Metric U) (p : U) (a : ℝ) (u v w z : Tangent (Euclidean n) p) :
    curvature4 g p u (a • v) w z=a*curvature4 g p u v w z := by
  simp [curvature4,curvatureAt_smul_second,map_smul,LinearMap.smul_apply,smul_eq_mul]
theorem curvature4_smul_third (g : Metric U) (p : U) (a : ℝ) (u v w z : Tangent (Euclidean n) p) :
    curvature4 g p u v (a • w) z=a*curvature4 g p u v w z := by
  simp [curvature4,curvatureAt_smul_third,map_smul,LinearMap.smul_apply,smul_eq_mul]
theorem curvature4_smul_fourth (g : Metric U) (p : U) (a : ℝ) (u v w z : Tangent (Euclidean n) p) :
    curvature4 g p u v w (a • z)=a*curvature4 g p u v w z := by
  simp [curvature4,map_smul,smul_eq_mul]

end
end MathLibrary.DifferentialGeometry.CurvatureSymmetries
