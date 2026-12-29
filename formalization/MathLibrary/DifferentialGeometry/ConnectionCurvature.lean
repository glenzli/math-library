import MathLibrary.DifferentialGeometry.ConnectionConstraints

namespace MathLibrary.DifferentialGeometry.ConnectionCurvature
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
abbrev VField (U : Opens (Euclidean n)) := CoordinateConnection.Field U

theorem bracket_add_left (X X' Y : VField U) :
    bracket (X+X') Y = bracket X Y + bracket X' Y := by
  funext k
  simp only [bracket,Pi.add_apply,direction_add_left,direction_add_right]
  ring

theorem bracket_antisymm (X Y : VField U) : bracket Y X = -bracket X Y := by
  funext k
  simp only [bracket,Pi.neg_apply]
  ring

theorem bracket_add_right (X Y Y' : VField U) :
    bracket X (Y+Y') = bracket X Y + bracket X Y' := by
  funext k
  simp only [bracket,Pi.add_apply,direction_add_left,direction_add_right]
  ring

/-- The source's bracket rule, proved using the actual smooth-function
product rule already established on the coordinate domain. -/
theorem bracket_scale_left (f : Scalar U) (X Y : VField U) :
    bracket (scale f X) Y = scale f (bracket X Y) - scale (direction Y f) X := by
  funext k
  simp only [bracket,Pi.sub_apply,scale_apply,direction_scale,direction_mul]
  ring

/-- Math Workspace anchor: h-1175d7cba609f25b
The genuine curvature operator of an arbitrary actual connection, using the
actual bracket of smooth vector fields. -/
def curvature (c : Connection U) (X Y Z : VField U) : VField U :=
  c.nabla X (c.nabla Y Z) - c.nabla Y (c.nabla X Z) - c.nabla (bracket X Y) Z

/-- Math Workspace anchor: h-1175d7cba609f25b
The curvature is zero precisely when it vanishes on all three smooth fields. -/
def Flat (c : Connection U) : Prop := ∀ X Y Z, curvature c X Y Z = 0

/-- Math Workspace anchor: h-2f20b6d6eab6dae7
Actual curvature reverses sign under exchange of its first two inputs. -/
theorem curvature_antisymm (c : Connection U) (X Y Z : VField U) :
    curvature c Y X Z = -curvature c X Y Z := by
  simp only [curvature,bracket_antisymm X Y,map_neg,LinearMap.neg_apply]
  abel

@[simp] theorem curvature_same (c : Connection U) (X Z : VField U) :
    curvature c X X Z = 0 := by
  have Hb : bracket X X = 0 := by
    funext k
    simp [bracket]
  simp [curvature,Hb]

theorem curvature_add_first (c : Connection U) (X X' Y Z : VField U) :
    curvature c (X+X') Y Z = curvature c X Y Z + curvature c X' Y Z := by
  simp only [curvature,bracket_add_left,map_add,LinearMap.add_apply]
  abel

theorem curvature_add_second (c : Connection U) (X Y Y' Z : VField U) :
    curvature c X (Y+Y') Z = curvature c X Y Z + curvature c X Y' Z := by
  simp only [curvature,bracket_add_right,map_add,LinearMap.add_apply]
  abel

theorem curvature_add_third (c : Connection U) (X Y Z Z' : VField U) :
    curvature c X Y (Z+Z') = curvature c X Y Z + curvature c X Y Z' := by
  simp only [curvature,map_add]
  abel

/-- Math Workspace anchor: h-2f20b6d6eab6dae7
Function-linearity in the first input of actual curvature. -/
theorem curvature_scale_first (c : Connection U) (f : Scalar U) (X Y Z : VField U) :
    curvature c (scale f X) Y Z = scale f (curvature c X Y Z) := by
  simp only [curvature,c.first_module,c.leibniz,bracket_scale_left,map_sub,LinearMap.sub_apply]
  funext k
  simp only [scale_apply,Pi.sub_apply,Pi.add_apply]
  ring

/-- Math Workspace anchor: h-2f20b6d6eab6dae7
Function-linearity in the second input, by actual antisymmetry. -/
theorem curvature_scale_second (c : Connection U) (f : Scalar U) (X Y Z : VField U) :
    curvature c X (scale f Y) Z = scale f (curvature c X Y Z) := by
  rw [curvature_antisymm c (scale f Y) X,curvature_scale_first,
    curvature_antisymm c X Y]
  funext k
  simp only [Pi.neg_apply,scale_apply,mul_neg,neg_neg]

/-- Math Workspace anchor: h-2f20b6d6eab6dae7
Function-linearity in the third input: the mixed first derivatives cancel,
and the remaining expression vanishes by the true bracket commutator. -/
theorem curvature_scale_third (c : Connection U) (f : Scalar U) (X Y Z : VField U) :
    curvature c X Y (scale f Z) = scale f (curvature c X Y Z) := by
  simp only [curvature,c.leibniz,map_add]
  simp only [bracket_commutator]
  funext k
  simp only [scale_apply,Pi.sub_apply,Pi.add_apply]
  ring

/-- All three maps are genuine linear maps over the actual ring of smooth
functions on the open coordinate domain. -/
def curvatureLinearFirst (c : Connection U) (Y Z : VField U) :
    VField U →ₗ[Scalar U] VField U where
  toFun X := curvature c X Y Z
  map_add' X X' := curvature_add_first c X X' Y Z
  map_smul' f X := curvature_scale_first c f X Y Z

def curvatureLinearSecond (c : Connection U) (X Z : VField U) :
    VField U →ₗ[Scalar U] VField U where
  toFun Y := curvature c X Y Z
  map_add' Y Y' := curvature_add_second c X Y Y' Z
  map_smul' f Y := curvature_scale_second c f X Y Z

def curvatureLinearThird (c : Connection U) (X Y : VField U) :
    VField U →ₗ[Scalar U] VField U where
  toFun Z := curvature c X Y Z
  map_add' Z Z' := curvature_add_third c X Y Z Z'
  map_smul' f Z := curvature_scale_third c f X Y Z

omit [Nonempty ↥U] in
private theorem linear_expand (L : VField U →ₗ[Scalar U] VField U) (X : VField U) :
    L X = ∑ i, scale (X i) (L (unit i)) := by
  conv_lhs => rw [field_expand X]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change L (X i • unit i) = X i • L (unit i)
  exact map_smul L _ _

/-- Math Workspace anchor: h-2f20b6d6eab6dae7
The complete curvature expansion in the actual coordinate fields, the expansion in Proposition 8.8, proved from three genuine function-linear maps. -/
theorem curvature_expansion (c : Connection U) (X Y Z : VField U) :
    curvature c X Y Z =
      ∑ i, ∑ j, ∑ k, scale (X i * Y j * Z k) (curvature c (unit i) (unit j) (unit k)) := by
  change curvatureLinearFirst c Y Z X = _
  rw [linear_expand]
  apply Finset.sum_congr rfl
  intro i _
  change X i • curvatureLinearSecond c (unit i) Z Y = _
  rw [linear_expand,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change X i • (Y j • curvatureLinearThird c (unit i) (unit j) Z) = _
  rw [linear_expand,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change X i • (Y j • (Z k • curvature c (unit i) (unit j) (unit k))) =
    (X i * Y j * Z k) • curvature c (unit i) (unit j) (unit k)
  rw [smul_smul,smul_smul,mul_assoc]

/-- The curvature components at an actual point are the source triple sum of
the actual scalar coordinate values. -/
theorem curvature_components (c : Connection U) (X Y Z : VField U) (p : U) (l : Fin n) :
    curvature c X Y Z l p =
      ∑ i, ∑ j, ∑ k, X i p * Y j p * Z k p * curvature c (unit i) (unit j) (unit k) l p := by
  rw [curvature_expansion]
  simp only [Finset.sum_apply,scale_apply]
  change (ContMDiffMap.evalRingHom p) (∑ i, ∑ j, ∑ k,
    X i * Y j * Z k * curvature c (unit i) (unit j) (unit k) l) = _
  simp only [map_sum,map_mul]
  rfl

/-- Math Workspace anchor: h-2f20b6d6eab6dae7
Curvature at a genuine base point depends only on the three actual tangent
vectors, with no conditions on fields or their derivatives elsewhere. -/
theorem curvature_pointwise (c : Connection U) (p : U)
    (X X' Y Y' Z Z' : VField U)
    (hx : realize X p = realize X' p) (hy : realize Y p = realize Y' p)
    (hz : realize Z p = realize Z' p) :
    realize (curvature c X Y Z) p = realize (curvature c X' Y' Z') p := by
  have read (A B : VField U) (h : realize A p = realize B p) (i : Fin n) :
      A i p = B i p := by
    simpa only [realize_coordinate] using congrArg (fun v => (tangentBasis p).repr v i) h
  apply (tangentBasis p).repr.injective
  apply Finsupp.ext
  intro l
  rw [realize_coordinate,realize_coordinate,curvature_components,curvature_components]
  simp only [read X X' hx,read Y Y' hy,read Z Z' hz]

/-- Math Workspace anchor: h-2f20b6d6eab6dae7
Vanishing on all actual coordinate field triples is necessary and sufficient
for zero curvature of an arbitrary actual connection. -/
theorem flat_iff (c : Connection U) :
    Flat c ↔ ∀ i j k, curvature c (unit i) (unit j) (unit k) = 0 := by
  constructor
  · exact fun h i j k => h (unit i) (unit j) (unit k)
  · intro h X Y Z
    rw [curvature_expansion]
    funext l
    simp [h,Finset.sum_apply,scale_apply]

end
end MathLibrary.DifferentialGeometry.ConnectionCurvature
