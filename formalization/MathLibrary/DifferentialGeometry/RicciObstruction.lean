import MathLibrary.DifferentialGeometry.NormalGauss
import MathLibrary.DifferentialGeometry.FlatJacobi
import MathLibrary.DifferentialGeometry.GaussCylinder

namespace MathLibrary.DifferentialGeometry.RicciObstruction
open Set Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.NormalGauss
open MathLibrary.DifferentialGeometry.RicciCurvature (MetricON metric_basis_repr)
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.GaussCylinder (basis0 basis1 plane_inner)

noncomputable section
abbrev VF := CoordinateConnection.Field (flatDomain 2)
abbrev P := flatDomain 2

/-- Actual constant real symmetric matrices of the source (41.5). -/
def A1 : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
def A2 : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,1]

/-- The true bilinear components are formed using actual coordinate
differentials on the curve-quotient tangent fiber. -/
def h1 (p : P) : LinearMap.BilinForm ℝ (Tangent (Euclidean 2) p) :=
  (flatDx 0 p).smulRight (flatDx 0 p)-(flatDx 1 p).smulRight (flatDx 1 p)
def h2 (p : P) : LinearMap.BilinForm ℝ (Tangent (Euclidean 2) p) :=
  (2:ℝ) • (flatDx 0 p).smulRight (flatDx 0 p)+
  (flatDx 0 p).smulRight (flatDx 1 p)+(flatDx 1 p).smulRight (flatDx 0 p)+
  (flatDx 1 p).smulRight (flatDx 1 p)

theorem h1_read (p : P) (u v : (Tangent (Euclidean 2) p)) :
    h1 p u v=(tangentBasis p).repr u 0*(tangentBasis p).repr v 0-
      (tangentBasis p).repr u 1*(tangentBasis p).repr v 1 := by
  simp [h1,LinearMap.smulRight_apply,smul_eq_mul,flatDx_reading]
theorem h2_read (p : P) (u v : (Tangent (Euclidean 2) p)) :
    h2 p u v=2*(tangentBasis p).repr u 0*(tangentBasis p).repr v 0+
      (tangentBasis p).repr u 0*(tangentBasis p).repr v 1+
      (tangentBasis p).repr u 1*(tangentBasis p).repr v 0+
      (tangentBasis p).repr u 1*(tangentBasis p).repr v 1 := by
  simp [h2,LinearMap.smulRight_apply,smul_eq_mul,flatDx_reading]
  ring

def liftComponent (p : P) (f : LinearMap.BilinForm ℝ (Tangent (Euclidean 2) p)) (e : Plane) : SecondForm p Plane where
  toFun u := (f u).smulRight e
  map_add' u v := by ext w; simp [LinearMap.smulRight_apply,add_smul]
  map_smul' a u := by ext w; simp [LinearMap.smulRight_apply,smul_smul]

/-- Actual Euclidean rank-two normal fiber and actual B. -/
def B (p : P) : SecondForm p Plane :=
  liftComponent p (h1 p) basis0+liftComponent p (h2 p) basis1

theorem B_read (p : P) (u v : (Tangent (Euclidean 2) p)) :
    B p u v=h1 p u v • basis0+h2 p u v • basis1 := rfl

theorem B_components (p : P) (u v : (Tangent (Euclidean 2) p)) :
    B p u v 0=h1 p u v ∧ B p u v 1=h2 p u v := by
  rw [B_read]
  simp [basis0,basis1,EuclideanSpace.basisFun_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem B_symmetric (p : P) : SymmetricB p (B p) := by
  intro u v
  have H1 : h1 p u v=h1 p v u := by rw [h1_read,h1_read]; ring
  have H2 : h2 p u v=h2 p v u := by rw [h2_read,h2_read]; ring
  rw [B_read,B_read,H1,H2]

theorem flat_basis_ON (p : P) : MetricON (flatMetric 2) p (tangentBasis p) := by
  intro i j
  change flatTensor p (tangentBasis p i) (tangentBasis p j)=_
  unfold tangentBasis
  rw [←matrix_apply _ coordinates_mem (coordinates_source p),flatTensor_matrix]
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

def shape1 (p : P) : (Tangent (Euclidean 2) p)→ₗ[ℝ] (Tangent (Euclidean 2) p) := shapeOperator (flatMetric 2) p (B p) basis0
def shape2 (p : P) : (Tangent (Euclidean 2) p)→ₗ[ℝ] (Tangent (Euclidean 2) p) := shapeOperator (flatMetric 2) p (B p) basis1

/-- The endomorphisms derived from the actual B and metric are
exactly the two given matrices in the actual Cartesian tangent basis. -/
theorem shape1_matrix (p : P) :
    LinearMap.toMatrix (tangentBasis p) (tangentBasis p) (shape1 p)=A1 := by
  ext i j
  rw [shape1,shape_matrix _ _ _ _ _ (flat_basis_ON p),plane_inner,
    (B_components p _ _).1,(B_components p _ _).2,h1_read,h2_read]
  fin_cases i <;> fin_cases j <;>
    norm_num [A1,basis0,EuclideanSpace.basisFun_apply,Basis.repr_self,Finsupp.single_apply]

theorem shape2_matrix (p : P) :
    LinearMap.toMatrix (tangentBasis p) (tangentBasis p) (shape2 p)=A2 := by
  ext i j
  rw [shape2,shape_matrix _ _ _ _ _ (flat_basis_ON p),plane_inner,
    (B_components p _ _).1,(B_components p _ _).2,h1_read,h2_read]
  fin_cases i <;> fin_cases j <;>
    norm_num [A2,basis1,EuclideanSpace.basisFun_apply,Basis.repr_self,Finsupp.single_apply]

theorem actual_dets (p : P) : LinearMap.det (shape1 p)= -1 ∧ LinearMap.det (shape2 p)=1 := by
  rw [←LinearMap.det_toMatrix (tangentBasis p) (shape1 p),shape1_matrix,
    ←LinearMap.det_toMatrix (tangentBasis p) (shape2 p),shape2_matrix]
  norm_num [Matrix.det_fin_two,A1,A2]

/-- The full four-input Gauss expression vanishes, not only the
determinants at one chosen pair. This happens for the actual B. -/
theorem gauss_rhs_zero (p : P) (x y z w : (Tangent (Euclidean 2) p)) :
    ⟪B p y z,B p x w⟫_ℝ-⟪B p x z,B p y w⟫_ℝ=0 := by
  rw [plane_inner,plane_inner]
  simp only [(B_components p _ _).1,(B_components p _ _).2,h1_read,h2_read]
  ring

theorem full_gauss (p : P) : GaussAt (flatMetric 2) p (B p) := by
  intro x y z w
  rw [curvature4,flat_curvature,map_zero,LinearMap.zero_apply,gauss_rhs_zero]

theorem flat_K (p : P) : sectionalCurvature (flatMetric 2) p (wholeSection p rfl)=0 := by
  rw [sectionalCurvature,sectionalRatio,curvature4,flat_curvature,map_zero,LinearMap.zero_apply,zero_div]

/-- Smooth normal sections are genuine pairs of smooth real functions;
the normal fiber readout is the actual Euclidean normal plane. -/
def normalEval (V : VF) (p : P) : Plane := planePoint (V 0 p) (V 1 p)

theorem normalEval_zero (p : P) : normalEval 0 p=0 := by
  ext i
  fin_cases i <;> simp [normalEval,planePoint,planeSingle]

theorem normalEval_units (p : P) :
    normalEval (unit 0) p=basis0 ∧ normalEval (unit 1) p=basis1 := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [normalEval,unit,planePoint,planeSingle,basis0,basis1,EuclideanSpace.basisFun_apply]

/-- The genuine smooth components of the same pointwise B. -/
def fieldB (X Y : VF) : VF :=
  ![X 0*Y 0-X 1*Y 1,
    X 0*Y 0+X 0*Y 0+X 0*Y 1+X 1*Y 0+X 1*Y 1]

theorem fieldB_zero (X Y : VF) : fieldB X Y 0=X 0*Y 0-X 1*Y 1 := rfl
theorem fieldB_one (X Y : VF) :
    fieldB X Y 1=X 0*Y 0+X 0*Y 0+X 0*Y 1+X 1*Y 0+X 1*Y 1 := rfl

theorem fieldB_actual (X Y : VF) (p : P) :
    normalEval (fieldB X Y) p=B p (realize X p) (realize Y p) := by
  ext i
  fin_cases i
  · change normalEval (fieldB X Y) p 0=B p (realize X p) (realize Y p) 0
    simp only [(B_components p _ _).1,h1_read,realize_coordinate]
    simp [normalEval,fieldB_zero,planePoint,planeSingle]
  · change normalEval (fieldB X Y) p 1=B p (realize X p) (realize Y p) 1
    simp only [(B_components p _ _).2,h2_read,realize_coordinate]
    simp [normalEval,fieldB_one,planePoint,planeSingle]
    ring

/-- Actual ordinary normal connection on the trivial Euclidean
normal plane, and actual flat Levi-Civita connection on the base,
both have the same zero Christoffel component expression. -/
theorem flat_derivative (X Y : VF) (i : Fin 2) :
    (flatConnection 2).nabla X Y i=direction X (Y i) := by
  simp [flatConnection,connectionFormula]

theorem direction_sub_right (X : VF) (a b : Scalar P) :
    direction X (a-b)=direction X a-direction X b :=
  (directionLinear X).map_sub a b

/-- Full genuine covariant derivative of the smooth second fundamental
form (41.2), with the actual tangent and normal flat connections. -/
def covB (X Y Z : VF) : VF :=
  (flatConnection 2).nabla X (fieldB Y Z)-
    fieldB ((leviCivita (flatMetric 2)).nabla X Y) Z-
    fieldB Y ((leviCivita (flatMetric 2)).nabla X Z)

theorem covB_zero (X Y Z : VF) : covB X Y Z=0 := by
  rw [covB,←flat_leviCivita]
  funext i
  fin_cases i
  · change ((flatConnection 2).nabla X (fieldB Y Z)-
        fieldB ((flatConnection 2).nabla X Y) Z-fieldB Y ((flatConnection 2).nabla X Z)) 0=0
    simp only [Pi.sub_apply,flat_derivative,fieldB_zero,direction_sub_right,direction_mul]
    ring
  · change ((flatConnection 2).nabla X (fieldB Y Z)-
        fieldB ((flatConnection 2).nabla X Y) Z-fieldB Y ((flatConnection 2).nabla X Z)) 1=0
    simp only [Pi.sub_apply,flat_derivative,fieldB_one,direction_add_right,direction_mul]
    ring

theorem codazzi (X Y Z : VF) : covB X Y Z=covB Y X Z := by rw [covB_zero,covB_zero]

/-- Actual normal curvature of the given flat normal connection is
zero on every smooth normal field. This follows from real flat
curvature, not an additional Ricci assumption. -/
theorem normal_curvature_zero (X Y V : VF) : curvature (flatConnection 2) X Y V=0 := by
  funext i
  apply ContMDiffMap.ext
  intro p
  have H := flat_curvature p (realize X p) (realize Y p) (realize V p)
  rw [←flat_leviCivita,curvatureAt_fields] at H
  have H' := congrArg (fun u : Tangent (Euclidean 2) p=>(tangentBasis p).repr u i) H
  simpa only [realize_coordinate,map_zero,Finsupp.zero_apply,ContMDiffMap.coe_zero,Pi.zero_apply] using H'

/-- The true commutator of the actual shape endomorphisms A_xi,A_eta. -/
def commutator (p : P) (xi eta : Plane) : (Tangent (Euclidean 2) p)→ₗ[ℝ] (Tangent (Euclidean 2) p) :=
  (shapeOperator (flatMetric 2) p (B p) xi).comp (shapeOperator (flatMetric 2) p (B p) eta)-
  (shapeOperator (flatMetric 2) p (B p) eta).comp (shapeOperator (flatMetric 2) p (B p) xi)

theorem commutator_matrix (p : P) :
    LinearMap.toMatrix (tangentBasis p) (tangentBasis p) (commutator p basis0 basis1)=
      (!![0,2;-2,0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  change LinearMap.toMatrix (tangentBasis p) (tangentBasis p)
    ((shape1 p).comp (shape2 p)-(shape2 p).comp (shape1 p))=_
  rw [map_sub,LinearMap.toMatrix_comp (tangentBasis p) (tangentBasis p) (tangentBasis p),
    LinearMap.toMatrix_comp (tangentBasis p) (tangentBasis p) (tangentBasis p),
    shape1_matrix,shape2_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A1,A2,Matrix.mul_apply,Fin.sum_univ_two]

theorem ricci_right_value (p : P) :
    (flatMetric 2).bilinear p (commutator p basis0 basis1 (tangentBasis p 0))
      (tangentBasis p 1)= -2 := by
  rw [←metric_basis_repr _ _ (tangentBasis p) (flat_basis_ON p),←LinearMap.toMatrix_apply,
    commutator_matrix]
  rfl

/-- The literal necessary Ricci identity (41.4) for the actual
smooth tangent directions and smooth normal sections. -/
def RicciEquation : Prop :=
  ∀ (X Y xi eta : VF) (p : P),
    ⟪normalEval (curvature (flatConnection 2) X Y xi) p,normalEval eta p⟫_ℝ=
      (flatMetric 2).bilinear p
        (commutator p (normalEval xi p) (normalEval eta p) (realize X p)) (realize Y p)

theorem ricci_left_zero (X Y xi eta : VF) (p : P) :
    ⟪normalEval (curvature (flatConnection 2) X Y xi) p,normalEval eta p⟫_ℝ=0 := by
  rw [normal_curvature_zero,normalEval_zero,inner_zero_left]

set_option maxRecDepth 2048 in
theorem ricci_fails : ¬RicciEquation := by
  intro h
  unfold RicciEquation at h
  let p : P := ⟨0,by simp [flatDomain]⟩
  have H := h (unit 0) (unit 1) (unit 0) (unit 1) p
  have HL := ricci_left_zero (unit 0) (unit 1) (unit 0) (unit 1) p
  have HR : (flatMetric 2).bilinear p
      (commutator p (normalEval (unit 0) p) (normalEval (unit 1) p) (realize (unit 0) p))
      (realize (unit 1) p)= -2 := by
    rw [(normalEval_units p).1,(normalEval_units p).2,
      unit_realization (U:=P) 0 p,unit_realization (U:=P) 1 p]
    exact ricci_right_value p
  have Hbad : (0:ℝ)= -2 := HL.symm.trans (H.trans HR)
  norm_num at Hbad

/-- Math Workspace anchor: h-f1ec3e6fe99719b4
Exact Exercise 41.2. The true prescribed flat-plane and rank-two
normal connection data satisfy Gauss and Codazzi but violate the
necessary Ricci identity of an immersion into Euclidean four-space.
The obstruction is in the concrete data, not an assumed failure of
existence or a free-standing matrix equality. -/
theorem original_exercise (p : P) :
    GaussAt (flatMetric 2) p (B p) ∧
    sectionalCurvature (flatMetric 2) p (wholeSection p rfl)=0 ∧
    LinearMap.det (shape1 p)= -1 ∧ LinearMap.det (shape2 p)=1 ∧
    (∀ X Y Z : VF,covB X Y Z=covB Y X Z) ∧
    (flatMetric 2).bilinear p (commutator p basis0 basis1 (tangentBasis p 0))
      (tangentBasis p 1)= -2 ∧ ¬RicciEquation :=
  ⟨full_gauss p,flat_K p,(actual_dets p).1,(actual_dets p).2,codazzi,ricci_right_value p,ricci_fails⟩

end
end MathLibrary.DifferentialGeometry.RicciObstruction
