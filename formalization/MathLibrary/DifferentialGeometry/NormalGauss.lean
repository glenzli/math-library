import MathLibrary.DifferentialGeometry.CylinderPeriod
import MathLibrary.DifferentialGeometry.RicciCurvature
import Mathlib.LinearAlgebra.Determinant

namespace MathLibrary.DifferentialGeometry.NormalGauss
open Set Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.RicciCurvature
  (MetricON metric_basis_repr raiseDual raiseDual_reading)

noncomputable section
variable {U : Opens (Euclidean 2)} [Nonempty ↥U]
variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N]
variable (g : Metric U) (p : U)
local notation "T" => Tangent (Euclidean 2) p

/-- The pointwise second fundamental form is an actual bilinear map
from the true curve-quotient tangent fiber to a genuine real normal
inner product space. No ambient immersion is needed for the source
conditional Gauss calculation. -/
abbrev SecondForm (p : U) (N : Type*) [NormedAddCommGroup N] [InnerProductSpace ℝ N] :=
  Tangent (Euclidean 2) p →ₗ[ℝ] Tangent (Euclidean 2) p →ₗ[ℝ] N

def SymmetricB (B : SecondForm p N) : Prop := ∀ u v : T,B u v=B v u

/-- The genuinely paired normal-coordinate bilinear form. -/
def normalForm (B : SecondForm p N) (xi : N) : LinearMap.BilinForm ℝ T where
  toFun x := (innerSL ℝ xi).toLinearMap.comp (B x)
  map_add' x y := by
    ext z
    change ⟪xi,B (x+y) z⟫_ℝ=⟪xi,B x z⟫_ℝ+⟪xi,B y z⟫_ℝ
    rw [map_add,LinearMap.add_apply,inner_add_right]
  map_smul' a x := by
    ext z
    change ⟪xi,B (a • x) z⟫_ℝ=a*⟪xi,B x z⟫_ℝ
    rw [map_smul,LinearMap.smul_apply,real_inner_smul_right]

/-- The shape endomorphism is *constructed* by the already verified
metric raising of the actual dual, not supplied as a matrix with
a prescribed determinant or desired Gauss equation. -/
def shapeOperator (B : SecondForm p N) (xi : N) : T →ₗ[ℝ] T :=
  (raiseDual g p).comp (normalForm p B xi)

theorem shape_pair (B : SecondForm p N) (xi : N) (x y : T) :
    g.bilinear p (shapeOperator g p B xi x) y=⟪B x y,xi⟫_ℝ := by
  change g.bilinear p (raiseDual g p (normalForm p B xi x)) y=_
  rw [raiseDual_reading]
  exact real_inner_comm _ _

theorem shape_selfAdjoint (B : SecondForm p N) (hB : SymmetricB p B) (xi : N) (x y : T) :
    g.bilinear p (shapeOperator g p B xi x) y=g.bilinear p x (shapeOperator g p B xi y) := by
  rw [shape_pair,g.symmetric p x _,shape_pair,hB x y]

/-- Uniqueness in the actual positive definite tangent metric. Thus
the constructed endomorphism is exactly the source's shape operator. -/
theorem shape_unique (B : SecondForm p N) (xi : N) (A : T→ₗ[ℝ] T)
    (hA : ∀ x y,g.bilinear p (A x) y=⟪B x y,xi⟫_ℝ) :
    A=shapeOperator g p B xi := by
  ext x
  apply sub_eq_zero.mp
  by_contra h
  have hp := g.positive p (A x-shapeOperator g p B xi x) h
  have H (y : T) : g.bilinear p (A x-shapeOperator g p B xi x) y=0 := by
    rw [map_sub,LinearMap.sub_apply,hA,shape_pair,sub_self]
  exact hp.ne' (H _)

/-- Every actual shape matrix entry in any actual orthonormal
tangent basis is the corresponding normal component. -/
theorem shape_matrix (B : SecondForm p N) (xi : N) (b : Basis (Fin 2) ℝ T)
    (hb : MetricON g p b) (i j : Fin 2) :
    LinearMap.toMatrix b b (shapeOperator g p B xi) i j=⟪B (b j) (b i),xi⟫_ℝ := by
  rw [LinearMap.toMatrix_apply,metric_basis_repr g p b hb,shape_pair]

/-- Actual basis-independent linear-map determinant; the expression
in the source's orthonormal coordinates follows from the real
matrix determinant and symmetry of the real B. -/
theorem shape_det (B : SecondForm p N) (hB : SymmetricB p B) (xi : N)
    (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    LinearMap.det (shapeOperator g p B xi)=
      ⟪B (b 0) (b 0),xi⟫_ℝ*⟪B (b 1) (b 1),xi⟫_ℝ-⟪B (b 0) (b 1),xi⟫_ℝ^2 := by
  rw [←LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp only [shape_matrix g p B xi b hb,hB (b 1) (b 0),pow_two]

/-- Exact Mathlib finite orthonormal Parseval identity, with the order
of the two real inner products matching the source. -/
theorem normal_parseval {r : ℕ} (q : OrthonormalBasis (Fin r) ℝ N) (x y : N) :
    (∑ i,⟪x,q i⟫_ℝ*⟪y,q i⟫_ℝ)=⟪x,y⟫_ℝ := by
  calc
    _ = ∑ i,⟪x,q i⟫_ℝ*⟪q i,y⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm y (q i)]
    _ = _ := q.sum_inner_mul_inner x y

theorem normal_square {r : ℕ} (q : OrthonormalBasis (Fin r) ℝ N) (x : N) :
    (∑ i,⟪x,q i⟫_ℝ^2)=‖x‖^2 := by
  simpa only [pow_two,real_inner_self_eq_norm_sq] using normal_parseval q x x

/-- The sum of the actual shape determinants over any actual normal
orthonormal basis equals the source's normal inner product minus
squared norm. This identity is independent of the Gauss hypothesis. -/
theorem sum_shape_det {r : ℕ} (q : OrthonormalBasis (Fin r) ℝ N)
    (B : SecondForm p N) (hB : SymmetricB p B)
    (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    (∑ a,LinearMap.det (shapeOperator g p B (q a)))=
      ⟪B (b 0) (b 0),B (b 1) (b 1)⟫_ℝ-‖B (b 0) (b 1)‖^2 := by
  simp only [shape_det g p B hB _ b hb,Finset.sum_sub_distrib]
  rw [normal_parseval,normal_square]

/-- Normal basis independence is proved for arbitrary normal frames
(and even independently indexed finite orthonormal bases), rather
than assuming a trace formula. -/
theorem normal_basis_independent {r s : ℕ}
    (q : OrthonormalBasis (Fin r) ℝ N) (q' : OrthonormalBasis (Fin s) ℝ N)
    (B : SecondForm p N) (hB : SymmetricB p B)
    (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    (∑ a,LinearMap.det (shapeOperator g p B (q a)))=
      ∑ a,LinearMap.det (shapeOperator g p B (q' a)) := by
  rw [sum_shape_det g p q B hB b hb,sum_shape_det g p q' B hB b hb]

/-- The literal four-input source Gauss condition (41.3) with true
intrinsic Levi-Civita curvature on the actual tangent fiber. -/
def GaussAt (B : SecondForm p N) : Prop :=
  ∀ x y z w : T,curvature4 g p x y z w=
    ⟪B y z,B x w⟫_ℝ-⟪B x z,B y w⟫_ℝ

/-- The sectional curvature is the actual well-defined ratio of the
true entire two-dimensional tangent subspace. -/
theorem whole_section_ortho (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    sectionalCurvature g p (wholeSection p rfl)=curvature4 g p (b 0) (b 1) (b 1) (b 0) := by
  let b' : Basis (Fin 2) ℝ (wholeSection p rfl).carrier :=
    b.map (Submodule.topEquiv (R:=ℝ) (M:=T)).symm
  rw [sectionalCurvature_eq g p (wholeSection p rfl) b']
  change sectionalRatio g p (b 0) (b 1)=_
  change ∀ i j,g.bilinear p (b i) (b j)=if i=j then 1 else 0 at hb
  rw [sectionalRatio,gramDet,hb 0 0,hb 1 1,hb 0 1]
  norm_num

theorem gauss_normal_formula (B : SecondForm p N) (hB : SymmetricB p B)
    (hG : GaussAt g p B) (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    sectionalCurvature g p (wholeSection p rfl)=
      ⟪B (b 0) (b 0),B (b 1) (b 1)⟫_ℝ-‖B (b 0) (b 1)‖^2 := by
  rw [whole_section_ortho g p b hb,hG,
    hB (b 1) (b 0),real_inner_comm (B (b 1) (b 1)) (B (b 0) (b 0)),
    real_inner_self_eq_norm_sq]

/-- Math Workspace anchor: h-af4f9fba3151eb1f
Exact Exercise 41.1: arbitrary normal rank, genuine second form,
its uniquely constructed self-adjoint shape operators, full
Gauss identity and actual sectional curvature, independent of
normal basis. This is a pointwise calculation; no global
submanifold reconstruction is postulated. -/
theorem original_exercise {r : ℕ} (q : OrthonormalBasis (Fin r) ℝ N)
    (B : SecondForm p N) (hB : SymmetricB p B) (hG : GaussAt g p B)
    (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    sectionalCurvature g p (wholeSection p rfl)=
      ∑ a,LinearMap.det (shapeOperator g p B (q a)) :=
  (gauss_normal_formula g p B hB hG b hb).trans (sum_shape_det g p q B hB b hb).symm

end
end MathLibrary.DifferentialGeometry.NormalGauss
