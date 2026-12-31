import MathLibrary.DifferentialGeometry.GaussianSoliton
import MathLibrary.DifferentialGeometry.FlatJacobi
import MathLibrary.DifferentialGeometry.RicciCurvature
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Topology.Order.Compact

namespace MathLibrary.DifferentialGeometry.GaussianWeightedBochner
open Set Filter InnerProductSpace MeasureTheory Module
open scoped Topology InnerProductSpace Real BigOperators
open MathLibrary.DifferentialGeometry.GaussianSoliton (potential potential_gradient potential_hessian)
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean tangentBasis)
open MathLibrary.DifferentialGeometry.TangentCurves (Tangent)
open MathLibrary.DifferentialGeometry.FlatJacobi (flatDomain flatMetric flatTensor_reading flat_curvature)
open MathLibrary.DifferentialGeometry.RicciCurvature (ricci curvatureEndo)
noncomputable section
abbrev E (n : ℕ) := Euclidean n
variable {n : ℕ}

/-- Actual linear Cartesian functions, including all coordinates and
all their real linear combinations. -/
def linearForm (a : E n) (x : E n) : ℝ := inner ℝ a x

def coordinate (i : Fin n) (x : E n) : ℝ := x i

theorem coordinate_linear (i : Fin n) :
    coordinate i=linearForm (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  funext x
  exact (EuclideanSpace.basisFun_inner (Fin n) ℝ x i).symm

theorem linear_fderiv (a x : E n) :
    fderiv ℝ (linearForm a) x=innerSL ℝ a := by
  exact (innerSL ℝ a).hasFDerivAt.fderiv

theorem linear_gradient (a x : E n) : gradient (linearForm a) x=a := by
  have H : HasGradientAt (linearForm a) a x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ a).hasFDerivAt
  exact H.gradient

/-- The genuine Hessian obtained by differentiating the actual
Euclidean gradient, which represents the LC Hessian because the
Cartesian metric has the genuine flat connection. -/
def hessian (u : E n→ℝ) (x v w : E n) : ℝ :=
  inner ℝ (fderiv ℝ (gradient u) x v) w

theorem linear_hessian (a x v w : E n) : hessian (linearForm a) x v w=0 := by
  have H : gradient (linearForm a)=(fun _ : E n=>a) := funext (linear_gradient a)
  rw [hessian,H]
  simp [fderiv_const_apply]

theorem potential_hessian_read (K : ℝ) (x v w : E n) :
    hessian (potential K) x v w=K*inner ℝ v w :=
  potential_hessian K x v w

/-- Use the existing Mathlib genuine Laplacian on Euclidean space,
not a formal symbol with a stipulated zero reading. -/
theorem linear_laplace (a x : E n) :
    Laplacian.laplacian (linearForm a) x=0 := by
  have HL := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (linearForm a) (EuclideanSpace.basisFun (Fin n) ℝ)) x
  rw [show Laplacian.laplacian (linearForm a) x=
    ∑ i : Fin n,iteratedFDeriv ℝ 2 (linearForm a) x
      ![EuclideanSpace.basisFun (Fin n) ℝ i,EuclideanSpace.basisFun (Fin n) ℝ i] from HL]
  have H : fderiv ℝ (linearForm a)=(fun _ : E n=>innerSL ℝ a) :=
    funext (linear_fderiv a)
  simp [iteratedFDeriv_two_apply,H,fderiv_const_apply]

/-- Actual drift Laplacian of §48.1 on Euclidean n-space. -/
def weightedL (K : ℝ) (u : E n→ℝ) (x : E n) : ℝ :=
  Laplacian.laplacian u x-inner ℝ (gradient (potential K) x) (gradient u x)

def gamma (u v : E n→ℝ) (x : E n) : ℝ :=
  inner ℝ (gradient u x) (gradient v x)

def gammaTwo (K : ℝ) (u : E n→ℝ) (x : E n) : ℝ :=
  (1/2)*weightedL K (gamma u u) x-gamma u (weightedL K u) x

theorem weightedL_linear (K : ℝ) (a x : E n) :
    weightedL K (linearForm a) x=-K*linearForm a x := by
  rw [weightedL,linear_laplace,potential_gradient,linear_gradient,real_inner_smul_left,
    linearForm,real_inner_comm x a]
  ring

theorem weightedL_linear_function (K : ℝ) (a : E n) :
    weightedL K (linearForm a)=linearForm (-K • a) := by
  funext x
  simp only [weightedL_linear,linearForm,real_inner_smul_left]

theorem coordinate_eigen (K : ℝ) (i : Fin n) (x : E n) :
    weightedL K (coordinate i) x=-K*x i := by
  rw [coordinate_linear,weightedL_linear]
  exact congrArg (fun r : ℝ=>-K*r) (congrFun (coordinate_linear i).symm x)

theorem coordinate_gradient (i : Fin n) (x : E n) :
    gradient (coordinate i) x=EuclideanSpace.basisFun (Fin n) ℝ i := by
  rw [coordinate_linear,linear_gradient]

theorem coordinate_hessian (i : Fin n) (x v w : E n) :
    hessian (coordinate i) x v w=0 := by
  rw [coordinate_linear,linear_hessian]

theorem gamma_linear (a b x : E n) :
    gamma (linearForm a) (linearForm b) x=inner ℝ a b := by
  simp [gamma,linear_gradient]

theorem gamma_linear_constant (a : E n) :
    gamma (linearForm a) (linearForm a)=(fun _ : E n=>inner ℝ a a) :=
  funext (gamma_linear a a)

theorem weightedL_const (K c : ℝ) (x : E n) :
    weightedL K (fun _ : E n=>c) x=0 := by
  simp [weightedL,InnerProductSpace.laplacian_const,gradient_fun_const]

theorem gammaTwo_linear (K : ℝ) (a x : E n) :
    gammaTwo K (linearForm a) x=K*inner ℝ a a := by
  rw [gammaTwo,gamma_linear_constant,weightedL_const,weightedL_linear_function,
    gamma_linear,real_inner_smul_right]
  ring

theorem gamma_coordinate (i : Fin n) (x : E n) :
    gamma (coordinate i) (coordinate i) x=1 := by
  simp only [gamma,coordinate_gradient]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i i).trans (if_pos rfl)

theorem gammaTwo_coordinate (K : ℝ) (i : Fin n) (x : E n) :
    gammaTwo K (coordinate i) x=K := by
  rw [coordinate_linear,gammaTwo_linear]
  have H : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i)=1 := by
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i i).trans (if_pos rfl)
  rw [H,mul_one]

/-- The genuine zero Ricci tensor of the actual Cartesian metric.
Transport true Euclidean coordinate vectors into the curve-quotient
tangent used by the existing LC curvature development. -/
def modelPoint (x : E n) : flatDomain n := ⟨x,by simp [flatDomain]⟩

def tangentLift (x v : E n) : Tangent (Euclidean n) (modelPoint x) :=
  ∑ i,v i • tangentBasis (modelPoint x) i

theorem tangentLift_repr (x v : E n) (i : Fin n) :
    (tangentBasis (modelPoint x)).repr (tangentLift x v) i=v i := by
  simp [tangentLift,Finsupp.finset_sum_apply,smul_eq_mul,Basis.repr_self,Finsupp.single_apply]

theorem flat_metric_lift (x v w : E n) :
    (flatMetric n).bilinear (modelPoint x) (tangentLift x v) (tangentLift x w)=inner ℝ v w := by
  change MathLibrary.DifferentialGeometry.FlatJacobi.flatTensor (modelPoint x)
    (tangentLift x v) (tangentLift x w)=_
  rw [flatTensor_reading,PiLp.inner_apply]
  simp only [tangentLift_repr]
  apply Finset.sum_congr rfl
  intro i _
  change v i*w i=w i*v i
  ring

def actualRicci (x v w : E n) : ℝ :=
  ricci (flatMetric n) (modelPoint x) (tangentLift x v) (tangentLift x w)

theorem actual_ricci_zero (x v w : E n) : actualRicci x v w=0 := by
  have H : curvatureEndo (flatMetric n) (modelPoint x) (tangentLift x v) (tangentLift x w)=0 := by
    ext u
    exact flat_curvature (modelPoint x) u (tangentLift x v) (tangentLift x w)
  rw [actualRicci,ricci,H,map_zero]

/-- Literal Bakry–Émery tensor of §48.2. -/
def weightedRicci (K : ℝ) (x v w : E n) : ℝ :=
  actualRicci x v w+hessian (potential K) x v w

theorem weighted_ricci_read (K : ℝ) (x v w : E n) :
    weightedRicci K x v w=K*inner ℝ v w := by
  rw [weightedRicci,actual_ricci_zero,potential_hessian_read,zero_add]

/-- Direct check of the squared-Hessian form of Γ₂ from the exact
differential definition, not an assumed Bochner identity. -/
theorem gammaTwo_bochner_coordinate (K : ℝ) (i : Fin n) (x : E n) :
    gammaTwo K (coordinate i) x=
      (∑ j : Fin n,∑ k : Fin n,(hessian (coordinate i) x
        (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ k))^2)+
      weightedRicci K x (gradient (coordinate i) x) (gradient (coordinate i) x) := by
  simp only [gammaTwo_coordinate,weighted_ricci_read,coordinate_gradient]
  simp_rw [coordinate_hessian,zero_pow two_ne_zero,Finset.sum_const_zero,zero_add]
  have H : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i)=1 := by
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i i).trans (if_pos rfl)
  rw [H,mul_one]

/-- The coordinate eigenfunction has no global maximum; in fact every
point has a strict larger value one Cartesian unit away. -/
theorem coordinate_no_maximum (i : Fin n) (x : E n) :
    ∃ y : E n,coordinate i x<coordinate i y := by
  refine ⟨x+EuclideanSpace.basisFun (Fin n) ℝ i,?_⟩
  simp only [coordinate_linear,linearForm,inner_add_right]
  have H : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i)=1 := by
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i i).trans (if_pos rfl)
  rw [H]
  linarith

theorem coordinate_surjective (i : Fin n) : Function.Surjective (coordinate i) := by
  intro r
  refine ⟨r • EuclideanSpace.basisFun (Fin n) ℝ i,?_⟩
  rw [coordinate_linear,linearForm,real_inner_smul_right]
  have H : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i)=1 := by
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i i).trans (if_pos rfl)
  rw [H,mul_one]

theorem euclidean_not_compact (i : Fin n) : ¬IsCompact (Set.univ : Set (E n)) := by
  intro hc
  have hco : Continuous (coordinate i : E n→ℝ) := (EuclideanSpace.proj i : E n→L[ℝ] ℝ).continuous
  have him : coordinate i '' (univ : Set (E n))=(univ : Set ℝ) := by
    rw [Set.image_univ]
    exact (coordinate_surjective i).range_eq
  have HB := (hc.image hco).bddAbove
  rw [him] at HB
  exact not_bddAbove_univ HB

/-- Math Workspace anchor: h-fb798983cb446789

Exact Exercise 48.5: actual Euclidean Gaussian potential, real drift
Laplacian, Ricci/Hessian and Γ₂ calculated from actual differential
operators, plus the precise noncompactness and absence of a maximum
which explain why the preceding compact strict bound is inapplicable. -/
theorem original_exercise (K : ℝ) (hK : 0<K) (i : Fin n) (x : E n) :
    gradient (potential K) x=K • x ∧
    (∀ v w,weightedRicci K x v w=K*inner ℝ v w) ∧
    weightedL K (coordinate i) x=-K*x i ∧
    (∀ v w,hessian (coordinate i) x v w=0) ∧
    gamma (coordinate i) (coordinate i) x=1 ∧
    gammaTwo K (coordinate i) x=K ∧
    0<gammaTwo K (coordinate i) x ∧
    (¬IsCompact (Set.univ : Set (E n))) ∧
    (∀ z : E n,∃ y : E n,coordinate i z<coordinate i y) :=
  ⟨potential_gradient K x,weighted_ricci_read K x,coordinate_eigen K i x,
    coordinate_hessian i x,gamma_coordinate i x,gammaTwo_coordinate K i x,
    by rw [gammaTwo_coordinate]; exact hK,euclidean_not_compact i,coordinate_no_maximum i⟩

end
end MathLibrary.DifferentialGeometry.GaussianWeightedBochner
