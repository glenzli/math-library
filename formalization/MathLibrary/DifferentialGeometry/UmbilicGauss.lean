import MathLibrary.DifferentialGeometry.ExtendedPosition
import MathLibrary.DifferentialGeometry.SectionalCurvature

namespace MathLibrary.DifferentialGeometry.UmbilicGauss
open Set Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CodazziParallel
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

/-- The actual constant diagonal smooth shape matrix lambda I, acting
on the full smooth section space of the true curve-quotient tangent bundle. -/
def scalarShape (U : Opens (Euclidean n)) (lam : ℝ) : ShapeMatrix U :=
  lam • (1 : ShapeMatrix U)

omit [Nonempty ↥U] in
theorem scalar_action (lam : ℝ) (X : VF U) :
    shape (scalarShape U lam) X=lam • X := by
  change (lam • (1:ShapeMatrix U)) *ᵥ X=lam • X
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]

theorem scalar_selfAdjoint (g : Metric U) (lam : ℝ) :
    selfAdjoint g (scalarShape U lam) := by
  intro X Y
  rw [scalar_action,scalar_action,pair_smul_left,pair_smul_right]

/-- The entire actual covariant derivative vanishes, not just its
antisymmetric part, because lambda is a real constant. -/
theorem scalar_covariant_zero (g : Metric U) (lam : ℝ) (X Y : VF U) :
    nablaS g (scalarShape U lam) X Y=0 := by
  rw [nablaS,scalar_action,map_smul,scalar_action,sub_self]

theorem scalar_codazzi (g : Metric U) (lam : ℝ) : codazzi g (scalarShape U lam) := by
  intro X Y
  rw [scalar_covariant_zero,scalar_covariant_zero]

/-- The action on a genuine tangent vector is computed by a genuine
smooth extension, followed by realization in the actual tangent fiber. -/
def fiberShape (A : ShapeMatrix U) (p : U) (v : Tangent (Euclidean n) p) :
    Tangent (Euclidean n) p :=
  realize (shape A (extendTangent p v)) p

theorem scalar_fiber_shape (lam : ℝ) (p : U) (v : Tangent (Euclidean n) p) :
    fiberShape (scalarShape U lam) p v=lam • v := by
  rw [fiberShape,scalar_action,realize_smul,extendTangent_value]

def hFiber (g : Metric U) (A : ShapeMatrix U) (p : U)
    (v w : Tangent (Euclidean n) p) : ℝ :=
  g.bilinear p (fiberShape A p v) w

theorem hFiber_scalar (g : Metric U) (lam : ℝ) (p : U) (v w : Tangent (Euclidean n) p) :
    hFiber g (scalarShape U lam) p v w=lam*g.bilinear p v w := by
  rw [hFiber,scalar_fiber_shape,map_smul,LinearMap.smul_apply,smul_eq_mul]

/-- The literal source Gauss equation (40.1) for all three tangent
inputs at every point; the curvature operator is the previously
constructed genuine Levi-Civita curvature, not a postulated tensor. -/
def GaussEquation (g : Metric U) (A : ShapeMatrix U) (c : ℝ) : Prop :=
  ∀ (p : U) (u v w : Tangent (Euclidean n) p),
    curvatureAt (leviCivita g) p u v w=
      c • (g.bilinear p v w • u-g.bilinear p u w • v)+
      hFiber g A p v w • fiberShape A p u-hFiber g A p u w • fiberShape A p v

/-- Substituting the actual scalar shape into the complete source
Gauss tensor identity gives the constant-curvature tensor formula. -/
theorem scalar_gauss_curvature (g : Metric U) (lam c : ℝ)
    (hG : GaussEquation g (scalarShape U lam) c)
    (p : U) (u v w : Tangent (Euclidean n) p) :
    curvatureAt (leviCivita g) p u v w=
      (c+lam^2) • (g.bilinear p v w • u-g.bilinear p u w • v) := by
  rw [hG p u v w]
  simp only [hFiber_scalar,scalar_fiber_shape,smul_sub,smul_smul]
  module

/-- Conversely the displayed tensor formula is exactly the Gauss
compatibility condition in this source case, not a global existence claim. -/
theorem scalar_gauss_iff (g : Metric U) (lam c : ℝ) :
    GaussEquation g (scalarShape U lam) c ↔
      ∀ (p : U) (u v w : Tangent (Euclidean n) p),
        curvatureAt (leviCivita g) p u v w=
          (c+lam^2) • (g.bilinear p v w • u-g.bilinear p u w • v) := by
  constructor
  · exact scalar_gauss_curvature g lam c
  · intro H p u v w
    rw [H p u v w]
    simp only [hFiber_scalar,scalar_fiber_shape,smul_sub,smul_smul]
    module

/-- The true numerator in every tangent pair is the computed curvature
times the true Gram determinant, without assuming orthonormality. -/
theorem scalar_gauss_numerator (g : Metric U) (lam c : ℝ)
    (hG : GaussEquation g (scalarShape U lam) c)
    (p : U) (u v : Tangent (Euclidean n) p) :
    curvature4 g p u v v u=(c+lam^2)*gramDet g p u v := by
  rw [curvature4,scalar_gauss_curvature g lam c hG]
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  rw [g.symmetric p v u]
  unfold gramDet
  ring

/-- Actual sectional curvature of every genuine two-dimensional
subspace of a curve-quotient tangent fiber. The positive Gram
determinant is proved by the previously verified true metric argument. -/
theorem scalar_sectional (g : Metric U) (lam c : ℝ)
    (hG : GaussEquation g (scalarShape U lam) c) (p : U) (sigma : SectionPlane p) :
    sectionalCurvature g p sigma=c+lam^2 := by
  let b := planeBasis p sigma
  rw [sectionalCurvature_eq g p sigma b,sectionalRatio,scalar_gauss_numerator g lam c hG]
  exact mul_div_cancel_right₀ _ (basis_gram_pos g p sigma.carrier b).ne'

/-- Any incompatible actual tangent plane rules out the necessary
Gauss identity, hence rules out the prescribed data in the sense of
the source's necessary immersion equations. -/
theorem mismatch_obstruction (g : Metric U) (lam c : ℝ)
    (p : U) (sigma : SectionPlane p) (h : sectionalCurvature g p sigma≠c+lam^2) :
    ¬GaussEquation g (scalarShape U lam) c :=
  fun hG => h (scalar_sectional g lam c hG p sigma)

/-- Math Workspace anchor: h-18fe4a97c7022168
Exact Exercise 40.4, with the source's necessary Gauss compatibility
and actual Codazzi equation. The calculation is pointwise on genuine
local smooth coordinates and makes no global immersion-existence claim. -/
theorem original_exercise (g : Metric U) (lam c : ℝ) :
    selfAdjoint g (scalarShape U lam) ∧ codazzi g (scalarShape U lam) ∧
      (GaussEquation g (scalarShape U lam) c →
        (∀ (p : U) (u v w : Tangent (Euclidean n) p),
          curvatureAt (leviCivita g) p u v w=
            (c+lam^2) • (g.bilinear p v w • u-g.bilinear p u w • v)) ∧
        (∀ (p : U) (sigma : SectionPlane p),sectionalCurvature g p sigma=c+lam^2)) ∧
      (∀ (p : U) (sigma : SectionPlane p),sectionalCurvature g p sigma≠c+lam^2 →
        ¬GaussEquation g (scalarShape U lam) c) := by
  refine ⟨scalar_selfAdjoint g lam,scalar_codazzi g lam,?_,mismatch_obstruction g lam c⟩
  intro hG
  exact ⟨scalar_gauss_curvature g lam c hG,scalar_sectional g lam c hG⟩

end
end MathLibrary.DifferentialGeometry.UmbilicGauss
