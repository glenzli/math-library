import MathLibrary.GeometricMeasureTheory.SmoothArea.SmoothInjectiveAreaFormula
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The parametrization with a rotating horizontal ruling and height equal
to its angular parameter.

Math Workspace anchor: h-a971626f198e99a6
-/
noncomputable def rotatingSurface (x : 𝔼[2]) : 𝔼[3] :=
  WithLp.toLp 2 ![x 0 * Real.cos (x 1), x 0 * Real.sin (x 1), x 1]

/-- The closed parameter rectangle, including both edges in each coordinate.

Math Workspace anchor: h-a971626f198e99a6
-/
def rotatingSurfaceDomain : Set 𝔼[2] :=
  (fun x : 𝔼[2] => (x 0, x 1)) ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc 0 Real.pi)

/-- The height recovers the angle, and projection onto the horizontal unit
vector at that angle recovers the signed horizontal parameter.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_recover (x : 𝔼[2]) :
    rotatingSurface x 2 = x 1 ∧
    rotatingSurface x 0 * Real.cos (rotatingSurface x 2) +
      rotatingSurface x 1 * Real.sin (rotatingSurface x 2) = x 0 := by
  refine ⟨rfl, ?_⟩
  change (x 0 * Real.cos (x 1)) * Real.cos (x 1) +
    (x 0 * Real.sin (x 1)) * Real.sin (x 1) = x 0
  calc
    _ = x 0 * (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The parametrization is injective on the plane, in particular on the
closed parameter rectangle.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_injective : Function.Injective rotatingSurface := by
  intro x y h
  obtain ⟨hxv, hxu⟩ := rotatingSurface_recover x
  have hy := rotatingSurface_recover y
  rw [h] at hxv hxu
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · exact hxu.symm.trans hy.2
  · exact hxv.symm.trans hy.1

theorem rotatingSurface_contDiff : ContDiff ℝ 1 rotatingSurface := by
  have h0 : ContDiff ℝ 1 (fun x : 𝔼[2] => x 0) := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ 1 (fun x : 𝔼[2] => x 1) := contDiff_piLp_apply 2
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun x : 𝔼[2] => x 0 * Real.cos (x 1))
    exact h0.mul (Real.contDiff_cos.comp h1)
  · change ContDiff ℝ 1 (fun x : 𝔼[2] => x 0 * Real.sin (x 1))
    exact h0.mul (Real.contDiff_sin.comp h1)
  · change ContDiff ℝ 1 (fun x : 𝔼[2] => x 1)
    exact h1

/-- The matrix of the two differential columns in the standard Euclidean
orthonormal coordinates.

Math Workspace anchor: h-a971626f198e99a6
-/
noncomputable def rotatingSurfaceDerivativeMatrix (x : 𝔼[2]) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![Real.cos (x 1), -(x 0 * Real.sin (x 1));
    Real.sin (x 1), x 0 * Real.cos (x 1);
    0, 1]

private noncomputable def differential (x : 𝔼[2]) : 𝔼[2] →L[ℝ] 𝔼[3] :=
  (Matrix.toLpLin 2 2 (rotatingSurfaceDerivativeMatrix x)).toContinuousLinearMap

private theorem differential_apply (x h : 𝔼[2]) :
    differential x h = WithLp.toLp 2
      ![Real.cos (x 1) * h 0 - (x 0 * Real.sin (x 1)) * h 1,
        Real.sin (x 1) * h 0 + (x 0 * Real.cos (x 1)) * h 1, h 1] := by
  change Matrix.toLpLin 2 2 (rotatingSurfaceDerivativeMatrix x) h = _
  rw [Matrix.toLpLin_apply]
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;> simp [rotatingSurfaceDerivativeMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, sub_eq_add_neg]

private theorem rotatingSurface_hasStrictFDerivAt (x : 𝔼[2]) :
    HasStrictFDerivAt rotatingSurface (differential x) x := by
  have hu := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2)
  have hv := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2)
  apply (hasStrictFDerivAt_piLp 2).2
  intro i
  fin_cases i
  · have hcos := (Real.hasStrictDerivAt_cos (x 1)).comp_hasStrictFDerivAt x hv
    convert hu.mul hcos using 1
    apply ContinuousLinearMap.ext
    intro w
    simp [differential_apply, smul_eq_mul, sub_eq_add_neg]
    ring
  · have hsin := (Real.hasStrictDerivAt_sin (x 1)).comp_hasStrictFDerivAt x hv
    convert hu.mul hsin using 1
    apply ContinuousLinearMap.ext
    intro w
    simp [differential_apply, smul_eq_mul]
    ring
  · convert hv using 1
    apply ContinuousLinearMap.ext
    intro w
    simp [differential_apply]

/-- This matrix represents the actual Fréchet derivative.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_fderiv_matrix (x : 𝔼[2]) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ rotatingSurface x).toLinearMap =
      rotatingSurfaceDerivativeMatrix x := by
  rw [(rotatingSurface_hasStrictFDerivAt x).hasFDerivAt.fderiv]
  change LinearMap.toMatrix _ _ (Matrix.toLpLin 2 2 (rotatingSurfaceDerivativeMatrix x)) = _
  rw [Matrix.toLpLin_eq_toLin]
  exact LinearMap.toMatrix_toLin _ _ _

/-- Evaluating the actual differential on the two standard basis vectors
gives the two stated tangent vectors.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_derivative_columns (x : 𝔼[2]) :
    fderiv ℝ rotatingSurface x (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      WithLp.toLp 2 ![Real.cos (x 1), Real.sin (x 1), 0] ∧
    fderiv ℝ rotatingSurface x (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      WithLp.toLp 2 ![-(x 0 * Real.sin (x 1)), x 0 * Real.cos (x 1), 1] := by
  rw [(rotatingSurface_hasStrictFDerivAt x).hasFDerivAt.fderiv]
  constructor <;> simp [EuclideanSpace.basisFun_apply, differential_apply]

/-- The actual derivative matrix has diagonal Gram matrix with the two
indicated squared lengths.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_gram (x : 𝔼[2]) :
    (rotatingSurfaceDerivativeMatrix x).transpose * rotatingSurfaceDerivativeMatrix x =
      !![1, 0; 0, 1 + x 0 ^ 2] := by
  have hTrig := Real.sin_sq_add_cos_sq (x 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotatingSurfaceDerivativeMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ]
  · nlinarith only [hTrig]
  · ring
  · ring
  · linear_combination (x 0 ^ 2) * hTrig

/-- These are Euclidean lengths and the Euclidean inner product of the two
actual tangent vectors.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_column_lengths_inner (x : 𝔼[2]) :
    let v := fderiv ℝ rotatingSurface x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    let w := fderiv ℝ rotatingSurface x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    ‖v‖ ^ 2 = 1 ∧ ‖w‖ ^ 2 = 1 + x 0 ^ 2 ∧ ⟪v, w⟫_ℝ = 0 := by
  dsimp only
  let v : Fin 3 → ℝ := ![Real.cos (x 1), Real.sin (x 1), 0]
  let w : Fin 3 → ℝ := ![-(x 0 * Real.sin (x 1)), x 0 * Real.cos (x 1), 1]
  have hInner (a b : Fin 3 → ℝ) :
      ⟪(WithLp.toLp 2 a : 𝔼[3]), WithLp.toLp 2 b⟫_ℝ = ∑ i, b i * a i := rfl
  rw [(rotatingSurface_derivative_columns x).1, (rotatingSurface_derivative_columns x).2]
  change ‖(WithLp.toLp 2 v : 𝔼[3])‖ ^ 2 = 1 ∧
    ‖(WithLp.toLp 2 w : 𝔼[3])‖ ^ 2 = 1 + x 0 ^ 2 ∧
    ⟪(WithLp.toLp 2 v : 𝔼[3]), WithLp.toLp 2 w⟫_ℝ = 0
  rw [← real_inner_self_eq_norm_sq (WithLp.toLp 2 v : 𝔼[3]),
    ← real_inner_self_eq_norm_sq (WithLp.toLp 2 w : 𝔼[3]), hInner v v, hInner w w, hInner v w]
  have hTrig := Real.sin_sq_add_cos_sq (x 1)
  simp [v, w, Fin.sum_univ_succ]
  refine ⟨by nlinarith only [hTrig], ?_, by ring⟩
  linear_combination (x 0 ^ 2) * hTrig

/-- The two-dimensional Gram Jacobian is the square root of the exact
positive determinant.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_jacobian (x : 𝔼[2]) :
    rectangular_gram_jacobian (fderiv ℝ rotatingSurface x) = Real.sqrt (1 + x 0 ^ 2) := by
  simp only [rectangular_gram_jacobian]
  rw [rotatingSurface_fderiv_matrix, rotatingSurface_gram, Matrix.det_fin_two]
  simp

/-- The actual differential has full column rank everywhere.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_fderiv_injective (x : 𝔼[2]) :
    Function.Injective (fderiv ℝ rotatingSurface x) := by
  apply (rectangular_gram_jacobian_pos_iff _).1
  rw [rotatingSurface_jacobian]
  positivity

end MathLibrary.GeometricMeasureTheory
