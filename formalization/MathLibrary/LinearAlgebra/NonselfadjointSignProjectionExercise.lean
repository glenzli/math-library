import MathLibrary.LinearAlgebra.MatrixSignPolynomial
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- The upper triangular matrix has actual sign equal to itself. Its positive
spectral projection is idempotent, with explicitly determined range and kernel,
and is not self-adjoint.
Math Workspace anchor: h-b4240cf04d2ac995 -/
theorem nonselfadjoint_sign_projection_exercise :
    let A : M := !![1, 2; 0, -1]
    let P : M := !![1, 1; 0, 0]
    let e : Fin 2 → ℂ := ![1, 0]
    let f : Fin 2 → ℂ := ![1, -1]
    (∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z ↔ z = 1 ∨ z = -1) ∧
      A ^ 2 = 1 ∧ MatrixSignMinpolyResidues A X ∧
      ∃ hA : ∀ z, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0,
        matrix_sign A hA = A ∧ matrix_sign_positive_projection A hA = P ∧
        P * P = P ∧ LinearMap.range P.mulVecLin = Submodule.span ℂ {e} ∧
        LinearMap.ker P.mulVecLin = Submodule.span ℂ {f} ∧
        ¬ IsSelfAdjoint P ∧ ¬ IsStarNormal A ∧ ¬ IsStarNormal P := by
  intro A P e f
  let q : ℂ[X] := (X - C 1) * (X - C (-1))
  have hSquare : A ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hCharpoly : A.charpoly = q := by
    rw [Matrix.charpoly_fin_two]
    norm_num [A, q, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  have hEig (z : ℂ) : Module.End.HasEigenvalue A.mulVecLin z ↔ z = 1 ∨ z = -1 := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    change A.toLin'.charpoly.IsRoot z ↔ _
    rw [Matrix.charpoly_toLin', hCharpoly]
    simp only [q, Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  have hAxis (z : ℂ) (hz : Module.End.HasEigenvalue A.mulVecLin z) : z.re ≠ 0 := by
    rcases (hEig z).mp hz with rfl | rfl <;> norm_num
  have hAnn : aeval A q = 0 := by
    simp only [q, map_mul, map_sub, aeval_X, map_neg, map_one, sub_neg_eq_add, map_add]
    calc
      _ = A ^ 2 - 1 := by noncomm_ring
      _ = 0 := by rw [hSquare, sub_self]
  have hMinpoly := minpoly.dvd ℂ A hAnn
  have hQ : q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hResidues : MatrixSignMinpolyResidues A X := by
    classical
    intro z hz
    have hRoot : q.IsRoot z := hz.dvd hMinpoly
    have hValues : z = 1 ∨ z = -1 := by
      simpa only [q, Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
        sub_eq_zero] using hRoot
    have hMultiplicity : q.rootMultiplicity z = 1 := by
      change rootMultiplicity z ((X - C 1) * (X - C (-1))) = 1
      rw [rootMultiplicity_mul hQ, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
      rcases hValues with rfl | rfl <;> norm_num
    have hLe := rootMultiplicity_le_rootMultiplicity_of_dvd hQ hMinpoly z
    rw [hMultiplicity] at hLe
    have hFactor := pow_dvd_pow (X - C z) hLe
    have hValue : matrix_sign_polynomial_value z = z := by
      rcases hValues with rfl | rfl <;> norm_num [matrix_sign_polynomial_value]
    simpa only [matrix_sign_minpoly_factor, hValue, pow_one] using hFactor
  have hSign : matrix_sign A hAxis = A := by
    simpa only [aeval_X] using (matrix_sign_aeval_eq_of_minpoly_residues A hAxis hResidues).symm
  have hProjection : matrix_sign_positive_projection A hAxis = P := by
    rw [matrix_sign_positive_projection, hSign]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, P, Matrix.one_apply]
  have hIdempotent : P * P = P := by
    simpa only [hProjection] using (matrix_sign_projection_identities A hAxis).1
  have hAction (x : Fin 2 → ℂ) : P.mulVecLin x = ![x 0 + x 1, 0] := by
    funext i
    fin_cases i <;>
      simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hRange : LinearMap.range P.mulVecLin = Submodule.span ℂ {e} := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y 0 + y 1, ?_⟩
      rw [hAction]
      funext i
      fin_cases i <;> simp [e]
    · rintro ⟨c, rfl⟩
      refine ⟨c • e, ?_⟩
      rw [hAction]
      funext i
      fin_cases i <;> simp [e]
  have hKer : LinearMap.ker P.mulVecLin = Submodule.span ℂ {f} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton, hAction]
    constructor
    · intro hx
      have hAdd : x 0 + x 1 = 0 := congrFun hx 0
      have hSecond : x 1 = -x 0 := eq_neg_of_add_eq_zero_right hAdd
      refine ⟨x 0, ?_⟩
      funext i
      fin_cases i <;> simp [f, hSecond]
    · rintro ⟨c, rfl⟩
      funext i
      fin_cases i <;> simp [f]
  have hNotSelfAdjoint : ¬ IsSelfAdjoint P := by
    intro h
    have hEntry := congrArg (fun B : M => B 1 0) (show star P = P from h)
    norm_num [P, Matrix.star_apply] at hEntry
  have hNotNormal : ¬ IsStarNormal A := by
    intro h
    have hEntry := congrArg (fun B : M => B 0 0) h.star_comm_self.eq
    norm_num [A, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two] at hEntry
  have hProjectionNotNormal : ¬ IsStarNormal P := by
    intro h
    have hEntry := congrArg (fun B : M => B 0 0) h.star_comm_self.eq
    norm_num [P, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two] at hEntry
  exact ⟨hEig, hSquare, hResidues, hAxis, hSign, hProjection, hIdempotent, hRange, hKer,
    hNotSelfAdjoint, hNotNormal, hProjectionNotNormal⟩

end MathLibrary.LinearAlgebra
