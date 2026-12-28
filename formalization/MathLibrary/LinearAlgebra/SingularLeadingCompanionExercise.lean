import MathLibrary.LinearAlgebra.MatrixPolynomialInfinityGrade
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R]

/-- Math Workspace anchor: h-21720702e53bf91d
Coefficients of the specified grade-two diagonal polynomial. -/
def singular_leading_exercise_coefficients : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![Matrix.diagonal ![-1, 2], Matrix.diagonal ![0, 1], Matrix.diagonal ![1, 0]]

private theorem singular_coefficients_polynomial :
    companionPolynomialCoefficients (singular_leading_exercise_coefficients (R := R)) =
      singular_leading_exercise_coefficients := by
  funext k
  apply Matrix.ext
  intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [companionPolynomialCoefficients, singular_leading_exercise_coefficients, Matrix.diagonal_apply,
      show Polynomial.C (2 : R) = 2 from Polynomial.C_eq_natCast 2]

private theorem singular_polynomial_value (z : R) :
    companionMatrixPolynomialValue singular_leading_exercise_coefficients z =
      Matrix.diagonal ![z ^ 2 - 1, z + 2] := by
  have h₂ : singular_leading_exercise_coefficients (R := R) 2 = Matrix.diagonal ![1, 0] := rfl
  rw [companionMatrixPolynomialValue, Fin.sum_univ_three, h₂]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [singular_leading_exercise_coefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, sub_eq_add_neg, add_comm]

/-- Math Workspace anchor: h-b809f6c07c585157
The four by four pencil has the two block rows written in the solution. -/
theorem singular_leading_exercise_pencil_action (z : R) (u : Fin 2 → Fin 2 → R) :
    companionPencilAction singular_leading_exercise_coefficients z u 0 = z • u 0 - u 1 ∧
    companionPencilAction singular_leading_exercise_coefficients z u 1 =
      (Matrix.diagonal ![-1, 2]).mulVec (u 0) + (Matrix.diagonal ![z, 1]).mulVec (u 1) := by
  refine ⟨rfl, ?_⟩
  change (∑ j : Fin 1, (singular_leading_exercise_coefficients j.castSucc.castSucc).mulVec
      (u j.castSucc)) + Matrix.mulVec (singular_leading_exercise_coefficients (Fin.last 1).castSucc +
      z • singular_leading_exercise_coefficients (Fin.last 2)) (u (Fin.last 1)) = _
  have h₀ : singular_leading_exercise_coefficients (R := R) 0 = Matrix.diagonal ![-1, 2] := rfl
  have h₁ : singular_leading_exercise_coefficients (R := R) 1 = Matrix.diagonal ![0, 1] := rfl
  have h₂ : singular_leading_exercise_coefficients (R := R) 2 = Matrix.diagonal ![1, 0] := rfl
  have hx : Matrix.diagonal (![0, 1] : Fin 2 → R) + z • Matrix.diagonal ![1, 0] =
      Matrix.diagonal ![z, 1] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  simp [h₀, h₁, h₂, hx, show (Fin.last 1 : Fin 2) = 1 from rfl,
    show (Fin.last 2 : Fin 3) = 2 from rfl]

/-- Math Workspace anchor: h-b809f6c07c585157
The determinant is exactly the product of the two scalar diagonal polynomials. -/
theorem singular_leading_exercise_determinant :
    (companionPencilMatrix (companionPolynomialCoefficients (singular_leading_exercise_coefficients (R := R))) X).det =
      (X ^ 2 - 1) * (X + C 2) := by
  rw [companionPencil_equal_determinant_polynomials, singular_coefficients_polynomial,
    singular_polynomial_value, Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

private theorem singular_leading_exercise_factored :
    (companionPencilMatrix (companionPolynomialCoefficients
      (singular_leading_exercise_coefficients (R := ℂ))) X).det =
      (X - C 1) * (X - C (-1)) * (X - C (-2)) := by
  rw [singular_leading_exercise_determinant]
  simp only [map_one, map_neg]
  ring

/-- Math Workspace anchor: h-21720702e53bf91d
The actual finite determinant vanishes exactly at the three displayed complex numbers. -/
theorem singular_leading_exercise_finite_roots (z : ℂ) :
    (companionPencilMatrix (companionPolynomialCoefficients
      (singular_leading_exercise_coefficients (R := ℂ))) X).det.eval z = 0 ↔
      z = 1 ∨ z = -1 ∨ z = -2 := by
  rw [singular_leading_exercise_factored]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero, or_assoc]

/-- Math Workspace anchor: h-21720702e53bf91d
All three finite roots have algebraic multiplicity one. -/
theorem singular_leading_exercise_simple_roots :
    let D := (companionPencilMatrix (companionPolynomialCoefficients
      (singular_leading_exercise_coefficients (R := ℂ))) X).det
    D.rootMultiplicity 1 = 1 ∧ D.rootMultiplicity (-1) = 1 ∧ D.rootMultiplicity (-2) = 1 := by
  classical
  dsimp only
  rw [singular_leading_exercise_factored]
  have h₁ : (X - C (1 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have h₂ : (X - C (-1 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have h₃ : (X - C (-2 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  simp only [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h₁ h₂) h₃),
    Polynomial.rootMultiplicity_mul (mul_ne_zero h₁ h₂), Polynomial.rootMultiplicity_X_sub_C]
  norm_num

/-- Math Workspace anchor: h-21720702e53bf91d
The leading coefficient is singular, while the pencils act on a four-dimensional space. -/
theorem singular_leading_exercise_singular_coefficient :
    ¬ IsUnit (singular_leading_exercise_coefficients (R := ℂ) 2) ∧
      Fintype.card (Fin 2 × Fin 2) = 4 := by
  constructor
  · intro h
    have hn := ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
    apply hn
    change (Matrix.diagonal (![(1 : ℂ), 0] : Fin 2 → ℂ)).det = 0
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · decide

/-- Math Workspace anchor: h-b809f6c07c585157
The remaining algebraic multiplicity occurs at infinity in the actual grade-two pencil. -/
theorem singular_leading_exercise_infinity_multiplicity :
    (reversedCompanionPolynomialPencil (singular_leading_exercise_coefficients (R := ℂ))).det.rootMultiplicity 0 = 1 := by
  let A := singular_leading_exercise_coefficients (R := ℂ)
  let D := (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det
  have hfac : D = (X - C 1) * (X - C (-1)) * (X - C (-2)) :=
    (companionPencil_equal_determinant_polynomials A).symm.trans singular_leading_exercise_factored
  have h₁ : (X - C (1 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have h₂ : (X - C (-1 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have h₃ : (X - C (-2 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have hn : D ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  have hd : D.natDegree = 3 := by
    rw [hfac, Polynomial.natDegree_mul (mul_ne_zero h₁ h₂) h₃, Polynomial.natDegree_mul h₁ h₂]
    simp only [Polynomial.natDegree_X_sub_C]
  change (reversedCompanionPolynomialPencil A).det.rootMultiplicity 0 = 1
  rw [← reversedCompanion_infinity_algebraicMultiplicity_eq A,
    reversedCompanion_infinity_algebraicMultiplicity_formula A hn, hd]
  decide

end MathLibrary.LinearAlgebra
