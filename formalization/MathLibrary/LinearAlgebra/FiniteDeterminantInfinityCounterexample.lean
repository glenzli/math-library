import MathLibrary.LinearAlgebra.ReversedCompanionPencilKernel
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial RationalCanonicalForm
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K]

/-- Math Workspace anchor: h-1c372adcb81cae1c
Grade two with polynomial matrix diag(z², 1). -/
def finiteDeterminantQuadraticCoefficients : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![Matrix.diagonal ![0, 1], 0, Matrix.diagonal ![1, 0]]

/-- Math Workspace anchor: h-1c372adcb81cae1c
The same grade two with polynomial matrix diag(z, z). -/
def finiteDeterminantLinearCoefficients : Fin 3 → Matrix (Fin 2) (Fin 2) R := ![0, 1, 0]

private theorem finiteDeterminantQuadraticCoefficients_two :
    finiteDeterminantQuadraticCoefficients (R := R) 2 = Matrix.diagonal ![1, 0] := rfl

private theorem finiteDeterminantLinearCoefficients_two :
    finiteDeterminantLinearCoefficients (R := R) 2 = 0 := rfl

private theorem quadratic_coefficients_polynomial :
    companionPolynomialCoefficients (finiteDeterminantQuadraticCoefficients (R := R)) =
      finiteDeterminantQuadraticCoefficients := by
  funext j
  apply Matrix.ext
  intro i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [companionPolynomialCoefficients, finiteDeterminantQuadraticCoefficients,
      Matrix.diagonal_apply]

private theorem linear_coefficients_polynomial :
    companionPolynomialCoefficients (finiteDeterminantLinearCoefficients (R := R)) =
      finiteDeterminantLinearCoefficients := by
  funext j
  apply Matrix.ext
  intro i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [companionPolynomialCoefficients, finiteDeterminantLinearCoefficients,
      Matrix.one_apply]

private theorem quadratic_value (w : R) :
    companionMatrixPolynomialValue finiteDeterminantQuadraticCoefficients w =
      Matrix.diagonal ![w ^ 2, 1] := by
  rw [companionMatrixPolynomialValue, Fin.sum_univ_three, finiteDeterminantQuadraticCoefficients_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finiteDeterminantQuadraticCoefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply]

private theorem linear_value (w : R) :
    companionMatrixPolynomialValue finiteDeterminantLinearCoefficients w = Matrix.diagonal ![w, w] := by
  rw [companionMatrixPolynomialValue, Fin.sum_univ_three, finiteDeterminantLinearCoefficients_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finiteDeterminantLinearCoefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply]

private theorem quadratic_reversed (w : R) :
    reversedCompanionPolynomialValue finiteDeterminantQuadraticCoefficients w =
      Matrix.diagonal ![1, w ^ 2] := by
  rw [reversedCompanionPolynomialValue, Fin.sum_univ_three, finiteDeterminantQuadraticCoefficients_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finiteDeterminantQuadraticCoefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Fin.val_rev]

private theorem linear_reversed (w : R) :
    reversedCompanionPolynomialValue finiteDeterminantLinearCoefficients w = Matrix.diagonal ![w, w] := by
  rw [reversedCompanionPolynomialValue, Fin.sum_univ_three, finiteDeterminantLinearCoefficients_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finiteDeterminantLinearCoefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Fin.val_rev]

private noncomputable def quadratic_smith : SmithForm
    (reversedCompanionPolynomialValue (companionPolynomialCoefficients
      (finiteDeterminantQuadraticCoefficients (R := K))) X) where
  factors := ![1, X ^ 2]
  monic := by
    intro i
    fin_cases i
    · exact monic_one
    · exact monic_X.pow 2
  divides := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · exact one_dvd _
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h).elim
    · exact dvd_rfl
  left := 1
  right := 1
  diagonal := by
    rw [quadratic_coefficients_polynomial, quadratic_reversed]
    simp

private noncomputable def linear_smith : SmithForm
    (reversedCompanionPolynomialValue (companionPolynomialCoefficients
      (finiteDeterminantLinearCoefficients (R := K))) X) where
  factors := ![X, X]
  monic := by
    intro i
    fin_cases i <;> exact monic_X
  divides := by
    intro i j _
    fin_cases i <;> fin_cases j <;> exact dvd_rfl
  left := 1
  right := 1
  diagonal := by
    rw [linear_coefficients_polynomial, linear_reversed]
    simp

/-- Math Workspace anchor: h-1c372adcb81cae1c
Both actual finite companion determinant polynomials equal X². -/
theorem finiteDeterminant_counterexample_equal_determinants :
    (companionPencilMatrix (companionPolynomialCoefficients
      (finiteDeterminantQuadraticCoefficients (R := R))) X).det = X ^ 2 ∧
    (companionPencilMatrix (companionPolynomialCoefficients
      (finiteDeterminantLinearCoefficients (R := R))) X).det = X ^ 2 := by
  constructor
  · rw [companionPencil_equal_determinant_polynomials, quadratic_coefficients_polynomial,
      quadratic_value, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  · rw [companionPencil_equal_determinant_polynomials, linear_coefficients_polynomial,
      linear_value, Matrix.det_diagonal, Fin.prod_univ_two]
    exact (pow_two X).symm

/-- Math Workspace anchor: h-1c372adcb81cae1c
Despite the equal finite determinant, the actual reversed pencils have first truncated
kernel dimensions one and two, respectively. -/
theorem finiteDeterminant_counterexample_distinct_infinity :
    truncatedMatrixKernelDimension
        (reversedCompanionPolynomialPencil (finiteDeterminantQuadraticCoefficients (R := K))) 0 1 = 1 ∧
    truncatedMatrixKernelDimension
        (reversedCompanionPolynomialPencil (finiteDeterminantLinearCoefficients (R := K))) 0 1 = 2 := by
  have h₀ : (1 : K[X]).rootMultiplicity 0 = 0 := by simp
  have h₁ : (X : K[X]).rootMultiplicity 0 = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 1
  have h₂ : ((X : K[X]) ^ 2).rootMultiplicity 0 = 2 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 2
  constructor
  · rw [← reversedCompanion_symbolic_truncated_dimension_eq, truncated_smith_kernel_finrank quadratic_smith,
      Fin.sum_univ_two]
    change min 1 ((1 : K[X]).rootMultiplicity 0) + min 1 (((X : K[X]) ^ 2).rootMultiplicity 0) = 1
    rw [h₀, h₂]
    decide
  · rw [← reversedCompanion_symbolic_truncated_dimension_eq, truncated_smith_kernel_finrank linear_smith,
      Fin.sum_univ_two]
    change min 1 ((X : K[X]).rootMultiplicity 0) + min 1 ((X : K[X]).rootMultiplicity 0) = 2
    rw [h₁]
    decide

end MathLibrary.LinearAlgebra
