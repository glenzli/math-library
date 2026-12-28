import MathLibrary.LinearAlgebra.TruncatedSmithMultiplicity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial RationalCanonicalForm
open scoped BigOperators Polynomial

variable {K : Type*} [Field K]

/-- Math Workspace anchor: h-a14d9a277af5fd80
The actual matrix polynomial in the exercise. -/
noncomputable def truncatedDiagonalExample : Matrix (Fin 2) (Fin 2) K[X] :=
  Matrix.diagonal ![X, X ^ 2]

/-- Math Workspace anchor: h-9a5b34eb420ec8a1
These actual diagonal factors already form an ordered monic Smith form. -/
noncomputable def truncatedDiagonalExample_smithForm : SmithForm (truncatedDiagonalExample (K := K)) where
  factors := ![X, X ^ 2]
  monic := by
    intro i
    fin_cases i
    · exact monic_X
    · exact monic_X.pow 2
  divides := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · change (X : K[X]) ∣ X ^ 2
      exact dvd_pow_self X (by decide)
    · exfalso
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) h
    · exact dvd_rfl
  left := 1
  right := 1
  diagonal := by simp [truncatedDiagonalExample]

/-- Math Workspace anchor: h-a14d9a277af5fd80
The ordered local exponents at zero are precisely one and two. -/
theorem truncatedDiagonalExample_exponents (S : SmithForm (truncatedDiagonalExample (K := K))) :
    (S.factors 0).rootMultiplicity 0 = 1 ∧ (S.factors 1).rootMultiplicity 0 = 2 := by
  rw [S.factors_unique truncatedDiagonalExample_smithForm]
  change (X : K[X]).rootMultiplicity 0 = 1 ∧ ((X : K[X]) ^ 2).rootMultiplicity 0 = 2
  constructor
  · simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 1
  · simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 2

/-- Math Workspace anchor: h-9a5b34eb420ec8a1
The dimensions of the two summands give the actual truncated matrix-kernel dimension. -/
theorem truncatedDiagonalExample_kernel_dimension (k : ℕ) :
    truncatedMatrixKernelDimension (truncatedDiagonalExample (K := K)) 0 k = min k 1 + min k 2 := by
  have hx := truncatedDiagonalExample_exponents (truncatedDiagonalExample_smithForm (K := K))
  rw [truncated_smith_kernel_finrank truncatedDiagonalExample_smithForm, Fin.sum_univ_two, hx.1, hx.2]

/-- Math Workspace anchor: h-a14d9a277af5fd80
At truncation lengths one, two and three the dimensions are 2, 3 and 3;
the successive increments starting at length zero are 2, 1 and 0. -/
theorem truncatedDiagonalExample_first_dimensions :
    let ν := truncatedMatrixKernelDimension (truncatedDiagonalExample (K := K)) 0
    (ν 1 = 2 ∧ ν 2 = 3 ∧ ν 3 = 3) ∧
      (ν 1 - ν 0 = 2 ∧ ν 2 - ν 1 = 1 ∧ ν 3 - ν 2 = 0) := by
  dsimp only
  simp only [truncatedDiagonalExample_kernel_dimension]
  decide

/-- Math Workspace anchor: h-9a5b34eb420ec8a1
The actual positive exponent counts at thresholds one, two and three are 2, 1 and 0. -/
theorem truncatedDiagonalExample_tail_counts :
    let S := truncatedDiagonalExample_smithForm (K := K)
    (Finset.univ.filter (fun i => 1 ≤ (S.factors i).rootMultiplicity 0)).card = 2 ∧
      (Finset.univ.filter (fun i => 2 ≤ (S.factors i).rootMultiplicity 0)).card = 1 ∧
      (Finset.univ.filter (fun i => 3 ≤ (S.factors i).rootMultiplicity 0)).card = 0 := by
  dsimp only
  rw [← truncated_smith_adjacent_difference truncatedDiagonalExample_smithForm (0 : K) 0,
    ← truncated_smith_adjacent_difference truncatedDiagonalExample_smithForm (0 : K) 1,
    ← truncated_smith_adjacent_difference truncatedDiagonalExample_smithForm (0 : K) 2]
  exact (truncatedDiagonalExample_first_dimensions (K := K)).2

/-- Math Workspace anchor: h-9a5b34eb420ec8a1
The actual determinant is the cube of the variable, so its root at zero has multiplicity three.
The geometric multiplicity of the actual matrix evaluation at zero is two. -/
theorem truncatedDiagonalExample_multiplicities :
    let P := truncatedDiagonalExample (K := K)
    P.det = X ^ 3 ∧ P.det.rootMultiplicity 0 = 3 ∧
      Module.finrank K (LinearMap.ker (P.map (Polynomial.evalRingHom 0)).mulVecLin) = 2 := by
  dsimp only
  have hd : (truncatedDiagonalExample (K := K)).det = X ^ 3 := by
    rw [truncatedDiagonalExample, Matrix.det_diagonal, Fin.prod_univ_two]
    change (X : K[X]) * X ^ 2 = X ^ 3
    ring
  refine ⟨hd, ?_, ?_⟩
  · rw [hd]
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 3
  · rw [← truncated_kernel_dimension_one, truncatedDiagonalExample_kernel_dimension]
    decide

end MathLibrary.LinearAlgebra
