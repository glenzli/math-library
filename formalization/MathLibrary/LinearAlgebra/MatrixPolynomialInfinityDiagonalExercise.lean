import MathLibrary.LinearAlgebra.ReversedCompanionPencilKernel
import MathLibrary.LinearAlgebra.TruncatedSmithMultiplicity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial RationalCanonicalForm
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K]

/-- Math Workspace anchor: h-ee91e9ddb4c3309b
The three coefficients of the specified grade-two matrix polynomial. -/
def infinityDiagonalCoefficients : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![1, 0, Matrix.diagonal ![1, 0]]

private theorem infinityDiagonalCoefficients_two :
    infinityDiagonalCoefficients (R := R) 2 = Matrix.diagonal ![1, 0] := rfl

private theorem infinityDiagonalCoefficients_map :
    companionPolynomialCoefficients (infinityDiagonalCoefficients (R := R)) =
      infinityDiagonalCoefficients := by
  funext j
  apply Matrix.ext
  intro i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [infinityDiagonalCoefficients, companionPolynomialCoefficients, Matrix.one_apply,
      Matrix.diagonal_apply]

private theorem infinityDiagonalReversedValue (w : R) :
    reversedCompanionPolynomialValue (infinityDiagonalCoefficients (R := R)) w =
      Matrix.diagonal ![1 + w ^ 2, w ^ 2] := by
  rw [reversedCompanionPolynomialValue, Fin.sum_univ_three, infinityDiagonalCoefficients_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [infinityDiagonalCoefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Fin.val_rev, add_comm]

private theorem infinityDiagonalForwardValue (z : R) :
    companionMatrixPolynomialValue (infinityDiagonalCoefficients (R := R)) z =
      Matrix.diagonal ![z ^ 2 + 1, 1] := by
  rw [companionMatrixPolynomialValue, Fin.sum_univ_three, infinityDiagonalCoefficients_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [infinityDiagonalCoefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, add_comm]

/-- Math Workspace anchor: h-ee91e9ddb4c3309b
The actual reversal of the indicated grade-two polynomial is the displayed diagonal. -/
theorem infinityDiagonal_reversedPolynomial :
    reversedCompanionPolynomialValue
        (companionPolynomialCoefficients (infinityDiagonalCoefficients (R := R))) X =
      Matrix.diagonal ![1 + X ^ 2, X ^ 2] := by
  rw [infinityDiagonalCoefficients_map, infinityDiagonalReversedValue]

private theorem infinityDiagonalSmithReduction (b : K[X]) :
    (Matrix.transvection (1 : Fin 2) 0 b * Matrix.transvection 0 1 1) *
        Matrix.diagonal ![1 + b, b] *
        (Matrix.transvection 1 0 (-1) * Matrix.transvection 0 1 (-b)) =
      Matrix.diagonal ![1, (1 + b) * b] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.single_apply] <;> ring

/-- Math Workspace anchor: h-05a87fe736365c28
A normalized Smith form of the actual reversal, reached by polynomial transvections. -/
noncomputable def infinityDiagonal_smithForm : SmithForm
    (reversedCompanionPolynomialValue
      (companionPolynomialCoefficients (infinityDiagonalCoefficients (R := K))) X) where
  factors := ![1, (1 + X ^ 2) * X ^ 2]
  monic := by
    intro i
    fin_cases i
    · simp
    · change ((1 + (X : K[X]) ^ 2) * X ^ 2).Monic
      have h := (monic_X (R := K)).pow 2
      apply Monic.mul _ h
      rw [add_comm]
      exact h.add_of_left (by simp)
  divides := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  left := transvectionUnit 1 0 (by decide) (X ^ 2) * transvectionUnit 0 1 (by decide) 1
  right := transvectionUnit 1 0 (by decide) (-1) * transvectionUnit 0 1 (by decide) (-(X ^ 2))
  diagonal := by
    rw [infinityDiagonal_reversedPolynomial]
    simpa only [Units.val_mul, coe_transvectionUnit] using
      infinityDiagonalSmithReduction (X ^ 2 : K[X])

/-- Math Workspace anchor: h-ee91e9ddb4c3309b
Every Smith form of the actual reversal has local exponents zero and two. -/
theorem infinityDiagonal_localExponents (S : SmithForm
    (reversedCompanionPolynomialValue
      (companionPolynomialCoefficients (infinityDiagonalCoefficients (R := K))) X)) :
    (S.factors 0).rootMultiplicity 0 = 0 ∧ (S.factors 1).rootMultiplicity 0 = 2 := by
  rw [S.factors_unique infinityDiagonal_smithForm]
  change (1 : K[X]).rootMultiplicity 0 = 0 ∧
    (((1 : K[X]) + X ^ 2) * X ^ 2).rootMultiplicity 0 = 2
  have h0 : (1 + (X : K[X]) ^ 2).eval 0 ≠ 0 := by simp
  have hn : 1 + (X : K[X]) ^ 2 ≠ 0 := fun h => h0 (by simp [h])
  have hroot : (1 + (X : K[X]) ^ 2).rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero h0
  have hx : ((X : K[X]) ^ 2).rootMultiplicity 0 = 2 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 2
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ X_ne_zero)), hroot, hx]
  simp

/-- Math Workspace anchor: h-05a87fe736365c28
The infinite algebraic multiplicity is two, also obtained by subtracting the finite
determinant degree from four. -/
theorem infinityDiagonal_algebraicMultiplicity :
    (reversedCompanionPolynomialValue
      (companionPolynomialCoefficients (infinityDiagonalCoefficients (R := K))) X).det.rootMultiplicity 0 = 2 ∧
    (companionMatrixPolynomialValue
      (companionPolynomialCoefficients (infinityDiagonalCoefficients (R := K))) X).det.natDegree = 2 := by
  have h := infinityDiagonal_localExponents (infinityDiagonal_smithForm (K := K))
  constructor
  · rw [smith_determinant_rootMultiplicity infinityDiagonal_smithForm 0, Fin.sum_univ_two,
      h.1, h.2, zero_add]
  · rw [infinityDiagonalCoefficients_map, infinityDiagonalForwardValue, Matrix.det_diagonal,
      Fin.prod_univ_two]
    change (((X : K[X]) ^ 2 + 1) * 1).natDegree = 2
    rw [mul_one, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

private theorem infinityDiagonalLastBlock_iff (x : Fin 2 → K) :
    (reversedCompanionPolynomialValue (infinityDiagonalCoefficients (R := K)) 0).mulVec x = 0 ↔ x 0 = 0 := by
  rw [infinityDiagonalReversedValue]
  constructor
  · intro h
    simpa [Matrix.mulVec_diagonal] using congrFun h (0 : Fin 2)
  · intro h
    funext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal, h]

/-- Math Workspace anchor: h-ee91e9ddb4c3309b
The ordinary reversed-pencil kernel at zero consists exactly of the last coordinate line. -/
theorem infinityDiagonal_reversedPencilKernel (u : Fin 2 → Fin 2 → K) :
    reversedCompanionPencilAction (infinityDiagonalCoefficients (R := K)) 0 u = 0 ↔
      u 0 = 0 ∧ u 1 0 = 0 := by
  rw [reversed_companion_pencil_kernel_iff, infinityDiagonalLastBlock_iff]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨by simpa using h 0, hx⟩
  · rintro ⟨h, hx⟩
    refine ⟨?_, hx⟩
    intro i
    fin_cases i <;> simp [h]

/-- Math Workspace anchor: h-05a87fe736365c28
The geometric multiplicity of the actual reversed pencil is one. -/
theorem infinityDiagonal_geometricMultiplicity :
    Module.finrank K (LinearMap.ker
      (reversedCompanionPencilAction (infinityDiagonalCoefficients (R := K)) 0)) = 1 := by
  let f : K ≃ₗ[K] LinearMap.ker
      (reversedCompanionPencilAction (infinityDiagonalCoefficients (R := K)) 0) := {
    toFun := fun c => ⟨![0, ![0, c]], (infinityDiagonal_reversedPencilKernel _).2 (by simp)⟩
    invFun := fun u => u.1 1 1
    left_inv := fun _ => rfl
    right_inv := by
      intro u
      have h := (infinityDiagonal_reversedPencilKernel u.1).1 u.2
      apply Subtype.ext
      funext i j
      fin_cases i <;> fin_cases j <;> simp [h.1, h.2]
    map_add' := by
      intro x y
      apply Subtype.ext
      funext i j
      fin_cases i <;> fin_cases j <;> simp
    map_smul' := by
      intro c x
      apply Subtype.ext
      funext i j
      fin_cases i <;> fin_cases j <;> simp
  }
  simpa using f.finrank_eq.symm

end MathLibrary.LinearAlgebra
