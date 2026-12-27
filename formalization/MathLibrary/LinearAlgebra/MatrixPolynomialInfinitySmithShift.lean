import MathLibrary.LinearAlgebra.MatrixPolynomialInfinityGrade
import MathLibrary.LinearAlgebra.TruncatedSmithMultiplicity

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial RationalCanonicalForm
open scoped BigOperators Polynomial

variable {K : Type*} [Field K] {n d : ℕ}

/-- Math Workspace anchor: h-d413f6ac2299d1be
Appending a zero leading coefficient multiplies each Smith factor of the reversed
matrix polynomial by the indeterminate, with the same left and right units. -/
noncomputable def zeroPadCompanion_smithForm
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K)
    (S : SmithForm (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X)) :
    SmithForm (reversedCompanionPolynomialValue
      (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) X) where
  factors := fun i => X * S.factors i
  monic := fun i => monic_X.mul (S.monic i)
  divides := fun i j h => mul_dvd_mul_left X (S.divides i j h)
  left := S.left
  right := S.right
  diagonal := by
    rw [zeroPadCompanion_reversed_polynomial, Matrix.mul_smul, Matrix.smul_mul, S.diagonal,
      ← Matrix.diagonal_smul]
    simp only [Pi.smul_def, smul_eq_mul]

/-- Math Workspace anchor: h-82ace14b26654d7f
Each index, including every zero index, increases by exactly one for any Smith form of the
higher-grade reversal. -/
theorem zeroPadCompanion_smithLocalExponents (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K)
    (S : SmithForm (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X))
    (T : SmithForm (reversedCompanionPolynomialValue
      (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) X)) (i : Fin n) :
    (T.factors i).rootMultiplicity 0 = (S.factors i).rootMultiplicity 0 + 1 := by
  rw [T.factors_unique (zeroPadCompanion_smithForm A S)]
  change (X * S.factors i).rootMultiplicity 0 = (S.factors i).rootMultiplicity 0 + 1
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero (S.monic i).ne_zero)]
  have hx := Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 1
  simp at hx
  rw [hx, Nat.add_comm]

/-- Math Workspace anchor: h-82ace14b26654d7f
For a regular matrix polynomial, both normalization witnesses exist. The algebraic
multiplicity increment follows by summing the increases over the actual Smith factors. -/
theorem zeroPadCompanion_smithLocalExponents_exists
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K)
    (hA : (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det ≠ 0) :
    ∃ S : SmithForm (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X),
      ∃ T : SmithForm (reversedCompanionPolynomialValue
        (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) X),
        (∀ i, (T.factors i).rootMultiplicity 0 = (S.factors i).rootMultiplicity 0 + 1) ∧
        (reversedCompanionPolynomialValue
          (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) X).det.rootMultiplicity 0 =
          (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X).det.rootMultiplicity 0 + n := by
  have hrev : (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X).det ≠ 0 := by
    rw [reversedCompanion_determinant_reflect]
    exact fun hz => hA (Polynomial.reflect_eq_zero_iff.mp hz)
  obtain ⟨S⟩ := exists_smith_form _ hrev
  let T := zeroPadCompanion_smithForm A S
  refine ⟨S, T, zeroPadCompanion_smithLocalExponents A S T, ?_⟩
  rw [smith_determinant_rootMultiplicity T 0, smith_determinant_rootMultiplicity S 0]
  simp_rw [zeroPadCompanion_smithLocalExponents A S T]
  simp [Finset.sum_add_distrib]

/-- Math Workspace anchor: h-d413f6ac2299d1be
The new reversed matrix vanishes at zero, so its actual kernel is the full coordinate space. -/
theorem zeroPadCompanion_infinity_geometricMultiplicity
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K) :
    Module.finrank K (LinearMap.ker
      (reversedCompanionPolynomialValue (zeroPadCompanionCoefficients A) 0).mulVecLin) = n := by
  have hZero : reversedCompanionPolynomialValue (zeroPadCompanionCoefficients A) 0 = 0 := by
    rw [reversedCompanionPolynomialValue, Fin.sum_univ_castSucc]
    simp [zeroPadCompanionCoefficients, Fin.rev_castSucc, Fin.val_succ, pow_succ]
  rw [hZero, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_pi]
  simp

end MathLibrary.LinearAlgebra
