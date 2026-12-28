import MathLibrary.LinearAlgebra.CompanionPencilLinearization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Polynomial

variable {K : Type*} [Field K]

/-- Math Workspace anchor: h-d8b9f5f35c188e1a
The degree-two matrix coefficients of diag(z², z²−1). -/
def zeroEigenspaceExerciseCoefficients {R : Type*} [CommRing R] : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![Matrix.diagonal ![0, -1], 0, 1]

private theorem zero_eigenspace_coefficients_map :
    companionPolynomialCoefficients (zeroEigenspaceExerciseCoefficients (R := K)) =
      zeroEigenspaceExerciseCoefficients := by
  funext j
  apply Matrix.ext
  intro i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [companionPolynomialCoefficients, zeroEigenspaceExerciseCoefficients,
      Matrix.one_apply, Matrix.diagonal_apply]

private theorem zero_eigenspace_eval {R : Type*} [CommRing R] (z : R) :
    companionMatrixPolynomialValue zeroEigenspaceExerciseCoefficients z =
      Matrix.diagonal ![z ^ 2, z ^ 2 - 1] := by
  have h₂ : zeroEigenspaceExerciseCoefficients (R := R) 2 = 1 := rfl
  rw [companionMatrixPolynomialValue, Fin.sum_univ_three, h₂]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zeroEigenspaceExerciseCoefficients, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, sub_eq_add_neg, add_comm]

/-- Math Workspace anchor: h-d8b9f5f35c188e1a
The actual determinant polynomial is z²(z²−1) and the algebraic multiplicity at zero is two. -/
theorem zeroEigenspaceExercise_algebraicMultiplicity :
    let D := (companionPencilMatrix
      (companionPolynomialCoefficients (zeroEigenspaceExerciseCoefficients (R := K))) X).det
    D = X ^ 2 * (X ^ 2 - 1) ∧ D.rootMultiplicity 0 = 2 := by
  dsimp only
  have hd : (companionPencilMatrix
      (companionPolynomialCoefficients (zeroEigenspaceExerciseCoefficients (R := K))) X).det =
        X ^ 2 * (X ^ 2 - 1) := by
    rw [companionPencil_equal_determinant_polynomials, zero_eigenspace_coefficients_map,
      zero_eigenspace_eval, Matrix.det_diagonal, Fin.prod_univ_two]
    rfl
  refine ⟨hd, ?_⟩
  rw [hd]
  have hp : ((X : K[X]) ^ 2 - 1).eval 0 ≠ 0 := by simp
  have hn : (X : K[X]) ^ 2 - 1 ≠ 0 := fun H => hp (by rw [H]; simp)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn),
    Polynomial.rootMultiplicity_eq_zero hp, add_zero]
  simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 2

/-- Math Workspace anchor: h-75c5338771eebfda
Since the leading coefficient is the identity, the negative constant part of the
actual pencil is the ordinary block companion operator. -/
def zeroEigenspaceExerciseCompanion : (Fin 2 → Fin 2 → K) →ₗ[K] (Fin 2 → Fin 2 → K) :=
  -companionPencilAction zeroEigenspaceExerciseCoefficients 0

private theorem zero_eigenspace_pencil_first (z : K) (u : Fin 2 → Fin 2 → K) :
    companionPencilAction zeroEigenspaceExerciseCoefficients z u 0 = z • u 0 - u 1 := rfl

private theorem zero_eigenspace_pencil_last (z : K) (u : Fin 2 → Fin 2 → K) :
    companionPencilAction zeroEigenspaceExerciseCoefficients z u 1 =
      (Matrix.diagonal ![0, (-1 : K)]).mulVec (u 0) + z • u 1 := by
  change (∑ j : Fin 1, (zeroEigenspaceExerciseCoefficients j.castSucc.castSucc).mulVec
      (u j.castSucc)) + Matrix.mulVec (zeroEigenspaceExerciseCoefficients (Fin.last 1).castSucc +
      z • zeroEigenspaceExerciseCoefficients (Fin.last 2)) (u (Fin.last 1)) = _
  have h₀ : zeroEigenspaceExerciseCoefficients (R := K) 0 = Matrix.diagonal ![0, -1] := rfl
  have h₁ : zeroEigenspaceExerciseCoefficients (R := K) 1 = 0 := rfl
  have h₂ : zeroEigenspaceExerciseCoefficients (R := K) 2 = 1 := rfl
  simp [h₀, h₁, h₂, Matrix.smul_mulVec,
    show (Fin.last 1 : Fin 2) = 1 from rfl, show (Fin.last 2 : Fin 3) = 2 from rfl]

/-- Math Workspace anchor: h-75c5338771eebfda
The true monic pencil has the ordinary linear expression zI−C. -/
theorem zeroEigenspaceExercise_ordinary_pencil (z : K) :
    companionPencilAction zeroEigenspaceExerciseCoefficients z =
      z • LinearMap.id - zeroEigenspaceExerciseCompanion := by
  apply LinearMap.ext
  intro u
  funext i
  fin_cases i <;> simp [LinearMap.smul_apply, zeroEigenspaceExerciseCompanion,
    zero_eigenspace_pencil_first, zero_eigenspace_pencil_last, sub_eq_add_neg, add_comm]

/-- Math Workspace anchor: h-d8b9f5f35c188e1a
The actual zero eigenspace has one free coordinate in the first block. -/
theorem zeroEigenspaceExercise_kernel (u : Fin 2 → Fin 2 → K) :
    zeroEigenspaceExerciseCompanion u = 0 ↔ u 0 1 = 0 ∧ u 1 = 0 := by
  rw [zeroEigenspaceExerciseCompanion, LinearMap.neg_apply, neg_eq_zero,
    companion_pencil_kernel_iff, zero_eigenspace_eval]
  have hx : (Matrix.diagonal (![0 ^ 2, (0 : K) ^ 2 - 1] : Fin 2 → K)).mulVec (u 0) = 0 ↔ u 0 1 = 0 := by
    constructor
    · intro h
      simpa [Matrix.mulVec_diagonal] using congrFun h (1 : Fin 2)
    · intro h
      funext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal, h]
  rw [hx]
  constructor
  · rintro ⟨h, hu⟩
    exact ⟨hu, by simpa using h 1⟩
  · rintro ⟨hu, h⟩
    refine ⟨?_, hu⟩
    intro i
    fin_cases i <;> simp [h]

/-- Math Workspace anchor: h-75c5338771eebfda
Projection to the first coordinate identifies the zero eigenspace with the scalar field. -/
theorem zeroEigenspaceExercise_geometricMultiplicity :
    Module.finrank K (LinearMap.ker (zeroEigenspaceExerciseCompanion (K := K))) = 1 := by
  let e : K ≃ₗ[K] LinearMap.ker zeroEigenspaceExerciseCompanion := {
    toFun := fun k => ⟨![![k, 0], 0], (zeroEigenspaceExercise_kernel _).2 (by simp)⟩
    invFun := fun u => u.1 0 0
    left_inv := by intro k; rfl
    right_inv := by
      intro u
      have h := (zeroEigenspaceExercise_kernel u.1).1 u.2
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
  simpa using e.finrank_eq.symm

/-- Math Workspace anchor: h-75c5338771eebfda
An actual length-two Jordan chain exhibits a block larger than one at the zero eigenvalue. -/
theorem zeroEigenspaceExercise_jordanChain :
    let v : Fin 2 → Fin 2 → K := ![![1,0],0]
    let w : Fin 2 → Fin 2 → K := ![0,![1,0]]
    v ≠ 0 ∧ zeroEigenspaceExerciseCompanion v = 0 ∧ zeroEigenspaceExerciseCompanion w = v := by
  dsimp only
  refine ⟨?_, (zeroEigenspaceExercise_kernel _).2 (by simp), ?_⟩
  · intro h
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun (congrFun h 0) 0)
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [zeroEigenspaceExerciseCompanion, zero_eigenspace_pencil_first,
      zero_eigenspace_pencil_last]

end MathLibrary.LinearAlgebra
