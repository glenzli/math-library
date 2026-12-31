import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Exact four-stage cycle of the two nilpotent shears -/

namespace MathLibrary.AsymptoticModelReduction

open Finset Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The generator of the first positively oriented shear. -/
def shearX : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![0, 0]]

/-- The generator of the second positively oriented shear. -/
def shearY : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 0], ![1, 0]]

/-- The cycle acts on column vectors, so the earliest stage is on the right. -/
def shearCycle (ε : R) : Matrix (Fin 2) (Fin 2) R :=
  (1 - ε • shearY) * (1 - ε • shearX) * (1 + ε • shearY) * (1 + ε • shearX)

theorem shear_generators_square_zero :
    (shearX : Matrix (Fin 2) (Fin 2) R) ^ 2 = 0 ∧
    (shearY : Matrix (Fin 2) (Fin 2) R) ^ 2 = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_two, shearX, shearY, Matrix.mul_apply, Fin.sum_univ_two]

/-- For a square-zero generator the exponential series stabilizes after its
linear term. This holds for each of the positive and negative stages. -/
theorem square_zero_stage_series {M : Matrix (Fin 2) (Fin 2) R} (hM : M ^ 2 = 0)
    (ε : R) (coeff : ℕ → R) (h₀ : coeff 0 = 1) (h₁ : coeff 1 = 1) (n : ℕ) :
    (∑ k ∈ range (2 + n), coeff k • (ε • M) ^ k) = 1 + ε • M := by
  have hscaled : (ε • M) ^ 2 = 0 := by
    have hmul : M * M = 0 := by simpa [pow_two] using hM
    simp [pow_two, smul_mul_assoc, mul_smul_comm, hmul]
  induction n with
  | zero =>
    simp [sum_range_succ, h₀, h₁]
  | succ n ih =>
    rw [Nat.add_succ, sum_range_succ, ih, pow_add, hscaled, zero_mul, smul_zero, add_zero]

/-- Math Workspace anchor: h-65c2e41d49ed3d01

The precise matrix for a full four-stage cycle. -/
theorem shear_cycle_matrix (ε : R) :
    shearCycle ε = Matrix.of ![![1 - ε ^ 2, -ε ^ 3], ![ε ^ 3, 1 + ε ^ 2 + ε ^ 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearCycle, shearX, shearY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    ring

theorem shear_bracket :
    shearY * shearX - shearX * shearY =
      (Matrix.of ![![-1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearX, shearY, Matrix.mul_apply, Fin.sum_univ_two]

/-- Math Workspace anchor: h-59fe74bcff6a395d

The coefficient in degree two fixes the sign of the bracket, with exact
cubic and quartic terms shown in the same identity. -/
theorem shear_cycle_expansion (ε : R) :
    shearCycle ε =
      1 + ε ^ 2 • (shearY * shearX - shearX * shearY) +
        ε ^ 3 • (shearY - shearX) +
        ε ^ 4 • (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) R) := by
  rw [shear_cycle_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearX, shearY, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end MathLibrary.AsymptoticModelReduction
