import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-! # Fixed-basis algebra of a reversed two-level sweep -/

namespace MathLibrary.AsymptoticModelReduction

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrix that exchanges the two fixed basis vectors. -/
def sweepBasisSwap : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![1, 0]]

theorem sweep_basis_swap_involutive :
    (sweepBasisSwap : Matrix (Fin 2) (Fin 2) R) * sweepBasisSwap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sweepBasisSwap, Matrix.mul_apply, Fin.sum_univ_two]

/-- The fixed-basis Hamilton matrix for the sweep with signed time argument `τ`. -/
def sweepHamilton (τ coupling : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![τ, coupling], ![coupling, -τ]]

/-- Math Workspace anchor: h-da87d6ee9021a192

Reversing the sweep changes the sign of the time argument by basis exchange. -/
theorem reverse_sweep_hamilton (τ coupling : R) :
    sweepBasisSwap * sweepHamilton τ coupling * sweepBasisSwap = sweepHamilton (-τ) coupling := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sweepBasisSwap, sweepHamilton, Matrix.mul_apply, Fin.sum_univ_two]

variable [StarRing R]

/-- The standard diagonal endpoint phase in the fixed basis. -/
def sweepEndpointPhase (z : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![z, 0], ![0, star z]]

theorem reverse_sweep_endpoint_phase (z : R) :
    sweepBasisSwap * sweepEndpointPhase z * sweepBasisSwap = sweepEndpointPhase (star z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sweepBasisSwap, sweepEndpointPhase, Matrix.mul_apply, Fin.sum_univ_two]

/-- The normalized positive-sweep scattering matrix. -/
def positiveSweepScatter (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![α, -star β], ![β, star α]]

/-- The reversed scattering matrix in the same fixed basis. -/
def negativeSweepScatter (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  sweepBasisSwap * positiveSweepScatter α β * sweepBasisSwap

/-- Math Workspace anchor: h-da87d6ee9021a192

The negative sweep in the same fixed basis, entry by entry. -/
theorem reverse_sweep_scatter_entries (α β : R) :
    negativeSweepScatter α β = Matrix.of ![![star α, β], ![-star β, α]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negativeSweepScatter, positiveSweepScatter, sweepBasisSwap, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The adjoint written entry by entry in the fixed basis. -/
def positiveSweepAdjoint (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![star α, star β], ![-β, α]]

theorem positive_sweep_adjoint_inverse (α β : R) (h : α * star α + β * star β = 1) :
    positiveSweepScatter α β * positiveSweepAdjoint α β = 1 ∧
    positiveSweepAdjoint α β * positiveSweepScatter α β = 1 := by
  have h' : β * star β + α * star α = 1 := (add_comm _ _).trans h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [positiveSweepScatter, positiveSweepAdjoint, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm, h, h']

/-- Math Workspace anchor: h-da87d6ee9021a192

For a normalized sweep, its reverse agrees with its inverse exactly when the
off-diagonal amplitude is self-conjugate. -/
theorem negative_sweep_eq_inverse_iff (α β : R) (h : α * star α + β * star β = 1) :
    positiveSweepScatter α β * negativeSweepScatter α β = 1 ↔ β = star β := by
  have hinv := positive_sweep_adjoint_inverse α β h
  have hentries : negativeSweepScatter α β = positiveSweepAdjoint α β ↔ β = star β := by
    rw [reverse_sweep_scatter_entries, positiveSweepAdjoint]
    constructor
    · intro he
      exact congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 0 1) he
    · intro he
      simp only [← he]
  rw [← hentries]
  constructor
  · intro he
    calc
      negativeSweepScatter α β =
          (positiveSweepAdjoint α β * positiveSweepScatter α β) * negativeSweepScatter α β := by
        rw [hinv.2, one_mul]
      _ = positiveSweepAdjoint α β := by rw [mul_assoc, he, mul_one]
  · intro he
    exact he ▸ hinv.1

end MathLibrary.AsymptoticModelReduction
