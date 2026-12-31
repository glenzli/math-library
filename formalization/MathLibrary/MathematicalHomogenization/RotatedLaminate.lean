import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Changing back from the normal–tangential coordinates of a planar laminate -/

set_option autoImplicit false

namespace MathLibrary.MathematicalHomogenization

/-- Exercise 14.5. The given unit normal has equal coordinates. In its
normal–tangential frame the conductivities are `H` and `M`; the matrix
in the original coordinates has diagonal entries `(H + M) / 2` and
off-diagonal entries `(H - M) / 2`.
Math Workspace anchor: h-b21d2cc925bbde6b -/
theorem diagonal_normal_laminate (H M : ℝ) (n : Fin 2 → ℝ)
    (hnorm : n 0 ^ 2 + n 1 ^ 2 = 1) (hsame : n 0 = n 1) :
    let t : Fin 2 → ℝ := ![-n 1, n 0]
    let N := Matrix.vecMulVec n n
    let E := H • N + M • Matrix.vecMulVec t t
    t 0 ^ 2 + t 1 ^ 2 = 1 ∧ n 0 * t 0 + n 1 * t 1 = 0 ∧
    E = H • N + M • (1 - N) ∧
    E = Matrix.of ![![(H + M) / 2, (H - M) / 2], ![(H - M) / 2, (H + M) / 2]] := by
  let t : Fin 2 → ℝ := ![-n 1, n 0]
  let N := Matrix.vecMulVec n n
  have hsq : n 1 ^ 2 = 1 / 2 := by
    rw [hsame] at hnorm
    linarith
  have hN (i j : Fin 2) : N i j = 1 / 2 := by
    fin_cases i <;> fin_cases j <;> simpa [N, Matrix.vecMulVec_apply, hsame, pow_two] using hsq
  have ht : Matrix.vecMulVec t t = 1 - N := by
    ext i j
    rw [Matrix.sub_apply, hN]
    fin_cases i <;> fin_cases j <;>
      norm_num [t, Matrix.vecMulVec_apply, Matrix.one_apply, hsame] <;> nlinarith
  change t 0 ^ 2 + t 1 ^ 2 = 1 ∧ n 0 * t 0 + n 1 * t 1 = 0 ∧
    H • N + M • Matrix.vecMulVec t t = H • N + M • (1 - N) ∧ _
  refine ⟨?_, ?_, by rw [ht], ?_⟩
  · simpa [t, add_comm] using hnorm
  · simp [t]
    ring
  · change H • N + M • Matrix.vecMulVec t t = _
    rw [ht]
    ext i j
    simp_rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hN]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, smul_eq_mul] <;> ring

end MathLibrary.MathematicalHomogenization
