import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Powers and geometric sum of the given triangular matrix

The strictly upper triangular part is square-zero. The two scalar coefficient
series then give the matrix series, and multiplication verifies the value of
the nonsingular matrix inverse.
-/

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- The actual powers, scalar coefficient series, matrix series, and inverse in
Exercise 44.4.

Math Workspace anchor: h-b0aa77c578faad9c
-/
theorem exercise_44_4_jordan_geometric_sum :
    let A : M := !![1 / 2, 1; 0, 1 / 2]
    let N : M := !![0, 1; 0, 0]
    let r : ℂ := 1 / 2
    let S := (2 : ℂ) • (1 : M) + (4 : ℂ) • N
    A = r • 1 + N ∧ N ^ 2 = 0 ∧ A ^ 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → A ^ k = r ^ k • 1 + ((k : ℂ) * r ^ (k - 1)) • N) ∧
      HasSum (fun k : ℕ => r ^ k) 2 ∧
      HasSum (fun j : ℕ => ((j : ℂ) + 1) * r ^ j) 4 ∧
      HasSum (fun k : ℕ => A ^ k) S ∧ S = !![2, 4; 0, 2] ∧
      1 - A = r • 1 - N ∧ (1 - A) * S = 1 ∧ S * (1 - A) = 1 ∧
      (1 - A)⁻¹ = S ∧ (∑' k : ℕ, A ^ k) = (1 - A)⁻¹ := by
  intro A N r S
  have hDecomp : A = r • 1 + N := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, N, r, Matrix.one_apply]
  have hNN : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hPow (k : ℕ) : A ^ (k + 1) = r ^ (k + 1) • 1 + (((k : ℂ) + 1) * r ^ k) • N := by
    induction k with
    | zero => simpa using hDecomp
    | succ k ih =>
      rw [pow_succ A, ih, hDecomp]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        hNN, smul_zero, add_zero, smul_smul]
      rw [add_assoc, ← add_smul, ← pow_succ' r (k + 1)]
      congr 1
      congr 1
      simp only [Nat.cast_succ, pow_succ r k]
      ring
  have hPowers (k : ℕ) (hk : 1 ≤ k) :
      A ^ k = r ^ k • 1 + ((k : ℂ) * r ^ (k - 1)) • N := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simpa [Nat.cast_succ] using hPow j
  have hContract : ‖r‖ < 1 := by norm_num [r, Complex.norm_div]
  have hConstant : HasSum (fun k : ℕ => r ^ k) 2 := by
    have h := hasSum_geometric_of_norm_lt_one (ξ := r) hContract
    have hTwo : (1 - r)⁻¹ = 2 := by norm_num [r]
    rwa [hTwo] at h
  have hShifted : HasSum (fun j : ℕ => ((j : ℂ) + 1) * r ^ j) 4 := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := r) hContract
    have hFour : 1 / (1 - r) ^ (1 + 1) = 4 := by norm_num [r]
    rw [hFour] at h
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using h
  let c := fun k : ℕ => (k : ℂ) * r ^ (k - 1)
  have hSeq : HasSum c 4 := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [c, Nat.cast_succ] using hShifted
  have hSeries : HasSum (fun k : ℕ => A ^ k) S := by
    have hAdd := (hConstant.smul_const (1 : M)).add (hSeq.smul_const N)
    refine hAdd.congr_fun fun k => ?_
    cases k with
    | zero => simp [c]
    | succ k => simpa [c, Nat.cast_succ] using hPow k
  have hSEntries : S = !![2, 4; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, N, Matrix.one_apply]
  have hGap : 1 - A = r • 1 - N := by
    have hScalar : (1 : ℂ) - r = r := by norm_num [r]
    calc
      _ = (1 - r) • (1 : M) - N := by rw [hDecomp, ← sub_sub, sub_smul, one_smul]
      _ = _ := by rw [hScalar]
  have hFirst : (1 - A) * S = 1 := by
    rw [hGap, hSEntries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [r, N, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hSecond : S * (1 - A) = 1 := by
    rw [hGap, hSEntries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [r, N, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hInverse : (1 - A)⁻¹ = S := Matrix.inv_eq_right_inv hFirst
  exact ⟨hDecomp, by simpa only [pow_two] using hNN, pow_zero _, hPowers, hConstant, hShifted,
    hSeries, hSEntries, hGap, hFirst, hSecond, hInverse, hSeries.tsum_eq.trans hInverse.symm⟩

end MathLibrary.LinearAlgebra
