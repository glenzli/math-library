import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators

/-- Math Workspace anchor: h-d3f63ff1ebbe8139
The equally spaced roots of unity on the diagonal and the zero matrix have the
same first `n - 1` positive power traces. Their `n`th traces and actual characteristic
polynomials are different. -/
theorem root_of_unity_trace_counterexample (n : ℕ) (hn : 2 ≤ n) :
    let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
    let A := Matrix.diagonal fun i : Fin n => ζ ^ (i : ℕ)
    let B : Matrix (Fin n) (Fin n) ℂ := 0
    IsPrimitiveRoot ζ n ∧
      (∀ k : ℕ, 1 ≤ k → k < n → (A ^ k).trace = (B ^ k).trace ∧ (A ^ k).trace = 0) ∧
      (A ^ n).trace = (n : ℂ) ∧ (B ^ n).trace = 0 ∧
      A.charpoly = X ^ n - 1 ∧ B.charpoly = X ^ n ∧ A.charpoly ≠ B.charpoly := by
  intro ζ A B
  have hnPos : 0 < n := by omega
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hnPos.ne'
  have hTrace (k : ℕ) : (A ^ k).trace = ∑ i ∈ Finset.range n, (ζ ^ k) ^ i := by
    change ((Matrix.diagonal fun i : Fin n => ζ ^ (i : ℕ)) ^ k).trace = _
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [Pi.pow_apply, ← pow_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ζ ^ (i * k)) n]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_comm]
  have hPow (k : ℕ) : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hZeroTrace (k : ℕ) (hk : 0 < k) : (B ^ k).trace = 0 := by
    change ((0 : Matrix (Fin n) (Fin n) ℂ) ^ k).trace = 0
    rw [zero_pow hk.ne', Matrix.trace_zero]
  have hCharA : A.charpoly = X ^ n - 1 := by
    have hRoots : nthRoots n (1 : ℂ) = (Multiset.range n).map (fun i => ζ ^ i) := by
      simpa only [mul_one] using hζ.nthRoots_eq (one_pow n : (1 : ℂ) ^ n = 1)
    have hProd := X_pow_sub_one_eq_prod hnPos hζ
    rw [nthRootsFinset, ← Multiset.toFinset_eq hζ.nthRoots_one_nodup] at hProd
    change X ^ n - 1 = ((nthRoots n (1 : ℂ)).map (fun z => X - C z)).prod at hProd
    rw [hRoots, Multiset.map_map] at hProd
    change X ^ n - 1 = ∏ i ∈ Finset.range n, (X - C (ζ ^ i)) at hProd
    change (Matrix.diagonal fun i : Fin n => ζ ^ (i : ℕ)).charpoly = _
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_eq_prod_range (fun i : ℕ => X - C (ζ ^ i)) n]
    exact hProd.symm
  have hCharB : B.charpoly = X ^ n := by
    simp [B, Matrix.charpoly_zero]
  refine ⟨hζ, ?_, ?_, hZeroTrace n hnPos, hCharA, hCharB, ?_⟩
  · intro k hk hkn
    have hkPos : 0 < k := by omega
    have hSum : (∑ i ∈ Finset.range n, (ζ ^ k) ^ i) = 0 := by
      have hne : 1 - ζ ^ k ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hkPos.ne' hkn).symm
      apply eq_zero_of_ne_zero_of_mul_left_eq_zero hne
      rw [mul_neg_geom_sum, hPow k, sub_self]
    rw [hTrace k, hSum, hZeroTrace k hkPos]
    exact ⟨rfl, rfl⟩
  · rw [hTrace n, hζ.pow_eq_one]
    simp
  · rw [hCharA, hCharB]
    exact fun h => one_ne_zero (sub_eq_self.mp h)

end MathLibrary.LinearAlgebra
