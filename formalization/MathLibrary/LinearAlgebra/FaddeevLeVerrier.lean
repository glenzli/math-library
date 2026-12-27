import MathLibrary.LinearAlgebra.TraceNewtonCoefficients

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators

/-- The computed coefficient and auxiliary matrix at each Faddeev–LeVerrier step.
The initial pair contains the leading coefficient and the identity matrix. -/
noncomputable def faddeev_leverrier_state {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ℕ → ℂ × Matrix (Fin n) (Fin n) ℂ
  | 0 => (1, 1)
  | k + 1 =>
    let product := A * (faddeev_leverrier_state A k).2
    let coefficient := -product.trace / ((k + 1 : ℕ) : ℂ)
    (coefficient, product + coefficient • 1)

/-- Math Workspace anchor: h-4ba3c52059394c91. The Faddeev–LeVerrier recursion
computes all characteristic coefficients and its nth auxiliary matrix is zero. -/
theorem faddeev_leverrier_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ k : ℕ, k ≤ n →
      (faddeev_leverrier_state A k).1 = A.charpoly.coeff (n - k)) ∧
      (faddeev_leverrier_state A n).2 = 0 := by
  let c : ℕ → ℂ := fun k ↦ A.charpoly.coeff (n - k)
  let partial_eval (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
    ∑ j ∈ Finset.range (k + 1), c (k - j) • A ^ j
  obtain ⟨hzero, hnewton, _⟩ := trace_newton_coefficients A
  change c 0 = 1 at hzero
  have hmul (m : ℕ) :
      A * partial_eval m = ∑ j ∈ Finset.range (m + 1), c (m - j) • A ^ (j + 1) := by
    simp only [partial_eval, Finset.mul_sum, mul_smul_comm, pow_succ']
  have htrace (m : ℕ) :
      (A * partial_eval m).trace =
        ∑ j ∈ Finset.Icc 1 (m + 1), c (m + 1 - j) * (A ^ j).trace := by
    have h_interval : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have h_range : m + 2 - 1 = m + 1 := by omega
    rw [hmul, Matrix.trace_sum, h_interval, Finset.sum_Ico_eq_sum_range, h_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hindex : m + 1 - (1 + j) = m - j := by omega
    rw [Matrix.trace_smul, smul_eq_mul, hindex, Nat.add_comm 1 j]
  have hnext (m : ℕ) : partial_eval (m + 1) = A * partial_eval m + c (m + 1) • 1 := by
    rw [hmul]
    unfold partial_eval
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero]
  have hstate (k : ℕ) : k ≤ n →
      (faddeev_leverrier_state A k).1 = c k ∧ (faddeev_leverrier_state A k).2 = partial_eval k := by
    induction k with
    | zero =>
      intro _
      exact ⟨hzero.symm, by simp [faddeev_leverrier_state, partial_eval, hzero]⟩
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      have hcalc :
          -(A * (faddeev_leverrier_state A m).2).trace / ((m + 1 : ℕ) : ℂ) = c (m + 1) := by
        rw [hprev.2, htrace]
        exact (hnewton (m + 1) (Nat.succ_pos m) hm).2.symm
      refine ⟨hcalc, ?_⟩
      change A * (faddeev_leverrier_state A m).2 +
        (-(A * (faddeev_leverrier_state A m).2).trace / ((m + 1 : ℕ) : ℂ)) • 1 =
          partial_eval (m + 1)
      rw [hcalc, hprev.2, hnext m]
  have h_eval : partial_eval n = aeval A A.charpoly := by
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    unfold partial_eval
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [c, Nat.sub_sub_self hjn]
  refine ⟨fun k hk ↦ (hstate k hk).1, ?_⟩
  rw [(hstate n le_rfl).2, h_eval, Matrix.aeval_self_charpoly]

end MathLibrary.LinearAlgebra
