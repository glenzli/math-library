import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Set
open scoped BigOperators

/-- The pairwise Brauer row test, when all diagonal entries are nonzero, is equivalent
to testing the product of the two largest row ratios. The maximum is achieved by an
actual pair of distinct rows, including in the presence of ties.
Math Workspace anchor: h-18729ca00f3c0f15 -/
theorem exercise_197_5_largest_two_row_ratios {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hDiag : ∀ i, A i i ≠ 0) :
    let r (i : Fin n) : ℝ := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let q (i : Fin n) : ℝ := r i / ‖A i i‖
    let pairwise : Prop := ∀ i j : Fin n, i < j → r i * r j < ‖A i i‖ * ‖A j j‖
    (pairwise ↔ ∀ i j : Fin n, i < j → q i * q j < 1) ∧
    ∃ i j : Fin n, i ≠ j ∧ (∀ k, q k ≤ q i) ∧ (∀ k ≠ i, q k ≤ q j) ∧
      IsGreatest {p : ℝ | ∃ a b : Fin n, a < b ∧ p = q a * q b} (q i * q j) ∧
      (pairwise ↔ q i * q j < 1) := by
  intro r q pairwise
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hq (i : Fin n) : 0 ≤ q i :=
    div_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg (A i k)) (norm_nonneg (A i i))
  have hPairEquiv (i j : Fin n) :
      r i * r j < ‖A i i‖ * ‖A j j‖ ↔ q i * q j < 1 := by
    change r i * r j < ‖A i i‖ * ‖A j j‖ ↔
      r i / ‖A i i‖ * (r j / ‖A j j‖) < 1
    rw [div_mul_div_comm]
    exact (div_lt_one (mul_pos (norm_pos_iff.mpr (hDiag i)) (norm_pos_iff.mpr (hDiag j)))).symm
  have hEquiv : pairwise ↔ ∀ i j : Fin n, i < j → q i * q j < 1 := by
    constructor
    · intro h i j hij
      exact (hPairEquiv i j).mp (h i j hij)
    · intro h i j hij
      exact (hPairEquiv i j).mpr (h i j hij)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have hiMax (k : Fin n) : q k ≤ q i := hi ▸ Finset.le_sup' q (Finset.mem_univ k)
  have hRest : (Finset.univ.erase i).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩⟩
  obtain ⟨j, hj, hjsup⟩ := Finset.exists_mem_eq_sup' hRest q
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hjMax (k : Fin n) (hk : k ≠ i) : q k ≤ q j :=
    hjsup ▸ Finset.le_sup' q (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hTop : IsGreatest {p : ℝ | ∃ a b : Fin n, a < b ∧ p = q a * q b} (q i * q j) := by
    constructor
    · rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j, h, rfl⟩
      · exact ⟨j, i, h, mul_comm _ _⟩
    · rintro _ ⟨a, b, hab, rfl⟩
      by_cases ha : a = i
      · subst a
        exact mul_le_mul_of_nonneg_left (hjMax b hab.ne.symm) (hq i)
      · rw [mul_comm (q a) (q b)]
        exact mul_le_mul (hiMax b) (hjMax a ha) (hq a) (hq i)
  refine ⟨hEquiv, i, j, hij, hiMax, hjMax, hTop, ?_⟩
  rw [hEquiv]
  constructor
  · intro h
    obtain ⟨a, b, hab, he⟩ := hTop.1
    exact he ▸ h a b hab
  · intro h a b hab
    exact (hTop.2 ⟨a, b, hab, rfl⟩).trans_lt h

/-- The example's first row ratio exceeds one, although the product passes the test.
Math Workspace anchor: h-18729ca00f3c0f15 -/
theorem exercise_197_5_example_ratios :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3; 1, 2]
    let q (i : Fin 2) : ℝ := (∑ k ∈ Finset.univ.erase i, ‖A i k‖) / ‖A i i‖
    q 0 = 3 / 2 ∧ q 1 = 1 / 2 ∧ q 0 * q 1 = 3 / 4 ∧ q 0 * q 1 < 1 ∧ 1 < q 0 := by
  intro A q
  have h0 : q 0 = 3 / 2 := by
    change (∑ k ∈ Finset.univ.erase (0 : Fin 2), ‖A 0 k‖) / ‖A 0 0‖ = 3 / 2
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    norm_num [A]
  have h1 : q 1 = 1 / 2 := by
    change (∑ k ∈ Finset.univ.erase (1 : Fin 2), ‖A 1 k‖) / ‖A 1 1‖ = 1 / 2
    rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
    norm_num [A]
  simp only [h0, h1, true_and]
  norm_num

end MathLibrary.LinearAlgebra
