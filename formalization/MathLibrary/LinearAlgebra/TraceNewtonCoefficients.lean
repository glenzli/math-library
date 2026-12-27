import MathLibrary.LinearAlgebra.TracePowerSpectrum
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators

private theorem trace_newton_recurrence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {k : ℕ} (hk : k ≤ n) :
    (k : ℂ) * A.charpoly.coeff (n - k) +
      ∑ j ∈ Finset.Icc 1 k, A.charpoly.coeff (n - (k - j)) * (A ^ j).trace = 0 := by
  obtain ⟨_, T, _, _, _, _, hpoly⟩ := complex_schur A
  let root : Fin n → ℂ := fun i ↦ T i i
  have hroots : A.charpoly.roots = Finset.univ.val.map root := by
    have h_ne : (∏ i, (X - C (T i i))) ≠ 0 := by
      rw [← hpoly]
      exact A.charpoly_monic.ne_zero
    rw [hpoly, Polynomial.roots_prod _ _ h_ne]
    simp only [root, Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have htrace (j : ℕ) : (∑ i, root i ^ j) = (A ^ j).trace := by
    symm
    simpa only [hroots, Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_apply] using
      trace_pow_eq_sum_charpoly_roots A j
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcoeff (j : ℕ) (hj : j ≤ n) :
      A.charpoly.coeff (n - j) = (-1 : ℂ) ^ j * A.charpoly.roots.esymm j := by
    have hsplit : A.charpoly.Splits := IsAlgClosed.splits _
    have hjdeg : n - j ≤ A.charpoly.natDegree := by
      rw [hdeg]
      exact Nat.sub_le n j
    simpa only [A.charpoly_monic.leadingCoeff, hdeg, Nat.sub_sub_self hj, one_mul] using
      Polynomial.coeff_eq_esymm_roots_of_splits hsplit hjdeg
  let contribution (a : ℕ × ℕ) : ℂ :=
    (-1) ^ a.1 * A.charpoly.roots.esymm a.1 * (A ^ a.2).trace
  let total := ∑ a ∈ Finset.antidiagonal k with a.1 < k, contribution a
  have hnewton :
      (k : ℂ) * A.charpoly.roots.esymm k = (-1) ^ (k + 1) * total := by
    simpa only [map_natCast, map_mul, map_neg, map_one, map_pow, map_sum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
      MvPolynomial.aeval_X, ← hroots, htrace, total, contribution] using
        congrArg (MvPolynomial.aeval root) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℂ k)
  have hsign : (-1 : ℂ) ^ k * (-1) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hleading : (k : ℂ) * A.charpoly.coeff (n - k) = -total := by
    rw [hcoeff k hk]
    calc
      (k : ℂ) * ((-1) ^ k * A.charpoly.roots.esymm k) =
          (-1) ^ k * ((k : ℂ) * A.charpoly.roots.esymm k) := by ring
      _ = -total := by rw [hnewton, ← mul_assoc, hsign, neg_one_mul]
  have htotal : total =
      ∑ j ∈ Finset.Icc 1 k, A.charpoly.coeff (n - (k - j)) * (A ^ j).trace := by
    refine Finset.sum_bij (fun a _ ↦ a.2) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ ha
      change j ∈ Finset.Icc 1 k
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
      have hadd : i + j = k := Finset.mem_antidiagonal.mp ha
      change i < k at hlt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb he
      have ha' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
      change a.2 = b.2 at he
      exact Prod.ext (by omega) he
    · intro j hj
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
      refine ⟨(k - j, j), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ?_⟩, rfl⟩ <;>
        omega
    · intro a ha
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
      have hadd := Finset.mem_antidiagonal.mp ha
      have ha_sub : k - a.2 = a.1 := by omega
      rw [ha_sub, hcoeff a.1 (by omega)]
  rw [hleading, ← htotal, neg_add_cancel]

/-- Math Workspace anchor: h-bac92a1f7c2fcb48. The Newton recurrence for the
characteristic coefficients in terms of matrix power traces, with the explicit
division step and uniqueness of the coefficient prefix. -/
theorem trace_newton_coefficients {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    let c : ℕ → ℂ := fun k ↦ A.charpoly.coeff (n - k)
    c 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        (k : ℂ) * c k + ∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace = 0 ∧
          c k = -(∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace) / (k : ℂ)) ∧
      ∀ d : ℕ → ℂ, d 0 = 1 →
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (k : ℂ) * d k + ∑ j ∈ Finset.Icc 1 k, d (k - j) * (A ^ j).trace = 0) →
        ∀ k : ℕ, k ≤ n → d k = c k := by
  let c : ℕ → ℂ := fun k ↦ A.charpoly.coeff (n - k)
  have hzero : c 0 = 1 := by
    have h := A.charpoly_monic.leadingCoeff
    rw [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    simpa only [c, Nat.sub_zero] using h
  refine ⟨hzero, ?_, ?_⟩
  · intro k hpos hk
    have hrec := trace_newton_recurrence A hk
    refine ⟨hrec, (eq_div_iff (Nat.cast_ne_zero.mpr (by omega))).mpr ?_⟩
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left hrec)
  · intro d hd0 hd k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hzero_k : k = 0
      · subst k
        exact hd0.trans hzero.symm
      · have hpos : 1 ≤ k := by omega
        have hsum :
            (∑ j ∈ Finset.Icc 1 k, d (k - j) * (A ^ j).trace) =
              ∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlo := (Finset.mem_Icc.mp hj).1
          rw [ih (k - j) (by omega) ((Nat.sub_le k j).trans hk)]
        have hstep := hd k hpos hk
        rw [hsum] at hstep
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hzero_k)
          (add_right_cancel (hstep.trans (trace_newton_recurrence A hk).symm))

end MathLibrary.LinearAlgebra
