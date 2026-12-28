import MathLibrary.LinearAlgebra.TraceNewtonCoefficients
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Polynomial

/-- Vanishing of all positive power traces before the matrix dimension, with nonzero final
trace, yields the stated binomial characteristic polynomial and an eigenbasis.
Math Workspace anchor: h-0aaf21df90459941 -/
theorem exercise_199_5_first_nonzero_power_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → k < n → (A ^ k).trace = 0) (hLast : (A ^ n).trace ≠ 0) :
    A.charpoly = X ^ n - C ((A ^ n).trace / (n : ℂ)) ∧ IsUnit A ∧ A.charpoly.Separable ∧
      ∃ μ : Fin n → ℂ, Function.Injective μ ∧
        (∀ z, A.charpoly.IsRoot z ↔ z ∈ Set.range μ) ∧
        ∃ v : Module.Basis (Fin n) ℂ (Fin n → ℂ), ∀ i, A.toLin' (v i) = μ i • v i := by
  classical
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    exact hLast (by simp [Matrix.trace])
  have hn1 : 1 ≤ n := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let c (k : ℕ) := A.charpoly.coeff (n - k)
  obtain ⟨hc0, hrec, _⟩ := trace_newton_coefficients A
  change c 0 = 1 at hc0
  change (∀ k : ℕ, 1 ≤ k → k ≤ n →
    (k : ℂ) * c k + ∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace = 0 ∧
      c k = -(∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace) / (k : ℂ)) at hrec
  have hMiddle (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) : c k = 0 := by
    have hSum : (∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjBounds := Finset.mem_Icc.mp hj
      rw [hEarly j hjBounds.1 (hjBounds.2.trans_lt hkn), mul_zero]
    rw [(hrec k hk1 hkn.le).2, hSum, neg_zero, zero_div]
  have hnSum : (∑ j ∈ Finset.Icc 1 n, c (n - j) * (A ^ j).trace) = (A ^ n).trace := by
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, hc0, one_mul]
    · intro j hj hjn
      have hjBounds := Finset.mem_Icc.mp hj
      rw [hEarly j hjBounds.1 (lt_of_le_of_ne hjBounds.2 hjn), mul_zero]
    · intro hnNot
      exact (hnNot (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)).elim
  let a : ℂ := (A ^ n).trace / (n : ℂ)
  have ha : a ≠ 0 := div_ne_zero hLast hnC
  have hConst : A.charpoly.coeff 0 = -a := by
    simpa only [c, a, Nat.sub_self, hnSum, neg_div] using (hrec n hn1 le_rfl).2
  have hDegree : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hPoly : A.charpoly = X ^ n - C a := by
    ext k
    rw [coeff_sub, coeff_X_pow, coeff_C]
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa only [if_neg hn0.symm, if_pos rfl, zero_sub] using hConst
    rcases eq_or_ne k n with rfl | hkn
    · simpa only [c, Nat.sub_zero, if_pos rfl, if_neg hk0, sub_zero] using hc0
    rw [if_neg hkn, if_neg hk0, sub_zero]
    by_cases hklt : k < n
    · have hs : n - (n - k) = k := by omega
      simpa only [c, hs] using hMiddle (n - k) (by omega) (by omega)
    · apply coeff_eq_zero_of_natDegree_lt
      omega
  have hInv : IsUnit A := by
    apply spectrum.isUnit_of_zero_notMem ℂ
    intro h
    have hz : A.charpoly.eval 0 = 0 := (Matrix.mem_spectrum_iff_isRoot_charpoly.mp h)
    rw [hPoly, eval_sub, eval_pow, eval_X, eval_C, zero_pow hn0, zero_sub, neg_eq_zero] at hz
    exact ha hz
  have hSep : A.charpoly.Separable := hPoly ▸ separable_X_pow_sub_C a hnC ha
  let roots := A.charpoly.roots.toFinset
  have hSplit : A.charpoly.Splits := IsAlgClosed.splits _
  have hCard : Fintype.card roots = n := by
    rw [Fintype.card_coe]
    change A.charpoly.roots.toFinset.card = n
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hSep), ← hSplit.natDegree_eq_card_roots, hDegree]
  let e : Fin n ≃ roots := (Fintype.equivFinOfCardEq hCard).symm
  let μ (i : Fin n) : ℂ := (e i).val
  have hInjective : Function.Injective μ := fun _ _ h => e.injective (Subtype.ext h)
  have hRoots (z : ℂ) : A.charpoly.IsRoot z ↔ z ∈ Set.range μ := by
    rw [← Polynomial.mem_roots A.charpoly_monic.ne_zero, ← Multiset.mem_toFinset]
    change z ∈ roots ↔ z ∈ Set.range μ
    constructor
    · intro hz
      refine ⟨e.symm ⟨z, hz⟩, ?_⟩
      change (e (e.symm ⟨z, hz⟩)).val = z
      rw [Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      exact (e i).property
  let T : Module.End ℂ (Fin n → ℂ) := A.toLin'
  have hEigen (i : Fin n) : T.HasEigenvalue (μ i) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly T _).mpr
    simpa only [T, Matrix.charpoly_toLin'] using (hRoots (μ i)).mpr ⟨i, rfl⟩
  choose v hv using fun i => (hEigen i).exists_hasEigenvector
  have hIndependent := T.eigenvectors_linearIndependent' μ hInjective v hv
  have hSpan := hIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := Module.Basis.mk hIndependent hSpan.ge
  refine ⟨hPoly, hInv, hSep, μ, hInjective, hRoots, b, fun i => ?_⟩
  simpa [b] using (hv i).apply_eq_smul

end MathLibrary.LinearAlgebra
