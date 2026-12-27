import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

set_option autoImplicit false

open scoped BigOperators Polynomial
open Polynomial

namespace MathLibrary.Topology.KTheoryInterpolation

variable {R ι : Type*} [CommRing R] [UniqueFactorizationMonoid R]

/-- Math Workspace anchor: h-2afcc0e7905605bc Newton 修正的环内系数.
One Newton correction has a coefficient in the original ring. -/
theorem exists_newton_correction (s : Finset ι) (w u : ι → R) (j : ι) (p : R[X])
    (h_eval : ∀ i ∈ s, p.eval (w i) = u i)
    (h_edge : ∀ i ∈ s, w j - w i ∣ u j - u i)
    (h_relPrime : (s : Set ι).Pairwise (fun i k => IsRelPrime (w j - w i) (w j - w k))) :
    ∃ a : R,
      (∏ i ∈ s, (w j - w i)) * a = u j - p.eval (w j) ∧
      (∀ i ∈ s, (p + C a * ∏ k ∈ s, (X - C (w k))).eval (w i) = u i) ∧
      (p + C a * ∏ k ∈ s, (X - C (w k))).eval (w j) = u j := by
  have h_dvd : (∏ i ∈ s, (w j - w i)) ∣ u j - p.eval (w j) := by
    apply Finset.prod_dvd_of_isRelPrime h_relPrime
    intro i hi
    have h_diff := sub_dvd_eval_sub (w j) (w i) p
    rw [h_eval i hi] at h_diff
    have h_sub := dvd_sub (h_edge i hi) h_diff
    have h_residual : (u j - u i) - (p.eval (w j) - u i) = u j - p.eval (w j) := by ring
    rwa [h_residual] at h_sub
  obtain ⟨a, ha⟩ := h_dvd
  have eval_product (i : ι) :
      (∏ k ∈ s, (X - C (w k))).eval (w i) = ∏ k ∈ s, (w i - w k) := by
    simp [eval_prod]
  refine ⟨a, ha.symm, ?_, ?_⟩
  · intro i hi
    have h_zero : (∏ k ∈ s, (w i - w k)) = 0 :=
      Finset.prod_eq_zero hi (sub_self _)
    simp [eval_product, h_zero, h_eval i hi]
  · rw [eval_add, eval_mul, eval_C, eval_product, mul_comm a, ← ha]
    ring

/-- Math Workspace anchor: h-8fec9cdf0ebb07f4 边同余刻画环内求值像.
Characterize the image of polynomial evaluation by edge divisibility. -/
theorem exists_eval_iff_edge_dvd [IsDomain R] (s : Finset ι) (w u : ι → R)
    (h_relPrime : ∀ j ∈ s, ((s : Set ι) \ {j}).Pairwise
      (fun i k => IsRelPrime (w j - w i) (w j - w k))) :
    (∃ p : R[X], p.degree < ↑s.card ∧ ∀ i ∈ s, p.eval (w i) = u i) ↔
      ∀ j ∈ s, ∀ i ∈ s, i ≠ j → w j - w i ∣ u j - u i := by
  classical
  constructor
  · rintro ⟨p, -, h_eval⟩ j hj i hi -
    rw [← h_eval j hj, ← h_eval i hi]
    exact sub_dvd_eval_sub (w j) (w i) p
  · induction s using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨0, by simp, by simp⟩
    | @insert j s hj ih =>
        intro h_edge
        have mem_insert {i : ι} (hi : i ∈ s) : i ∈ insert j s :=
          Finset.mem_insert_of_mem hi
        have h_old : ∀ k ∈ s, ((s : Set ι) \ {k}).Pairwise
            (fun i l => IsRelPrime (w k - w i) (w k - w l)) := by
          intro k hk
          apply (h_relPrime k (mem_insert hk)).mono
          intro i hi
          change i ∈ insert j s ∧ i ∉ ({k} : Set ι)
          exact ⟨mem_insert hi.1, hi.2⟩
        obtain ⟨p, h_deg, h_eval⟩ := ih h_old
          (fun k hk i hi h_ne => h_edge k (mem_insert hk) i (mem_insert hi) h_ne)
        have h_ne {i : ι} (hi : i ∈ s) : i ≠ j := fun h => hj (h ▸ hi)
        have h_pair : (s : Set ι).Pairwise
            (fun i k => IsRelPrime (w j - w i) (w j - w k)) := by
          apply (h_relPrime j (Finset.mem_insert_self j s)).mono
          intro i hi
          change i ∈ insert j s ∧ i ∉ ({j} : Set ι)
          exact ⟨mem_insert hi, h_ne hi⟩
        obtain ⟨a, -, h_keep, h_new⟩ := exists_newton_correction s w u j p h_eval
          (fun i hi => h_edge j (Finset.mem_insert_self j s) i (mem_insert hi) (h_ne hi))
          h_pair
        let q : R[X] := ∏ k ∈ s, (X - C (w k))
        have h_q : q.degree ≤ ↑s.card := by
          calc
            q.degree ≤ ∑ k ∈ s, ((X - C (w k)) : R[X]).degree := degree_prod_le _ _
            _ = ↑s.card := by simp
        have h_correction : (C a * q).degree ≤ ↑s.card := by
          simpa using degree_mul_le_of_le (p := C a) (q := q) degree_C_le h_q
        refine ⟨p + C a * q, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          exact (degree_add_le_of_degree_le h_deg.le h_correction).trans_lt
            (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h_new
          · exact h_keep i hi

end MathLibrary.Topology.KTheoryInterpolation
