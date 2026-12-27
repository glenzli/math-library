import MathLibrary.LinearAlgebra.SchurForms

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators Matrix

private theorem upper_triangular_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
  rcases lt_or_gt_of_ne hji with hj | hj
  · have hzero : A i j = 0 := hA hj
    rw [hzero, zero_mul]
  · have hzero : B j i = 0 := hB hj
    rw [hzero, mul_zero]

private theorem upper_triangular_pow_diag {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.BlockTriangular id) (k : ℕ) :
    (T ^ k).BlockTriangular id ∧ ∀ i, (T ^ k) i i = (T i i) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨Matrix.blockTriangular_one, fun i ↦ by rw [Matrix.one_apply_eq, pow_zero]⟩
  | succ k ih =>
    rw [pow_succ T k]
    refine ⟨ih.1.mul hT, fun i ↦ ?_⟩
    rw [upper_triangular_mul_diag ih.1 hT, ih.2 i, pow_succ]

/-- Math Workspace anchor: h-99599c26fe22b201. The trace of a complex matrix power
is the sum of the corresponding powers of its characteristic roots, with their
algebraic multiplicities. -/
theorem trace_pow_eq_sum_charpoly_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map fun μ ↦ μ ^ k).sum := by
  obtain ⟨Q, T, hQ, hA, -, hT, h_poly⟩ := complex_schur A
  have h_left : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have h_right : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hpow (m : ℕ) : A ^ m = Q * T ^ m * Qᴴ := by
    induction m with
    | zero => rw [pow_zero, pow_zero, mul_one, h_right]
    | succ m ih =>
      rw [pow_succ, ih, hA, pow_succ]
      calc
        (Q * T ^ m * Qᴴ) * (Q * T * Qᴴ) =
            Q * T ^ m * (Qᴴ * Q) * T * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = Q * (T ^ m * T) * Qᴴ := by simp only [h_left, mul_one, Matrix.mul_assoc]
  have h_roots : A.charpoly.roots = Finset.univ.val.map (fun i ↦ T i i) := by
    have h_ne : (∏ i, (X - C (T i i))) ≠ 0 := by
      rw [← h_poly]
      exact A.charpoly_monic.ne_zero
    rw [h_poly, Polynomial.roots_prod _ _ h_ne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  calc
    (A ^ k).trace = (T ^ k).trace := by rw [hpow, Matrix.trace_mul_cycle, h_left, one_mul]
    _ = ∑ i, (T i i) ^ k := by
      change (∑ i, (T ^ k) i i) = _
      simp only [(upper_triangular_pow_diag hT k).2]
    _ = (A.charpoly.roots.map fun μ ↦ μ ^ k).sum := by
      simp only [h_roots, Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_apply]

end MathLibrary.LinearAlgebra
