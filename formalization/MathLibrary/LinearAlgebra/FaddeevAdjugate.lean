import MathLibrary.LinearAlgebra.FaddeevLeVerrier

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators

private theorem power_smul_sum_succ {S V : Type*} [Semiring S] [AddCommMonoid V]
    [Module S V] (x : S) (f : ℕ → V) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), x ^ (m - k) • f k) =
      x • (∑ k ∈ Finset.range m, x ^ (m - 1 - k) • f k) + f m := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
  refine congrArg (fun v ↦ v + f m) ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt := Finset.mem_range.mp hk
  have hpow : m - k = (m - 1 - k) + 1 := by omega
  rw [hpow, pow_succ', smul_smul]

private theorem map_matrix_smul {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (x : R) (M : Matrix ι ι R) :
    f.mapMatrix (x • M) = f x • f.mapMatrix M :=
  Matrix.map_smul' f x M (map_mul f)

private theorem charmatrix_eq_X_smul_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charmatrix = (X : ℂ[X]) • 1 - (C : ℂ →+* ℂ[X]).mapMatrix A := by
  rw [Matrix.charmatrix, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- Math Workspace anchor: h-7dee655d184bd05d. The Faddeev–LeVerrier matrices
give the adjugate expansion at every complex argument. -/
theorem faddeev_adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate =
      ∑ k ∈ Finset.range n, z ^ (n - 1 - k) • (faddeev_leverrier_state A k).2 := by
  let lift : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ[X] :=
    (C : ℂ →+* ℂ[X]).mapMatrix
  let M (k : ℕ) := lift (faddeev_leverrier_state A k).2
  let R (m : ℕ) := ∑ k ∈ Finset.range m, (X : ℂ[X]) ^ (m - 1 - k) • M k
  let P (m : ℕ) := ∑ k ∈ Finset.range (m + 1), (X : ℂ[X]) ^ (m - k) *
    C (faddeev_leverrier_state A k).1
  have hR (m : ℕ) : R (m + 1) = (X : ℂ[X]) • R m + M m := by
    simpa only [R, Nat.add_sub_cancel] using power_smul_sum_succ (X : ℂ[X]) M m
  have hP (m : ℕ) : P (m + 1) = X * P m + C (faddeev_leverrier_state A (m + 1)).1 := by
    simpa only [P, Nat.add_sub_cancel, smul_eq_mul] using
      power_smul_sum_succ (X : ℂ[X]) (fun k ↦ C (faddeev_leverrier_state A k).1) (m + 1)
  have hM (m : ℕ) : M (m + 1) = lift A * M m + C (faddeev_leverrier_state A (m + 1)).1 • 1 := by
    change lift (A * (faddeev_leverrier_state A m).2 +
      (faddeev_leverrier_state A (m + 1)).1 • 1) = _
    simp only [lift, M, map_add, map_mul, map_matrix_smul, map_one]
  have hcharmatrix : A.charmatrix = (X : ℂ[X]) • 1 - lift A := charmatrix_eq_X_smul_sub A
  have hproduct (m : ℕ) : A.charmatrix * R m = P m • 1 - M m := by
    induction m with
    | zero => simp [R, P, M, lift, faddeev_leverrier_state]
    | succ m ih =>
      rw [hR, mul_add, Matrix.mul_smul, ih, hP, hM, hcharmatrix]
      simp only [sub_mul, Matrix.smul_mul, one_mul, smul_sub, add_smul, smul_smul]
      abel
  obtain ⟨hcoeff, hterminal⟩ := faddeev_leverrier_correct A
  have hPn : P n = A.charpoly := by
    calc
      P n = ∑ k ∈ Finset.range (n + 1), C (A.charpoly.coeff (n - k)) * X ^ (n - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [hcoeff k hkn, mul_comm]
      _ = ∑ j ∈ Finset.range (n + 1), C (A.charpoly.coeff j) * X ^ j := by
        simpa only [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun j ↦ C (A.charpoly.coeff j) * X ^ j) (n + 1)
      _ = A.charpoly := by
        simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
          A.charpoly.as_sum_range_C_mul_X_pow.symm
  have hMn : M n = 0 := by
    simp only [M, hterminal, map_zero]
  have hdenom : A.charmatrix * R n = A.charmatrix * A.charmatrix.adjugate := by
    rw [hproduct, hPn, hMn, sub_zero, Matrix.mul_adjugate, Matrix.charpoly]
  have hpoly : A.charmatrix.adjugate = R n := by
    have hscaled := congrArg (fun B ↦ A.charmatrix.adjugate * B) hdenom
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul] at hscaled
    apply Matrix.ext
    intro i j
    apply mul_left_cancel₀ A.charpoly_monic.ne_zero
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      (congrArg (fun B : Matrix (Fin n) (Fin n) ℂ[X] ↦ B i j) hscaled).symm
  let evaluate : Matrix (Fin n) (Fin n) ℂ[X] →+* Matrix (Fin n) (Fin n) ℂ :=
    (Polynomial.evalRingHom z).mapMatrix
  have heval_lift (B : Matrix (Fin n) (Fin n) ℂ) : evaluate (lift B) = B := by
    apply Matrix.ext
    intro i j
    change (C (B i j)).eval z = B i j
    exact Polynomial.eval_C
  have heval_smul (q : ℂ[X]) (B : Matrix (Fin n) (Fin n) ℂ[X]) :
      evaluate (q • B) = q.eval z • evaluate B :=
    map_matrix_smul (Polynomial.evalRingHom z) q B
  have heval_charmatrix : evaluate A.charmatrix = z • 1 - A := by
    rw [hcharmatrix, map_sub, heval_smul, map_one, Polynomial.eval_X, heval_lift]
  calc
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate =
        evaluate A.charmatrix.adjugate := by
      exact (congrArg Matrix.adjugate heval_charmatrix).symm.trans
        ((Polynomial.evalRingHom z).map_adjugate A.charmatrix).symm
    _ = evaluate (R n) := congrArg evaluate hpoly
    _ = ∑ k ∈ Finset.range n, z ^ (n - 1 - k) • (faddeev_leverrier_state A k).2 := by
      unfold R
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [heval_smul, Polynomial.eval_pow, Polynomial.eval_X, M, heval_lift]

end MathLibrary.LinearAlgebra
