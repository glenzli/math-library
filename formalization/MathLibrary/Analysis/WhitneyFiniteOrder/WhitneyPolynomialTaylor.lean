import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Polynomial

private theorem iteratedDeriv_polynomial_eval (Q : Polynomial ℝ) (j : ℕ) :
    iteratedDeriv j Q.eval = ((Polynomial.derivative^[j]) Q).eval := by
  induction j with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ j ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      exact funext (fun x => Polynomial.deriv ((Polynomial.derivative^[j]) Q))

private theorem polynomial_taylor_coeff_eq_iteratedDeriv_div (Q : Polynomial ℝ)
    (b : ℝ) (k : ℕ) :
    (Polynomial.taylor b Q).coeff k = iteratedDeriv k Q.eval b / (k.factorial : ℝ) := by
  have hFact : (k.factorial : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hIterate := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k) Q
  have hEvaluate := congrArg (fun P : Polynomial ℝ => P.eval b) hIterate
  have hMultiply : (k.factorial : ℝ) * (Polynomial.hasseDeriv k Q).eval b =
      iteratedDeriv k Q.eval b := by
    change (k.factorial • Polynomial.hasseDeriv k Q).eval b = _ at hEvaluate
    rw [Polynomial.eval_smul] at hEvaluate
    simpa only [nsmul_eq_mul, iteratedDeriv_polynomial_eval] using hEvaluate
  apply (eq_div_iff hFact).mpr
  rw [Polynomial.taylor_coeff, mul_comm]
  exact hMultiply

/-- The actual real derivative of a polynomial of degree at most `m`
has an exact finite Taylor expansion about any point. -/
theorem iteratedDeriv_polynomial_eval_recenter {Q : Polynomial ℝ} {m j : ℕ}
    (hDegree : Q.natDegree ≤ m) (hj : j ≤ m) (b x : ℝ) :
    iteratedDeriv j Q.eval x =
      ∑ k ∈ Finset.range (m + 1 - j),
        (iteratedDeriv (j + k) Q.eval b / (k.factorial : ℝ)) * (x - b) ^ k := by
  let Qj := (Polynomial.derivative^[j]) Q
  have hQj : Qj.natDegree ≤ m - j :=
    (Polynomial.natDegree_iterate_derivative Q j).trans (Nat.sub_le_sub_right hDegree j)
  have hRange : (Polynomial.taylor b Qj).natDegree < m + 1 - j := by
    rw [Polynomial.natDegree_taylor]
    omega
  have hOrders (k : ℕ) : iteratedDeriv k Qj.eval b = iteratedDeriv (j + k) Q.eval b := by
    rw [iteratedDeriv_polynomial_eval, iteratedDeriv_polynomial_eval]
    dsimp only [Qj]
    rw [Nat.add_comm j k, Function.iterate_add_apply]
  calc
    iteratedDeriv j Q.eval x = Qj.eval x := congrFun (iteratedDeriv_polynomial_eval Q j) x
    _ = (Polynomial.taylor b Qj).eval (x - b) := (Polynomial.taylor_eval_sub b Qj x).symm
    _ = ∑ k ∈ Finset.range (m + 1 - j), (Polynomial.taylor b Qj).coeff k * (x - b) ^ k :=
      Polynomial.eval_eq_sum_range' hRange (x - b)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [polynomial_taylor_coeff_eq_iteratedDeriv_div, hOrders]

/-- The polynomial with the given finite Taylor coefficients at `p`. -/
noncomputable def jetPolynomial (m : ℕ) (f : ℕ → ℝ → ℝ) (p : ℝ) : Polynomial ℝ :=
  Polynomial.taylor (-p)
    (∑ k ∈ Finset.range (m + 1), Polynomial.C (f k p / (k.factorial : ℝ)) * Polynomial.X ^ k)

theorem jetPolynomial_natDegree_le (m : ℕ) (f : ℕ → ℝ → ℝ) (p : ℝ) :
    (jetPolynomial m f p).natDegree ≤ m := by
  rw [jetPolynomial, Polynomial.natDegree_taylor]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- The prescribed jet values are the actual derivatives at the center. -/
theorem iteratedDeriv_jetPolynomial_center {m j : ℕ} (hj : j ≤ m)
    (f : ℕ → ℝ → ℝ) (p : ℝ) :
    iteratedDeriv j (jetPolynomial m f p).eval p = f j p := by
  have hCoeff : (Polynomial.taylor p (jetPolynomial m f p)).coeff j =
      f j p / (j.factorial : ℝ) := by
    rw [jetPolynomial, Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero,
      Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
    · intro k _ hkj
      exact if_neg (Ne.symm hkj)
    · intro hjNot
      exact (hjNot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  have hTaylor := polynomial_taylor_coeff_eq_iteratedDeriv_div (jetPolynomial m f p) p j
  rw [hCoeff] at hTaylor
  exact ((div_left_inj' ((Nat.cast_pos.mpr (Nat.factorial_pos j) : (0 : ℝ) < j.factorial).ne')).mp
    hTaylor).symm

end MathLibrary.Analysis.WhitneyFiniteOrder
