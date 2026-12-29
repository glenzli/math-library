import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer power sums and finite differences -/

namespace MathLibrary.ClassicalNumberTheory

open Finset Function Polynomial
open scoped BigOperators Polynomial

/-- The sum of the first `n` positive integers raised to exponent `r`.
Math Workspace anchor: h-1854462fe1eef955 -/
def powerSum (r n : ℕ) : ℚ :=
  ∑ k ∈ range n, ((k : ℚ) + 1) ^ r

/-- The empty power sum is zero. Math Workspace anchor: h-1854462fe1eef955 -/
@[simp] theorem powerSum_empty (r : ℕ) : powerSum r 0 = 0 := by simp [powerSum]

/-- The exponent-zero sum counts its positive bases. Math Workspace anchor: h-1854462fe1eef955 -/
@[simp] theorem powerSum_zeroExponent (n : ℕ) : powerSum 0 n = n := by simp [powerSum]

private theorem powerSum_succ (r n : ℕ) :
    powerSum r (n + 1) = powerSum r n + ((n : ℚ) + 1) ^ r := by
  exact sum_range_succ _ _

/-- Equation (4.1), obtained by summing the binomial expansion of consecutive powers.
Math Workspace anchor: h-58a2058168aee1a2 -/
theorem powerSum_recurrence (r n : ℕ) :
    ((r : ℚ) + 1) * powerSum r n =
      ((n : ℚ) + 1) ^ (r + 1) - 1 -
        ∑ j ∈ range r, ((r + 1).choose j : ℚ) * powerSum j n := by
  have binomial (x : ℚ) :
      (x + 1) ^ (r + 1) - x ^ (r + 1) =
        ((r : ℚ) + 1) * x ^ r + ∑ j ∈ range r, ((r + 1).choose j : ℚ) * x ^ j := by
    rw [add_pow, sum_range_succ, sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_succ_self_right, Nat.cast_succ,
      Nat.cast_zero]
    simp_rw [mul_comm (x ^ _) (_ : ℚ)]
    ring
  have telescope := Finset.sum_range_sub (fun k : ℕ => ((k : ℚ) + 1) ^ (r + 1)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_pow] at telescope
  simp_rw [binomial, sum_add_distrib, ← mul_sum] at telescope
  rw [Finset.sum_comm] at telescope
  simp_rw [← mul_sum] at telescope
  exact eq_sub_of_add_eq (by simpa only [powerSum] using telescope)

private theorem powerSum_one (n : ℕ) : powerSum 1 n = (n : ℚ) * (n + 1) / 2 := by
  have h := Finset.sum_range_id_mul_two (n + 1)
  rw [sum_range_succ'] at h
  simp only [add_zero, Nat.add_sub_cancel] at h
  have hq := congrArg (fun t : ℕ => (t : ℚ)) h
  push_cast at hq
  unfold powerSum
  simp only [pow_one]
  linear_combination hq / 2

private theorem powerSum_two (n : ℕ) :
    powerSum 2 n = (n : ℚ) * (n + 1) * (2 * n + 1) / 6 := by
  have h := powerSum_recurrence 2 n
  norm_num [sum_range_succ, Nat.choose] at h
  rw [powerSum_one] at h
  linear_combination h / 3

/-- The linear and square sums, including their empty sums.
Math Workspace anchor: h-e3ad601f46aa64fa -/
theorem powerSum_linear_and_square (n : ℕ) :
    powerSum 1 n = (n : ℚ) * (n + 1) / 2 ∧
      powerSum 2 n = (n : ℚ) * (n + 1) * (2 * n + 1) / 6 :=
  ⟨powerSum_one n, powerSum_two n⟩

/-- Existence, normalization, degree and leading coefficient of the power-sum polynomial.
Math Workspace anchor: h-0f8914cdfacaaa8b -/
theorem exists_powerSum_polynomial (r : ℕ) :
    ∃ P : ℚ[X], (∀ n : ℕ, P.eval (n : ℚ) = powerSum r n) ∧
      P.natDegree = r + 1 ∧ P.leadingCoeff = 1 / ((r : ℚ) + 1) ∧ P.eval 0 = 0 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    let lower (j : ℕ) : ℚ[X] := if hj : j < r then (ih j hj).choose else 0
    have lower_eval (j : ℕ) (hj : j < r) (n : ℕ) :
        (lower j).eval (n : ℚ) = powerSum j n := by
      simpa [lower, hj] using (ih j hj).choose_spec.1 n
    have lower_degree (j : ℕ) (hj : j < r) : (lower j).natDegree = j + 1 := by
      simpa [lower, hj] using (ih j hj).choose_spec.2.1
    let top : ℚ[X] := (X + 1) ^ (r + 1)
    let tail : ℚ[X] := 1 + ∑ j ∈ range r, C ((r + 1).choose j : ℚ) * lower j
    have htop : top.natDegree = r + 1 := by
      simpa only [top, map_one] using natDegree_pow_X_add_C (r + 1) (1 : ℚ)
    have hmonic : top.Monic := by
      simpa only [top, map_one] using (monic_X_add_C (1 : ℚ)).pow (r + 1)
    have htail : tail.natDegree ≤ r := by
      refine natDegree_add_le_of_degree_le (by simp) ?_
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have hj' := mem_range.mp hj
      exact (natDegree_C_mul_le _ _).trans (by rw [lower_degree j hj']; omega)
    let P := C (1 / ((r : ℚ) + 1)) * (top - tail)
    have hr : (r : ℚ) + 1 ≠ 0 := by positivity
    have hlt : tail.natDegree < top.natDegree := htail.trans_lt (by rw [htop]; omega)
    have hEval (n : ℕ) : P.eval (n : ℚ) = powerSum r n := by
      have hsum :
          (∑ j ∈ range r, ((r + 1).choose j : ℚ) * (lower j).eval (n : ℚ)) =
            ∑ j ∈ range r, ((r + 1).choose j : ℚ) * powerSum j n := by
        exact sum_congr rfl fun j hj => by rw [lower_eval j (mem_range.mp hj)]
      simp only [P, top, tail, eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X,
        eval_one, eval_finset_sum, hsum]
      field_simp [hr]
      linear_combination -(powerSum_recurrence r n)
    refine ⟨P, hEval, ?_, ?_, by simpa using hEval 0⟩
    · dsimp only [P]
      rw [natDegree_C_mul (one_div_ne_zero hr), natDegree_sub_eq_left_of_natDegree_lt hlt, htop]
    · dsimp only [P]
      rw [leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), hmonic.leadingCoeff, mul_one]

/-- The cube sum is the square of the linear sum.
Math Workspace anchor: h-29d71a15b2455f60 -/
theorem powerSum_cubes (n : ℕ) :
    powerSum 3 n = ((n : ℚ) * (n + 1) / 2) ^ 2 ∧ powerSum 3 n = powerSum 1 n ^ 2 := by
  have h := powerSum_recurrence 3 n
  norm_num [sum_range_succ, Nat.choose] at h
  rw [powerSum_one, powerSum_two] at h
  have hcube : powerSum 3 n = ((n : ℚ) * (n + 1) / 2) ^ 2 := by
    linear_combination h / 4
  exact ⟨hcube, by simpa only [powerSum_one] using hcube⟩

/-- The unit forward difference as a polynomial. The sequence operator is Mathlib's `fwdDiff`.
Math Workspace anchor: h-eb681088cca55f16 -/
noncomputable def polynomialForwardDiff (P : ℚ[X]) : ℚ[X] := P.comp (X + 1) - P

/-- Polynomial evaluation commutes with the unit forward difference.
Math Workspace anchor: h-eb681088cca55f16 -/
theorem polynomialForwardDiff_eval (P : ℚ[X]) (x : ℚ) :
    (polynomialForwardDiff P).eval x = fwdDiff 1 P.eval x := by
  simp [polynomialForwardDiff, fwdDiff, eval_comp]

/-- Polynomial evaluation also commutes with iterated differences.
Math Workspace anchor: h-eb681088cca55f16 -/
theorem polynomialForwardDiff_iter_eval (j : ℕ) (P : ℚ[X]) (x : ℚ) :
    (polynomialForwardDiff^[j] P).eval x = ((fwdDiff (1 : ℚ))^[j] P.eval) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [iterate_succ_apply', polynomialForwardDiff_eval, fwdDiff, ih]

/-- The forward difference of a constant is zero. Math Workspace anchor: h-4fa07f44e29f768f -/
@[simp] theorem polynomialForwardDiff_C (c : ℚ) : polynomialForwardDiff (C c) = 0 := by
  simp [polynomialForwardDiff]

/-- The degree-indexed difference, as a constant polynomial.
Math Workspace anchor: h-4fa07f44e29f768f -/
theorem polynomialForwardDiff_iter_top (P : ℚ[X]) :
    polynomialForwardDiff^[P.natDegree] P = C ((P.natDegree.factorial : ℚ) * P.leadingCoeff) := by
  apply Polynomial.funext
  intro x
  rw [polynomialForwardDiff_iter_eval, P.fwdDiff_iter_degree_eq_factorial]
  simp [smul_eq_mul, mul_comm]

/-- Iteration beyond the degree gives the zero polynomial.
Math Workspace anchor: h-4fa07f44e29f768f -/
theorem polynomialForwardDiff_iter_zero_of_lt {P : ℚ[X]} {j : ℕ} (hj : P.natDegree < j) :
    polynomialForwardDiff^[j] P = 0 := by
  apply Polynomial.funext
  intro x
  rw [polynomialForwardDiff_iter_eval, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hj]
  simp

/-- One difference lowers a positive degree by one and multiplies the leading coefficient
by the degree. Math Workspace anchor: h-4fa07f44e29f768f -/
theorem polynomialForwardDiff_degree (P : ℚ[X]) (hP : 0 < P.natDegree) :
    (polynomialForwardDiff P).natDegree = P.natDegree - 1 ∧
      (polynomialForwardDiff P).leadingCoeff = (P.natDegree : ℚ) * P.leadingCoeff := by
  let d := P.natDegree - 1
  have hd : P.natDegree = d + 1 := by omega
  let Q := polynomialForwardDiff P
  have hshift : (X + 1 : ℚ[X]).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ℚ)
  have hmonic : (X + 1 : ℚ[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : ℚ)
  have hcomp : (P.comp (X + 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, hshift, mul_one]
  have htop : Q.coeff P.natDegree = 0 := by
    dsimp only [Q, polynomialForwardDiff]
    rw [coeff_sub, ← hcomp, coeff_natDegree, hcomp, coeff_natDegree,
      leadingCoeff_comp (by rw [hshift]; decide), hmonic.leadingCoeff, one_pow, mul_one, sub_self]
  have hn : Q.natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    by_cases he : i = P.natDegree
    · simpa only [he] using htop
    · have hi' : P.natDegree < i := by omega
      simp only [Q, polynomialForwardDiff, coeff_sub,
        coeff_eq_zero_of_natDegree_lt (by rwa [hcomp]), coeff_eq_zero_of_natDegree_lt hi', sub_zero]
  have hiter : polynomialForwardDiff^[d] Q = C (((d + 1).factorial : ℚ) * P.leadingCoeff) := by
    dsimp only [Q]
    rw [← iterate_succ_apply]
    simpa only [hd, Nat.succ_eq_add_one] using polynomialForwardDiff_iter_top P
  have hnonzero : ((d + 1).factorial : ℚ) * P.leadingCoeff ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (leadingCoeff_ne_zero.mpr (by
      intro he; simp [he] at hP))
  have hdeg : Q.natDegree = d := by
    refine le_antisymm hn (le_of_not_gt fun h => ?_)
    rw [polynomialForwardDiff_iter_zero_of_lt h] at hiter
    exact hnonzero (C_eq_zero.mp hiter.symm)
  have hcoeff : (d.factorial : ℚ) * Q.leadingCoeff = ((d + 1).factorial : ℚ) * P.leadingCoeff := by
    have htopQ := polynomialForwardDiff_iter_top Q
    rw [hdeg, hiter] at htopQ
    exact C_injective htopQ.symm
  refine ⟨hdeg, ?_⟩
  apply mul_left_cancel₀ (a := (d.factorial : ℚ)) (by exact_mod_cast Nat.factorial_ne_zero _)
  rw [hcoeff, hd, Nat.factorial_succ, Nat.cast_mul]
  ring

/-- A nonzero polynomial has a nonzero degree-indexed difference and the next difference is zero.
Math Workspace anchor: h-4fa07f44e29f768f -/
theorem polynomialForwardDiff_iter_last_nonzero {P : ℚ[X]} (hP : P ≠ 0) :
    polynomialForwardDiff^[P.natDegree] P ≠ 0 ∧
      polynomialForwardDiff^[P.natDegree + 1] P = 0 := by
  refine ⟨?_, polynomialForwardDiff_iter_zero_of_lt (Nat.lt_succ_self _)⟩
  rw [polynomialForwardDiff_iter_top, Ne, C_eq_zero]
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (leadingCoeff_ne_zero.mpr hP)

/-- The degree bound makes the evaluations at zero through `d` determining.
Math Workspace anchor: h-29c37011eb8a12b0 -/
theorem eq_of_natDegree_le_of_eval_nat_eq {d : ℕ} {F G : ℚ[X]}
    (hF : F.natDegree ≤ d) (hG : G.natDegree ≤ d)
    (h : ∀ n : ℕ, n ≤ d → F.eval (n : ℚ) = G.eval (n : ℚ)) : F = G := by
  exact Polynomial.eq_of_natDegree_lt_card_of_eval_eq F G
    ((Nat.cast_injective (R := ℚ)).comp Fin.val_injective)
    (fun i : Fin (d + 1) => h i (Nat.le_of_lt_succ i.isLt))
    (by simpa using Nat.lt_succ_of_le (max_le hF hG))

/-- Evaluation on the nonnegative integers determines a rational polynomial.
Math Workspace anchor: h-29c37011eb8a12b0 -/
theorem eq_of_eval_nat_eq {F G : ℚ[X]}
    (h : ∀ n : ℕ, F.eval (n : ℚ) = G.eval (n : ℚ)) : F = G :=
  eq_of_natDegree_le_of_eval_nat_eq (le_max_left _ _) (le_max_right _ _) (fun n _ => h n)

private noncomputable def squarePowerSumPolynomial : ℚ[X] :=
  C (1 / 6) * X * (X + 1) * (C 2 * X + 1)

private theorem squarePowerSumPolynomial_eval (n : ℕ) :
    squarePowerSumPolynomial.eval (n : ℚ) = powerSum 2 n := by
  rw [powerSum_two]
  norm_num [squarePowerSumPolynomial]
  ring

private theorem polynomialForwardDiff_eval_step (F : ℚ[X]) (j : ℕ) (x : ℚ) :
    (polynomialForwardDiff^[j + 1] F).eval x =
      (polynomialForwardDiff^[j] F).eval (x + 1) - (polynomialForwardDiff^[j] F).eval x := by
  rw [← Nat.succ_eq_add_one, iterate_succ_apply', polynomialForwardDiff_eval]
  rfl

private theorem degree_three_of_third_diff {F : ℚ[X]} (hF : F.natDegree ≤ 3)
    {c : ℚ} (hc : c ≠ 0) (h : (polynomialForwardDiff^[3] F).eval 0 = c) :
    F.natDegree = 3 ∧ ∀ x : ℚ, (polynomialForwardDiff^[3] F).eval x = 6 * F.leadingCoeff := by
  have hd : F.natDegree = 3 := by
    refine le_antisymm hF (le_of_not_gt fun hlt => ?_)
    rw [polynomialForwardDiff_iter_zero_of_lt hlt, eval_zero] at h
    exact hc h.symm
  refine ⟨hd, fun x => ?_⟩
  have htop := polynomialForwardDiff_iter_top F
  rw [hd] at htop
  norm_num [htop, Nat.factorial]

/-- Under the cubic bound, the four stated values determine degree, leading coefficient
and next value. Math Workspace anchor: h-fa8186148f2a0bad -/
theorem powerSum_table_cubic {F : ℚ[X]} (hF : F.natDegree ≤ 3)
    (h0 : F.eval 0 = 0) (h1 : F.eval 1 = 1) (h2 : F.eval 2 = 5) (h3 : F.eval 3 = 14) :
    F.natDegree = 3 ∧ F.leadingCoeff = 1 / 3 ∧ F.eval 4 = 30 := by
  have hthird : (polynomialForwardDiff^[3] F).eval 0 = 2 := by
    simp only [polynomialForwardDiff_eval_step F 2, polynomialForwardDiff_eval_step F 1,
      polynomialForwardDiff_eval_step F 0, iterate_zero_apply]
    norm_num [h0, h1, h2, h3]
  obtain ⟨hd, hstep⟩ := degree_three_of_third_diff hF (by norm_num) hthird
  have hl : F.leadingCoeff = 1 / 3 := by
    have h := hstep 0
    rw [hthird] at h
    linear_combination -h / 6
  obtain ⟨P, hp, hpdegree, _⟩ := exists_powerSum_polynomial 2
  have hP : P = squarePowerSumPolynomial :=
    eq_of_eval_nat_eq fun n => (hp n).trans (squarePowerSumPolynomial_eval n).symm
  have he : F = squarePowerSumPolynomial := by
    rw [← hP]
    refine eq_of_natDegree_le_of_eval_nat_eq hF (by simpa using hpdegree.le) ?_
    intro n hn
    rw [hp, powerSum_two]
    interval_cases n <;> norm_num [h0, h1, h2, h3]
  exact ⟨hd, hl, by norm_num [he, squarePowerSumPolynomial]⟩

/-- The same four values can yield a different next value without the degree bound.
Math Workspace anchor: h-fa8186148f2a0bad -/
theorem powerSum_table_counterexample :
    ∃ F G : ℚ[X],
      (∀ n : ℕ, n ≤ 3 → F.eval (n : ℚ) = G.eval (n : ℚ)) ∧
        F.eval 0 = 0 ∧ F.eval 1 = 1 ∧ F.eval 2 = 5 ∧ F.eval 3 = 14 ∧
        F.eval 4 = 30 ∧ G.eval 4 = 54 := by
  refine ⟨squarePowerSumPolynomial, squarePowerSumPolynomial + X * (X - 1) * (X - 2) * (X - 3),
    ?_, ?_⟩
  · intro n hn
    interval_cases n <;> norm_num
  · norm_num [squarePowerSumPolynomial]

/-- A zero initial value and the prescribed polynomial difference characterize a power sum.
Math Workspace anchor: h-23fae79761b193ab -/
theorem powerSum_eq_eval_iff (r : ℕ) (F : ℚ[X]) :
    (∀ n : ℕ, F.eval (n : ℚ) = powerSum r n) ↔
      F.eval 0 = 0 ∧ polynomialForwardDiff F = (X + 1) ^ r := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, eq_of_eval_nat_eq fun n => ?_⟩
    simp only [polynomialForwardDiff_eval, fwdDiff, eval_pow, eval_add, eval_X, eval_one]
    rw [← Nat.cast_succ, h, h, powerSum_succ, add_sub_cancel_left, Nat.cast_succ]
  · rintro ⟨h0, hΔ⟩ n
    have hstep (i : ℕ) : F.eval ((i : ℚ) + 1) - F.eval (i : ℚ) = ((i : ℚ) + 1) ^ r := by
      simpa only [polynomialForwardDiff_eval, fwdDiff, eval_pow, eval_add, eval_X, eval_one]
        using congrArg (fun P : ℚ[X] => P.eval (i : ℚ)) hΔ
    have hs := Finset.sum_range_sub (fun i : ℕ => F.eval (i : ℚ)) n
    simpa only [Nat.cast_succ, Nat.cast_zero, h0, sub_zero, hstep, powerSum] using hs.symm

private noncomputable def cubeSumPolynomial : ℚ[X] := C (1 / 4) * X ^ 2 * (X + 1) ^ 2

private noncomputable def shiftedCubeSumPolynomial : ℚ[X] := C (1 / 4) * X ^ 2 * (X - 1) ^ 2

/-- The two quartics in example 4.10 sum to different endpoints.
Math Workspace anchor: h-71aa810bb9764c0e -/
theorem powerSum_cube_endpoint :
    let A : ℚ[X] := C (1 / 4) * X ^ 2 * (X + 1) ^ 2
    let B : ℚ[X] := C (1 / 4) * X ^ 2 * (X - 1) ^ 2
    A.eval 0 = 0 ∧ B.eval 0 = 0 ∧
      polynomialForwardDiff A = (X + 1) ^ 3 ∧ polynomialForwardDiff B = X ^ 3 ∧
      (∀ n : ℕ, A.eval (n : ℚ) = powerSum 3 n) ∧
      (∀ n : ℕ, B.eval ((n : ℚ) + 1) = powerSum 3 n) ∧ B.eval 1 ≠ powerSum 3 1 := by
  change cubeSumPolynomial.eval 0 = 0 ∧ shiftedCubeSumPolynomial.eval 0 = 0 ∧
    polynomialForwardDiff cubeSumPolynomial = (X + 1) ^ 3 ∧
    polynomialForwardDiff shiftedCubeSumPolynomial = X ^ 3 ∧
    (∀ n : ℕ, cubeSumPolynomial.eval (n : ℚ) = powerSum 3 n) ∧
    (∀ n : ℕ, shiftedCubeSumPolynomial.eval ((n : ℚ) + 1) = powerSum 3 n) ∧
    shiftedCubeSumPolynomial.eval 1 ≠ powerSum 3 1
  have hA : polynomialForwardDiff cubeSumPolynomial = (X + 1) ^ 3 := by
    apply Polynomial.funext
    intro x
    simp only [polynomialForwardDiff_eval, fwdDiff, cubeSumPolynomial, eval_pow, eval_mul,
      eval_add, eval_one, eval_X, eval_C]
    ring
  have hB : polynomialForwardDiff shiftedCubeSumPolynomial = X ^ 3 := by
    apply Polynomial.funext
    intro x
    simp only [polynomialForwardDiff_eval, fwdDiff, shiftedCubeSumPolynomial, eval_pow, eval_mul,
      eval_sub, eval_one, eval_X, eval_C]
    ring
  have hz : cubeSumPolynomial.eval 0 = 0 := by norm_num [cubeSumPolynomial]
  have hsum := (powerSum_eq_eval_iff 3 cubeSumPolynomial).2 ⟨hz, hA⟩
  refine ⟨hz, by norm_num [shiftedCubeSumPolynomial], hA, hB, hsum, ?_, ?_⟩
  · intro n
    rw [← hsum]
    simp only [shiftedCubeSumPolynomial, cubeSumPolynomial, eval_pow, eval_mul, eval_add,
      eval_sub, eval_one, eval_X, eval_C]
    ring
  · norm_num [shiftedCubeSumPolynomial, (powerSum_cubes 1).1]

/-- Exercise 4.1, by expanding each odd square and using the preceding power sums.
Math Workspace anchor: h-5601c595e61bbce4 -/
theorem powerSum_odd_squares (n : ℕ) :
    (∑ k ∈ range n, (2 * ((k : ℚ) + 1) - 1) ^ 2) = n * (4 * (n : ℚ) ^ 2 - 1) / 3 := by
  calc
    _ = 4 * powerSum 2 n - 4 * powerSum 1 n + powerSum 0 n := by
      simp only [powerSum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by rw [powerSum_one, powerSum_two, powerSum_zeroExponent]; ring

private theorem powerSum_four (n : ℕ) :
    powerSum 4 n = (n : ℚ) ^ 5 / 5 + n ^ 4 / 2 + n ^ 3 / 3 - n / 30 := by
  have h := powerSum_recurrence 4 n
  norm_num [sum_range_succ, Nat.choose] at h
  rw [powerSum_one, powerSum_two, (powerSum_cubes n).1] at h
  linear_combination h / 5

/-- Exercise 4.2, from the fifth-power difference, with the polynomial degree and leading term.
Math Workspace anchor: h-03fcf6b2f9c5110c -/
theorem powerSum_fourth_polynomial :
    let P : ℚ[X] := C (1 / 5) * X ^ 5 + C (1 / 2) * X ^ 4 + C (1 / 3) * X ^ 3 - C (1 / 30) * X
    (∀ n : ℕ, P.eval (n : ℚ) = powerSum 4 n) ∧ P.natDegree = 5 ∧ P.leadingCoeff = 1 / 5 := by
  dsimp only
  obtain ⟨P, hP, hd, hl, _⟩ := exists_powerSum_polynomial 4
  have he :
      (C (1 / 5) * X ^ 5 + C (1 / 2) * X ^ 4 + C (1 / 3) * X ^ 3 - C (1 / 30) * X : ℚ[X]) = P := by
    apply eq_of_eval_nat_eq
    intro n
    rw [hP, powerSum_four]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub]
    ring
  rw [he]
  exact ⟨hP, by simpa using hd, by norm_num at hl ⊢; exact hl⟩

/-- Exercise 4.3. Extend the difference table with its constant third difference.
Math Workspace anchor: h-1444f8c3ab3f2750 -/
theorem powerSum_exercise_cubic_table {F : ℚ[X]} (hF : F.natDegree ≤ 3)
    (h0 : F.eval 0 = 2) (h1 : F.eval 1 = 4) (h2 : F.eval 2 = 10) (h3 : F.eval 3 = 26) :
    F.natDegree = 3 ∧ F.leadingCoeff = 1 ∧ F.eval 4 = 58 := by
  let D (j : ℕ) (x : ℚ) := (polynomialForwardDiff^[j] F).eval x
  have step (j : ℕ) (x : ℚ) : D (j + 1) x = D j (x + 1) - D j x := by
    exact polynomialForwardDiff_eval_step F j x
  have ha0 : D 1 0 = 2 := by rw [step 0]; norm_num [D, h0, h1]
  have ha1 : D 1 1 = 6 := by rw [step 0]; norm_num [D, h1, h2]
  have ha2 : D 1 2 = 16 := by rw [step 0]; norm_num [D, h2, h3]
  have hb0 : D 2 0 = 4 := by rw [step 1]; norm_num [ha0, ha1]
  have hb1 : D 2 1 = 10 := by rw [step 1]; norm_num [ha1, ha2]
  have hc0 : D 3 0 = 6 := by rw [step 2]; norm_num [hb0, hb1]
  obtain ⟨hd, hc⟩ : F.natDegree = 3 ∧ ∀ x : ℚ, D 3 x = 6 * F.leadingCoeff :=
    degree_three_of_third_diff hF (by norm_num) hc0
  have hl : F.leadingCoeff = 1 := by
    have hh := hc 0
    rw [hc0] at hh
    linear_combination -hh / 6
  have hb2 : D 2 2 = 16 := by
    have h := (step 2 1).symm
    norm_num [hb1, hc, hl] at h
    linear_combination h
  have ha3 : D 1 3 = 32 := by
    have h := (step 1 2).symm
    norm_num [hb2, ha2] at h
    linear_combination h
  refine ⟨hd, hl, ?_⟩
  have h := (step 0 3).symm
  norm_num [ha3, D, h3] at h
  linear_combination h

private theorem sum_squares_before (n : ℕ) :
    (∑ j ∈ range n, (j : ℚ) ^ 2) = ((n : ℚ) - 1) * n * (2 * n - 1) / 6 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Nat.cast_succ]
    change powerSum 2 n = _
    rw [powerSum_two]
    ring

/-- The family of sequences in exercise 4.4, parametrized by their initial difference.
Math Workspace anchor: h-73aea1dd021d358f -/
def cubicDifferenceSequence (c : ℚ) (n : ℕ) : ℚ :=
  2 + c * n + ((n : ℚ) - 1) * n * (2 * n - 1) / 6

private theorem cubicDifferenceSequence_diff (c : ℚ) (n : ℕ) :
    fwdDiff 1 (cubicDifferenceSequence c) n = c + (n : ℚ) ^ 2 := by
  simp only [fwdDiff, cubicDifferenceSequence, Nat.cast_succ]
  ring

/-- Exercise 4.4 with the first value prescribed and the second value free.
Math Workspace anchor: h-73aea1dd021d358f -/
theorem powerSum_exercise_second_difference (a : ℕ → ℚ) :
    (a 0 = 2 ∧ ∀ n : ℕ, fwdDiff 1 (fwdDiff 1 a) n = 2 * (n : ℚ) + 1) ↔
      ∃ c : ℚ, ∀ n : ℕ, a n = cubicDifferenceSequence c n := by
  constructor
  · rintro ⟨h0, hdiff⟩
    let c := fwdDiff 1 a 0
    have hfirst (n : ℕ) : fwdDiff 1 a n = c + (n : ℚ) ^ 2 := by
      have hsum (i : ℕ) :
          fwdDiff 1 (fwdDiff 1 a) i = ((i + 1 : ℕ) : ℚ) ^ 2 - (i : ℚ) ^ 2 := by
        rw [hdiff, Nat.cast_succ]
        ring
      have h := Finset.sum_range_sub (fwdDiff 1 a) n
      change (∑ i ∈ range n, fwdDiff 1 (fwdDiff 1 a) i) = fwdDiff 1 a n - c at h
      rw [sum_congr rfl (fun i _ => hsum i), Finset.sum_range_sub (fun i : ℕ => (i : ℚ) ^ 2)] at h
      norm_num at h
      linear_combination -h
    refine ⟨c, fun n => ?_⟩
    have h := Finset.sum_range_sub a n
    change (∑ i ∈ range n, fwdDiff 1 a i) = a n - a 0 at h
    simp only [hfirst, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_squares_before, h0] at h
    unfold cubicDifferenceSequence
    linear_combination -h
  · rintro ⟨c, hc⟩
    have he : a = cubicDifferenceSequence c := funext hc
    rw [he]
    refine ⟨by norm_num [cubicDifferenceSequence], fun n => ?_⟩
    change fwdDiff 1 (cubicDifferenceSequence c) (n + 1) -
      fwdDiff 1 (cubicDifferenceSequence c) n = 2 * (n : ℚ) + 1
    simp only [cubicDifferenceSequence_diff, Nat.cast_succ]
    ring

/-- Fixing the second value in exercise 4.4 fixes the parameter at three.
Math Workspace anchor: h-73aea1dd021d358f -/
theorem powerSum_exercise_second_difference_fixed (a : ℕ → ℚ) (h0 : a 0 = 2) (h1 : a 1 = 5)
    (hdiff : ∀ n : ℕ, fwdDiff 1 (fwdDiff 1 a) n = 2 * (n : ℚ) + 1) :
    ∀ n : ℕ, a n = cubicDifferenceSequence 3 n := by
  obtain ⟨c, hc⟩ := (powerSum_exercise_second_difference a).1 ⟨h0, hdiff⟩
  have h := hc 1
  norm_num [h1, cubicDifferenceSequence] at h
  have h' : c = 3 := by linear_combination -h
  simpa only [h'] using hc

/-- Exercise 4.5 for positive exponents, by applying the difference test to the reflection.
Math Workspace anchor: h-24134c561908653e -/
theorem powerSum_reflection {r : ℕ} (hr : 0 < r) {P : ℚ[X]}
    (hP : ∀ n : ℕ, P.eval (n : ℚ) = powerSum r n) :
    P.comp (-X - 1) = C ((-1 : ℚ) ^ (r + 1)) * P := by
  obtain ⟨hzero, hdiff⟩ := (powerSum_eq_eval_iff r P).1 hP
  have step (x : ℚ) : P.eval (x + 1) - P.eval x = (x + 1) ^ r := by
    simpa only [polynomialForwardDiff_eval, fwdDiff, eval_pow, eval_add, eval_X, eval_one]
      using congrArg (fun F : ℚ[X] => F.eval x) hdiff
  have hneg : P.eval (-1) = 0 := by
    have h := step (-1)
    simpa [zero_pow hr.ne', hzero] using h
  let s : ℚ := (-1) ^ (r + 1)
  let Q : ℚ[X] := C s * P.comp (-X - 1)
  have hQ (x : ℚ) : Q.eval x = s * P.eval (-x - 1) := by
    simp [Q, eval_comp]
  have hprod : s * (-1 : ℚ) ^ r = -1 := by
    dsimp only [s]
    rw [pow_succ', mul_assoc, ← mul_pow]
    norm_num
  have hQzero : Q.eval 0 = 0 := by rw [hQ, neg_zero, zero_sub, hneg, mul_zero]
  have hQstep : polynomialForwardDiff Q = (X + 1) ^ r := by
    apply Polynomial.funext
    intro x
    simp only [polynomialForwardDiff_eval, fwdDiff, hQ, eval_pow, eval_add, eval_X, eval_one]
    rw [show -(x + 1) - 1 = -x - 2 by ring]
    have h := step (-x - 2)
    rw [show -x - 2 + 1 = -x - 1 by ring] at h
    calc
      _ = -(s * (P.eval (-x - 1) - P.eval (-x - 2))) := by ring
      _ = (x + 1) ^ r := by
        rw [h, show -x - 1 = -1 * (x + 1) by ring, mul_pow, ← mul_assoc, hprod]
        ring
  have he : Q = P :=
    eq_of_eval_nat_eq fun n => ((powerSum_eq_eval_iff r Q).2 ⟨hQzero, hQstep⟩ n).trans (hP n).symm
  have hs : s * s = 1 := by
    dsimp only [s]
    rw [← mul_pow]
    norm_num
  apply Polynomial.funext
  intro x
  have h : s * P.eval (-x - 1) = P.eval x := (hQ x).symm.trans (congrArg (fun F => F.eval x) he)
  simp only [eval_comp, eval_sub, eval_neg, eval_X, eval_one, eval_mul, eval_C]
  rw [← h, ← mul_assoc, hs, one_mul]

/-- The exponent-zero polynomial is `X` and fails the reflection identity.
Math Workspace anchor: h-24134c561908653e -/
theorem powerSum_reflection_zero_fails {P : ℚ[X]}
    (hP : ∀ n : ℕ, P.eval (n : ℚ) = powerSum 0 n) :
    P = X ∧ P.comp (-X - 1) ≠ C ((-1 : ℚ) ^ (0 + 1 : ℕ)) * P := by
  have he : P = X := eq_of_eval_nat_eq fun n => by simp [hP]
  refine ⟨he, fun h => ?_⟩
  have h0 := congrArg (fun F : ℚ[X] => F.eval 0) h
  norm_num [he, eval_comp] at h0

end MathLibrary.ClassicalNumberTheory
