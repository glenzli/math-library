import MathLibrary.NumericalAnalysis.Quadrature.Romberg.Expansion.FixedColumn
import MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin.Examples.Polynomials

/-! # Exact Romberg errors for the two polynomial exercises -/

open Polynomial Finset intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin
open MathLibrary.NumericalAnalysis.Quadrature.Gaussian (Rule)

namespace MathLibrary.NumericalAnalysis.Quadrature.Romberg

noncomputable section

private def derivatives (P : ℝ[X]) (k : ℕ) : ℝ → ℝ := (derivative^[k] P).eval

private theorem normalized_b₂_at_zero : (normalizedBernoulli 2).eval 0 = 1 / 12 := by
  rw [normalizedBernoulli_eval, bernoulliFun_eval_zero, _root_.bernoulli_two]
  norm_num [Nat.factorial]

private theorem normalized_b₄_at_zero : (normalizedBernoulli 4).eval 0 = -1 / 720 := by
  rw [normalizedBernoulli_eval, bernoulliFun_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num [Nat.factorial]

private theorem normalized_b₆_at_zero : (normalizedBernoulli 6).eval 0 = 1 / 30240 := by
  have five : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have six : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    norm_num [sum_range_succ, Nat.choose, five]
  rw [normalizedBernoulli_eval, bernoulliFun_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide), six]
  norm_num [Nat.factorial]

private theorem polynomial_column_from_endpoints {r j p : ℕ} (positive : 0 < p) (valid : j ≤ r)
    (P : ℝ[X]) {c : ℝ} (constant : derivatives P (2 * p) = fun _ => c) :
    trapezoidalEntry P.eval 1 0 1 r j - (∫ x in (0 : ℝ)..1, P.eval x) =
      ∑ k ∈ (range p).filter (fun k => j ≤ k), endpointCoefficient (derivatives P) 0 1 k *
        columnMultiplier j (k + 1) * dyadicStep 0 1 1 r ^ (2 * k + 2) := by
  have residual : baseRemainder (derivatives P) 0 1 1 p = fun _ => 0 := by
    funext s
    let h := dyadicStep 0 1 1 s
    have h_pos : 0 < h := dyadicStep_pos (by norm_num) (by decide) s
    have moment : compositeBernoulliIntegral (2 * p) (1 * 2 ^ s) 0 h (fun _ => c) = 0 := by
      unfold compositeBernoulliIntegral
      apply sum_eq_zero
      intro i _
      have width : Simpson.gridPoint 0 h (i + 1) - Simpson.gridPoint 0 h i = h := by
        simp only [Simpson.gridPoint, Nat.cast_add, Nat.cast_one]
        ring
      simpa only [zero_mul, add_zero] using
        (panelBernoulliIntegral_even_affine (by omega : 0 < 2 * p) ⟨p, by omega⟩ h_pos width c 0)
    change (-(h ^ (2 * p) * compositeBernoulliIntegral (2 * p) (1 * 2 ^ s) 0 h (derivatives P (2 * p)))) = 0
    rw [constant, moment, mul_zero, neg_zero]
  have formula := fixedColumn_error_decomposition (by norm_num : (0 : ℝ) < 1) (by decide : 0 < (1 : ℕ))
    positive valid (polynomial_derivative_chain P (2 * p) 0 1)
  change _ = _ + entry (baseRemainder (derivatives P) 0 1 1 p) r j at formula
  simpa only [residual, entry_const, add_zero] using formula

private def sextic : ℝ[X] := X ^ 6

private theorem sextic_coefficients :
    endpointCoefficient (derivatives sextic) 0 1 0 = 1 / 2 ∧
    endpointCoefficient (derivatives sextic) 0 1 1 = -1 / 6 ∧
    endpointCoefficient (derivatives sextic) 0 1 2 = 1 / 42 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [derivatives, sextic, endpointCoefficient, normalized_b₂_at_zero,
      normalized_b₄_at_zero, normalized_b₆_at_zero, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial]

private theorem sextic_column (r j : ℕ) (valid : j ≤ r) :
    trapezoidalEntry (fun x => x ^ 6) 1 0 1 r j - (∫ x in (0 : ℝ)..1, x ^ 6) =
      ∑ k ∈ (range 3).filter (fun k => j ≤ k), endpointCoefficient (derivatives sextic) 0 1 k *
        columnMultiplier j (k + 1) * dyadicStep 0 1 1 r ^ (2 * k + 2) := by
  have highest : derivatives sextic (2 * 3) = fun _ => 720 := by
    funext x
    norm_num [derivatives, sextic, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self, Nat.factorial]
  simpa only [sextic, eval_pow, eval_X] using
    polynomial_column_from_endpoints (p := 3) (by decide) valid sextic highest

/-- Math Workspace anchor: h-7123e7b045fec3f8
The exact signed three-term endpoint expansion for the sextic. -/
theorem sextic_trapezoidal_expansion (r : ℕ) :
    let h := dyadicStep 0 1 1 r
    trapezoidalEntry (fun x => x ^ 6) 1 0 1 r 0 - (∫ x in (0 : ℝ)..1, x ^ 6) =
      h ^ 2 / 2 - h ^ 4 / 6 + h ^ 6 / 42 := by
  intro h
  obtain ⟨c₂, c₄, c₆⟩ := sextic_coefficients
  rw [sextic_column r 0 (Nat.zero_le r)]
  have all : (range 3).filter (fun k => 0 ≤ k) = range 3 := by simp
  rw [all]
  norm_num [sum_range_succ, columnMultiplier, c₂, c₄, c₆, h]
  ring

/-- Math Workspace anchor: h-43e232cfd3c894ed
The two extrapolations leave precisely `64` times the sixth-order term. -/
theorem sextic_second_column_error {r : ℕ} (valid : 2 ≤ r) :
    trapezoidalEntry (fun x => x ^ 6) 1 0 1 r 2 - (∫ x in (0 : ℝ)..1, x ^ 6) =
      (32 / 21) * dyadicStep 0 1 1 r ^ 6 := by
  have survivors : (range 3).filter (fun k => 2 ≤ k) = {2} := by
    ext k
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  rw [sextic_column r 2 valid, survivors, sum_singleton, sextic_coefficients.2.2]
  norm_num [columnMultiplier, prod_range_succ]

/-- Math Workspace anchor: h-7123e7b045fec3f8
The asymptotic route here gives an exact value on row two. -/
theorem sextic_row_two_from_remainder :
    trapezoidalEntry (fun x => x ^ 6) 1 0 1 2 2 = 55 / 384 := by
  have error := sextic_second_column_error (r := 2) (by decide)
  rw [integral_pow] at error
  norm_num [dyadicStep] at error
  linarith

/-- Math Workspace anchor: h-7123e7b045fec3f8
Direct use of the same five physical nodes gives the same value. -/
theorem sextic_row_two_from_samples :
    trapezoidalEntry (fun x => x ^ 6) 1 0 1 2 2 = 55 / 384 := by
  rw [trapezoidalEntry_two_two_nodes]
  simp only [Rule.eval, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((2 * ((1 - 0) / 4) / 45) * 7 : ℝ) * 0 ^ 6 +
    ((2 * ((1 - 0) / 4) / 45 * 32) * (0 + (1 - 0) / 4) ^ 6 +
      ((2 * ((1 - 0) / 4) / 45 * 12) * (0 + 2 * ((1 - 0) / 4)) ^ 6 +
        ((2 * ((1 - 0) / 4) / 45 * 32) * (0 + 3 * ((1 - 0) / 4)) ^ 6 +
          (2 * ((1 - 0) / 4) / 45 * 7) * 1 ^ 6))) = _
  norm_num

/-- The quartic data with vanishing second-order endpoint coefficient. -/
def cancelledQuartic (x : ℝ) : ℝ := x ^ 4 - 2 * x ^ 2

private def quartic : ℝ[X] := X ^ 4 - C 2 * X ^ 2

private theorem quartic_coefficients :
    endpointCoefficient (derivatives quartic) 0 1 0 = 0 ∧
    endpointCoefficient (derivatives quartic) 0 1 1 = -1 / 30 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [derivatives, quartic, endpointCoefficient, normalized_b₂_at_zero, normalized_b₄_at_zero,
      iterate_derivative_sub, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial]

private theorem quartic_column (r j : ℕ) (valid : j ≤ r) :
    trapezoidalEntry cancelledQuartic 1 0 1 r j - (∫ x in (0 : ℝ)..1, cancelledQuartic x) =
      ∑ k ∈ (range 2).filter (fun k => j ≤ k), endpointCoefficient (derivatives quartic) 0 1 k *
        columnMultiplier j (k + 1) * dyadicStep 0 1 1 r ^ (2 * k + 2) := by
  have highest : derivatives quartic (2 * 2) = fun _ => 24 := by
    funext x
    norm_num [derivatives, quartic, iterate_derivative_sub, iterate_derivative_C_mul,
      iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial, Nat.factorial]
  simpa only [quartic, eval_sub, eval_mul, eval_C, eval_pow, eval_X, cancelledQuartic] using
    polynomial_column_from_endpoints (p := 2) (by decide) valid quartic highest

/-- Math Workspace anchor: h-d53236acf12bd734 -/
theorem cancelledQuartic_base_error (r : ℕ) :
    trapezoidalEntry cancelledQuartic 1 0 1 r 0 - (∫ x in (0 : ℝ)..1, cancelledQuartic x) =
      -(dyadicStep 0 1 1 r ^ 4 / 30) := by
  rw [quartic_column r 0 (Nat.zero_le r)]
  have all : (range 2).filter (fun k => 0 ≤ k) = range 2 := by simp
  rw [all]
  norm_num [sum_range_succ, columnMultiplier, quartic_coefficients.1, quartic_coefficients.2]
  ring

/-- Math Workspace anchor: h-d53236acf12bd734 -/
theorem cancelledQuartic_first_error {r : ℕ} (valid : 1 ≤ r) :
    trapezoidalEntry cancelledQuartic 1 0 1 r 1 - (∫ x in (0 : ℝ)..1, cancelledQuartic x) =
      (2 / 15) * dyadicStep 0 1 1 r ^ 4 := by
  have survivors : (range 2).filter (fun k => 1 ≤ k) = {1} := by
    ext k
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  rw [quartic_column r 1 valid, survivors, sum_singleton, quartic_coefficients.2]
  norm_num [columnMultiplier, prod_range_succ]

/-- Math Workspace anchor: h-a3b6bcc487b34c26
The difference estimate is five times the true base error. -/
theorem cancelledQuartic_difference_ratio {r : ℕ} (valid : 1 ≤ r) :
    (|trapezoidalEntry cancelledQuartic 1 0 1 r 0 -
        trapezoidalEntry cancelledQuartic 1 0 1 (r - 1) 0| / 3) /
      |trapezoidalEntry cancelledQuartic 1 0 1 r 0 -
        (∫ x in (0 : ℝ)..1, cancelledQuartic x)| = 5 := by
  let h := dyadicStep 0 1 1 r
  have pos : 0 < h := dyadicStep_pos (by norm_num) (by decide) r
  have old_step := dyadicStep_succ 0 1 1 (r - 1)
  rw [Nat.sub_add_cancel valid] at old_step
  have fine_error := cancelledQuartic_base_error r
  have coarse_error := cancelledQuartic_base_error (r - 1)
  rw [old_step] at coarse_error
  have difference : trapezoidalEntry cancelledQuartic 1 0 1 r 0 -
      trapezoidalEntry cancelledQuartic 1 0 1 (r - 1) 0 = h ^ 4 / 2 := by
    dsimp [h]
    linear_combination fine_error - coarse_error
  rw [difference, fine_error, abs_neg, abs_of_nonneg (by positivity : 0 ≤ h ^ 4 / 2),
    abs_of_nonneg (show 0 ≤ dyadicStep 0 1 1 r ^ 4 / 30 from by change 0 ≤ h ^ 4 / 30; positivity)]
  change (h ^ 4 / 2 / 3) / (h ^ 4 / 30) = 5
  field_simp [pos.ne']
  norm_num

/-- Math Workspace anchor: h-a3b6bcc487b34c26
The first extrapolation is an overestimate of four times the absolute base error. -/
theorem cancelledQuartic_first_overshoot {r : ℕ} (valid : 1 ≤ r) :
    let I := ∫ x in (0 : ℝ)..1, cancelledQuartic x
    I < trapezoidalEntry cancelledQuartic 1 0 1 r 1 ∧
    |trapezoidalEntry cancelledQuartic 1 0 1 r 1 - I| =
      4 * |trapezoidalEntry cancelledQuartic 1 0 1 r 0 - I| := by
  intro I
  have pos : 0 < dyadicStep 0 1 1 r := dyadicStep_pos (by norm_num) (by decide) r
  have first : trapezoidalEntry cancelledQuartic 1 0 1 r 1 - I =
      (2 / 15) * dyadicStep 0 1 1 r ^ 4 := cancelledQuartic_first_error valid
  have base : trapezoidalEntry cancelledQuartic 1 0 1 r 0 - I =
      -(dyadicStep 0 1 1 r ^ 4 / 30) := cancelledQuartic_base_error r
  refine ⟨sub_pos.mp (by rw [first]; positivity), ?_⟩
  rw [first, base, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (2 / 15) * dyadicStep 0 1 1 r ^ 4),
    abs_of_nonneg (by positivity : 0 ≤ dyadicStep 0 1 1 r ^ 4 / 30)]
  ring

end

end MathLibrary.NumericalAnalysis.Quadrature.Romberg
