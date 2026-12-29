import MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin.Expansion.Formula

/-! # Exact polynomial examples and end correction for the trapezoidal rule -/

open Polynomial Finset intervalIntegral
open MathLibrary.NumericalAnalysis.Interpolation

namespace MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin

noncomputable section

private theorem polynomial_derivatives (p : ℝ[X]) (m : ℕ) (a b : ℝ) :
    ClosedIntervalDerivatives p.eval (fun k => (derivative^[k] p).eval) m a b := by
  refine ⟨rfl, fun k _ => (derivative^[k] p).continuousOn, ?_⟩
  intro k _ t _
  simpa only [Function.iterate_succ_apply'] using (derivative^[k] p).hasDerivAt t

private theorem b₂_zero : (normalizedBernoulli 2).eval 0 = 1 / 12 := by
  rw [normalizedBernoulli_eval, bernoulliFun_eval_zero, _root_.bernoulli_two]
  norm_num [Nat.factorial]

private theorem b₄_zero : (normalizedBernoulli 4).eval 0 = -1 / 720 := by
  rw [normalizedBernoulli_eval, bernoulliFun_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num [Nat.factorial]

private theorem integrate_reflected (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, f (1 - t)) = ∫ t in (0 : ℝ)..1, f t := by
  have reflection := integral_comp_add_mul f (a := 0) (b := 1) (c := (-1 : ℝ)) (by norm_num) 1
  simpa [sub_eq_add_neg, integral_symm (a := (1 : ℝ)) (b := 0)] using reflection

private theorem normalized_even_first_moment {r : ℕ} (r_pos : 0 < r) (even : Even r) :
    ∫ t in (0 : ℝ)..1, t * (normalizedBernoulli r).eval t = 0 := by
  have reflected := integrate_reflected (fun t => t * (normalizedBernoulli r).eval t)
  simp_rw [normalizedBernoulli_reflection, even.neg_one_pow, one_mul, sub_mul, one_mul] at reflected
  have integrable : IntervalIntegrable (normalizedBernoulli r).eval MeasureTheory.volume 0 1 :=
    (normalizedBernoulli r).continuous.intervalIntegrable 0 1
  have first : IntervalIntegrable (fun t => t * (normalizedBernoulli r).eval t) MeasureTheory.volume 0 1 :=
    (continuous_id.mul (normalizedBernoulli r).continuous).intervalIntegrable 0 1
  have separate := integral_sub integrable first
  have separate' : (∫ t in (0 : ℝ)..1, (normalizedBernoulli r).eval t - t *
      (normalizedBernoulli r).eval t) =
      (∫ t in (0 : ℝ)..1, (normalizedBernoulli r).eval t) -
        ∫ t in (0 : ℝ)..1, t * (normalizedBernoulli r).eval t := separate
  rw [separate', normalizedBernoulli_zero_mean r_pos, zero_sub] at reflected
  linarith

private theorem normalized_even_affine_integral {r : ℕ} (r_pos : 0 < r) (even : Even r) (c m : ℝ) :
    ∫ t in (0 : ℝ)..1, (normalizedBernoulli r).eval t * (c + m * t) = 0 := by
  let f := (normalizedBernoulli r).eval
  have continuous : Continuous f := (normalizedBernoulli r).continuous
  calc
    _ = ∫ t in (0 : ℝ)..1, c * f t + m * (t * f t) := integral_congr fun t _ => by dsimp [f]; ring
    _ = _ := by
      have first : IntervalIntegrable (fun t => c * f t) MeasureTheory.volume 0 1 :=
        (continuous_const.mul continuous).intervalIntegrable _ _
      have second : IntervalIntegrable (fun t => m * (t * f t)) MeasureTheory.volume 0 1 :=
        (continuous_const.mul (continuous_id.mul continuous)).intervalIntegrable _ _
      rw [integral_add first second, integral_const_mul, integral_const_mul]
      change c * (∫ t in (0 : ℝ)..1, (normalizedBernoulli r).eval t) +
        m * (∫ t in (0 : ℝ)..1, t * (normalizedBernoulli r).eval t) = 0
      rw [normalizedBernoulli_zero_mean r_pos, normalized_even_first_moment r_pos even]
      ring

/-- Math Workspace anchor: h-76b0c60db65c794d
Every positive even Bernoulli kernel moment against an affine function vanishes on its own panel. -/
theorem panelBernoulliIntegral_even_affine {r : ℕ} (r_pos : 0 < r) (even : Even r)
    {a b h : ℝ} (positive : 0 < h) (width : b - a = h) (c m : ℝ) :
    panelBernoulliIntegral r a b h (fun x => c + m * x) = 0 := by
  have right : a + h = b := by linarith
  let f := fun x => (normalizedBernoulli r).eval ((x - a) / h) * (c + m * x)
  have substitution := smul_integral_comp_add_mul f (a := 0) (b := 1) h a
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, right] at substitution
  have scaled : (∫ t in (0 : ℝ)..1, f (a + h * t)) = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (normalizedBernoulli r).eval t * ((c + m * a) + (m * h) * t) := by
        apply integral_congr
        intro t _
        have coordinate : ((a + h * t) - a) / h = t := by
          rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ positive.ne']
        dsimp [f]
        rw [coordinate]
        ring
      _ = _ := normalized_even_affine_integral r_pos even _ _
  rw [scaled, mul_zero] at substitution
  exact substitution.symm

private theorem compositeBernoulliIntegral_even_affine {r n : ℕ} (r_pos : 0 < r) (even : Even r)
    {a h : ℝ} (positive : 0 < h) (c m : ℝ) :
    compositeBernoulliIntegral r n a h (fun x => c + m * x) = 0 := by
  apply sum_eq_zero
  intro i _
  apply panelBernoulliIntegral_even_affine r_pos even positive _ c m
  simp only [Simpson.gridPoint, Nat.cast_add, Nat.cast_one]
  ring

/-- Math Workspace anchor: h-956126e18ebdfa8c
For the quintic on `[0,2]`, the fourth-order residual vanishes panel by panel. -/
theorem quintic_trapezoidal_signed_error {n : ℕ} (positive : 0 < n) :
    let h := 2 / (n : ℝ)
    trapezoidal_error (fun x => x ^ 5) n 0 2 = (20 / 3) * h ^ 2 - (1 / 3) * h ^ 4 := by
  intro h
  let p : ℝ[X] := X ^ 5
  let d := fun k => (derivative^[k] p).eval
  have h_pos : 0 < h := div_pos (by norm_num) (Nat.cast_pos.mpr positive)
  have smooth : ClosedIntervalDerivatives (fun x : ℝ => x ^ 5) d (2 * 2) 0 2 := by
    simpa only [p, eval_pow, eval_X] using polynomial_derivatives p (2 * 2) 0 2
  have fourth : d 4 = fun x => 0 + 120 * x := by
    funext x
    norm_num [d, p, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial]
  have no_remainder : compositeBernoulliIntegral 4 n 0 h (d 4) = 0 := by
    rw [fourth]
    exact compositeBernoulliIntegral_even_affine (by decide) (by decide) h_pos 0 120
  have formula := eulerMaclaurin_signed_error (p := 2) (by norm_num : (0 : ℝ) < 2)
    positive (by decide) smooth
  simp only [sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul,
    Nat.reduceAdd, b₂_zero, b₄_zero, ← show h = 2 / (n : ℝ) from rfl, no_remainder, mul_zero] at formula
  rw [formula]
  norm_num [d, p, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial]
  ring

/-- Math Workspace anchor: h-76b0c60db65c794d
The paired solution's one-panel check on the original interval. -/
theorem quintic_single_panel_values :
    (∫ x in (0 : ℝ)..2, x ^ 5) = 32 / 3 ∧
    trapezoidal_integral (fun x => x ^ 5) 1 0 2 = 32 ∧
    trapezoidal_error (fun x => x ^ 5) 1 0 2 = 64 / 3 := by
  have i : (∫ x in (0 : ℝ)..2, x ^ 5) = 32 / 3 := by rw [integral_pow]; norm_num
  have t : trapezoidal_integral (fun x => x ^ 5) 1 0 2 = 32 := by
    rw [trapezoidal_integral_one]
    norm_num
  exact ⟨i, t, by rw [trapezoidal_error, t, i]; norm_num⟩

private theorem quartic_trapezoidal_signed_error {n : ℕ} (positive : 0 < n) :
    let h := 1 / (n : ℝ)
    trapezoidal_error (fun x => x ^ 4) n 0 1 = h ^ 2 / 3 - h ^ 4 / 30 := by
  intro h
  let p : ℝ[X] := X ^ 4
  let d := fun k => (derivative^[k] p).eval
  have h_pos : 0 < h := div_pos (by norm_num) (Nat.cast_pos.mpr positive)
  have smooth : ClosedIntervalDerivatives (fun x : ℝ => x ^ 4) d (2 * 2) 0 1 := by
    simpa only [p, eval_pow, eval_X] using polynomial_derivatives p (2 * 2) 0 1
  have fourth : d 4 = fun x => 24 + 0 * x := by
    funext x
    norm_num [d, p, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self, Nat.factorial]
  have no_remainder : compositeBernoulliIntegral 4 n 0 h (d 4) = 0 := by
    rw [fourth]
    exact compositeBernoulliIntegral_even_affine (by decide) (by decide) h_pos 24 0
  have formula := eulerMaclaurin_signed_error (p := 2) (by norm_num : (0 : ℝ) < 1)
    positive (by decide) smooth
  simp only [sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul,
    Nat.reduceAdd, b₂_zero, b₄_zero, ← show h = 1 / (n : ℝ) from rfl, no_remainder, mul_zero] at formula
  rw [formula]
  norm_num [d, p, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial]
  ring

/-- Math Workspace anchor: h-366e398d23c77856
Only the second-order endpoint term is subtracted from the actual trapezoidal estimate. -/
def quartic_second_order_corrected (n : ℕ) : ℝ :=
  trapezoidal_integral (fun x => x ^ 4) n 0 1 - (1 / (n : ℝ)) ^ 2 / 3

/-- Math Workspace anchor: h-dfb65fc061a58b9b -/
theorem quartic_second_order_corrected_value {n : ℕ} (positive : 0 < n) :
    quartic_second_order_corrected n = (1 / 5 : ℝ) - 1 / (30 * (n : ℝ) ^ 4) := by
  have formula := quartic_trapezoidal_signed_error positive
  dsimp only at formula
  have exact_value : (∫ x in (0 : ℝ)..1, x ^ 4) = 1 / 5 := by
    rw [integral_pow]
    norm_num
  rw [trapezoidal_error, exact_value] at formula
  unfold quartic_second_order_corrected
  rw [div_pow]
  field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr positive.ne'] at formula ⊢
  linarith

/-- Math Workspace anchor: h-dfb65fc061a58b9b
The exact accuracy threshold is five panels and the corrected rule underestimates. -/
theorem quartic_second_order_corrected_accuracy {n : ℕ} (positive : 0 < n) :
    (|quartic_second_order_corrected n - (1 / 5 : ℝ)| ≤ 1 / 10000 ↔ 5 ≤ n) ∧
    quartic_second_order_corrected n < 1 / 5 := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.mpr positive
  have denom : (0 : ℝ) < 30 * (n : ℝ) ^ 4 := by positivity
  have fraction : 0 < (1 : ℝ) / (30 * (n : ℝ) ^ 4) := one_div_pos.mpr denom
  rw [quartic_second_order_corrected_value positive]
  refine ⟨?_, by linarith⟩
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos fraction, div_le_iff₀ denom]
  constructor
  · intro bound
    by_contra! small
    have n_le : (n : ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    have power := pow_le_pow_left₀ n_pos.le n_le 4
    norm_num at power
    linarith
  · intro large
    have n_ge : (5 : ℝ) ≤ n := by exact_mod_cast large
    have power := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) n_ge 4
    norm_num at power
    linarith

/-- Math Workspace anchor: h-dfb65fc061a58b9b -/
theorem quartic_second_order_corrected_five :
    quartic_second_order_corrected 5 = 3749 / 18750 := by
  rw [quartic_second_order_corrected_value (by decide)]
  norm_num

end

end MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin
