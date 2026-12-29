import MathLibrary.NumericalAnalysis.Quadrature.Romberg.Expansion.FixedColumn
import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Error.Composite

/-! # The two first-column guarantees of exercise 10.4 -/

open Set Finset Polynomial intervalIntegral MeasureTheory
open MathLibrary.NumericalAnalysis.Interpolation
open MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin

namespace MathLibrary.NumericalAnalysis.Quadrature.Romberg

noncomputable section

private theorem normalized_b₄_formula (x : ℝ) :
    (normalizedBernoulli 4).eval x = x ^ 2 * (1 - x) ^ 2 / 24 - 1 / 720 := by
  have three : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have four : _root_.bernoulli 4 = -1 / 30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).trans bernoulli'_four
  rw [normalizedBernoulli_eval, bernoulliFun, Polynomial.bernoulli_def]
  norm_num [sum_range_succ, Nat.choose, three, four, Nat.factorial, Polynomial.eval_monomial,
    Polynomial.map_monomial, Polynomial.eval_add, Polynomial.map_add]
  ring

/-- Math Workspace anchor: h-af1664e5e67db6fe
Both endpoint values of the range are attained by the actual normalized fourth kernel. -/
theorem normalizedBernoulli_four_range :
    (normalizedBernoulli 4).eval '' Set.Icc (0 : ℝ) 1 = Set.Icc (-1 / 720) (7 / 5760) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have product_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have product_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have square_le := pow_le_pow_left₀ product_nonneg product_le 2
    change (normalizedBernoulli 4).eval x ∈ Set.Icc (-1 / 720) (7 / 5760)
    rw [normalized_b₄_formula, ← mul_pow]
    constructor
    · nlinarith [sq_nonneg (x * (1 - x))]
    · linarith
  · have lo : (normalizedBernoulli 4).eval 0 = -1 / 720 := by norm_num [normalized_b₄_formula]
    have hi : (normalizedBernoulli 4).eval (1 / 2) = 7 / 5760 := by norm_num [normalized_b₄_formula]
    rw [← lo, ← hi]
    exact isPreconnected_Icc.intermediate_value
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      (normalizedBernoulli 4).continuousOn

/-- Math Workspace anchor: h-af1664e5e67db6fe
The fourth kernel attains its largest absolute value at zero. -/
theorem bernoulliSupNorm_four : bernoulliSupNorm 4 = 1 / 720 := by
  let F := (normalizedBernoulli 4).toContinuousMapOn (Set.Icc (0 : ℝ) 1)
  change ‖F‖ = _
  apply le_antisymm
  · apply (F.norm_le (by norm_num)).mpr
    intro x
    have hx : (normalizedBernoulli 4).eval (x : ℝ) ∈
        (normalizedBernoulli 4).eval '' Set.Icc (0 : ℝ) 1 := Set.mem_image_of_mem _ x.property
    rw [normalizedBernoulli_four_range] at hx
    change |(normalizedBernoulli 4).eval (x : ℝ)| ≤ _
    exact abs_le.mpr ⟨by linarith only [hx.1], hx.2.trans (by norm_num)⟩
  · have bound := F.norm_coe_le_norm ⟨0, by norm_num⟩
    change |(normalizedBernoulli 4).eval 0| ≤ ‖F‖ at bound
    simpa [normalized_b₄_formula] using bound

/-- Math Workspace anchor: h-811caa42fc6a1635
The actual pair of trapezoidal weights and the fourth-order norm give the stated `K₁`. -/
theorem first_column_K_one :
    (|(normalizedBernoulli 4).eval 0| + bernoulliSupNorm 4) *
      (|(4 / 3 : ℝ)| + |(-1 / 3 : ℝ)| * (4 : ℝ) ^ 2) = 1 / 54 := by
  rw [bernoulliSupNorm_four, normalized_b₄_formula]
  norm_num

private theorem first_column_trapezoids (f : ℝ → ℝ) (a b : ℝ) (r : ℕ) :
    trapezoidalEntry f 1 a b r 1 =
      (4 * trapezoidal_integral f (2 ^ r) a b - trapezoidal_integral f (2 ^ (r - 1)) a b) / 3 := by
  norm_num [trapezoidalEntry, entry]

private theorem row_panels (r : ℕ) (valid : 1 ≤ r) : (2 : ℕ) ^ r = 2 * 2 ^ (r - 1) := by
  have exponent : r - 1 + 1 = r := Nat.sub_add_cancel valid
  conv_lhs => rw [← exponent, pow_succ, Nat.mul_comm]

/-- Math Workspace anchor: h-af1664e5e67db6fe
The first column is the composite Simpson rule on the same actual finer grid. -/
theorem first_column_is_simpson (f : ℝ → ℝ) (a b : ℝ) {r : ℕ} (valid : 1 ≤ r) :
    trapezoidalEntry f 1 a b r 1 = Simpson.simpsonComposite f (2 ^ (r - 1)) a b := by
  rw [first_column_trapezoids, Simpson.simpsonComposite_from_trapezoids f a b (by positivity),
    row_panels r valid]

private theorem base_grid_higher_error {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (smooth : ClosedIntervalDerivatives f d 4 0 1)
    (bound : ∀ x ∈ Set.Icc 0 1, |d 4 x| ≤ 1) (r : ℕ) :
    |endpointCoefficient d 0 1 1 * dyadicStep 0 1 1 r ^ 4 + baseRemainder d 0 1 1 2 r| ≤
      dyadicStep 0 1 1 r ^ 4 / 360 := by
  let h := dyadicStep 0 1 1 r
  have h_pos : 0 < h := dyadicStep_pos (by norm_num) (by decide) r
  have h_four : 0 ≤ h ^ 4 := pow_nonneg h_pos.le _
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) (smooth.continuous 3 (by decide)) (smooth.next 3 (by decide))
    ((smooth.continuous 4 le_rfl).intervalIntegrable_of_Icc (by norm_num))
  have integrand (x : ℝ) (hx : x ∈ Set.uIoc (0 : ℝ) 1) : ‖d 4 x‖ ≤ 1 := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact bound x (Set.Ioc_subset_Icc_self hx)
  have norm_integral := intervalIntegral.norm_integral_le_of_norm_le_const integrand
  rw [F, Real.norm_eq_abs] at norm_integral
  norm_num at norm_integral
  have endpoint : |endpointCoefficient d 0 1 1| ≤ 1 / 720 := by
    unfold endpointCoefficient
    change |(normalizedBernoulli 4).eval 0 * (d 3 1 - d 3 0)| ≤ _
    rw [abs_mul]
    have value : |(normalizedBernoulli 4).eval 0| = 1 / 720 := by norm_num [normalized_b₄_formula]
    rw [value]
    exact mul_le_of_le_one_right (by norm_num) norm_integral
  let high : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t => d 4 t, continuousOn_iff_continuous_restrict.mp (smooth.continuous 4 le_rfl)⟩
  have high_le : ‖high‖ ≤ 1 := (high.norm_le zero_le_one).mpr fun t => bound t t.property
  have remainder : |baseRemainder d 0 1 1 2 r| ≤ (1 / 720) * h ^ 4 := by
    have bounds := eulerMaclaurin_remainder_bounds (n := 1 * 2 ^ r) (p := 2)
      (by norm_num : (0 : ℝ) < 1) (by positivity) (by decide) smooth
    have uniform : |baseRemainder d 0 1 1 2 r| ≤ (1 - 0) * bernoulliSupNorm 4 * h ^ 4 * ‖high‖ :=
      bounds.1
    rw [bernoulliSupNorm_four, sub_zero, one_mul] at uniform
    exact uniform.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) h_four) high_le)
  change |endpointCoefficient d 0 1 1 * h ^ 4 + baseRemainder d 0 1 1 2 r| ≤ h ^ 4 / 360
  calc
    _ ≤ |endpointCoefficient d 0 1 1 * h ^ 4| + |baseRemainder d 0 1 1 2 r| := abs_add_le _ _
    _ ≤ (1 / 720) * h ^ 4 + (1 / 720) * h ^ 4 := by
      rw [abs_mul, abs_of_nonneg h_four]
      exact add_le_add (mul_le_mul_of_nonneg_right endpoint h_four) remainder
    _ = _ := by ring

/-- Math Workspace anchor: h-811caa42fc6a1635
Applying equation (10.6) in column one gives the bound `h^4/54` for the real formula. -/
theorem first_column_euler_bound {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {r : ℕ} (valid : 1 ≤ r)
    (smooth : ClosedIntervalDerivatives f d 4 0 1) (bound : ∀ x ∈ Set.Icc 0 1, |d 4 x| ≤ 1) :
    |trapezoidalEntry f 1 0 1 r 1 - ∫ x in (0 : ℝ)..1, f x| ≤ dyadicStep 0 1 1 r ^ 4 / 54 := by
  let h := dyadicStep 0 1 1
  let E := fun s => endpointCoefficient d 0 1 1 * h s ^ 4 + baseRemainder d 0 1 1 2 s
  have base (s : ℕ) : trapezoidal_error f (1 * 2 ^ s) 0 1 =
      endpointCoefficient d 0 1 0 * h s ^ 2 + E s := by
    rw [eulerMaclaurin_signed_error (p := 2) (by norm_num : (0 : ℝ) < 1) (by positivity) (by decide) smooth]
    simp only [dyadicStep, h, E, endpointCoefficient, baseRemainder, sum_range_succ,
      sum_range_zero, zero_add, Nat.reduceMul, Nat.reduceAdd]
    ring
  have previous := dyadicStep_succ 0 1 1 (r - 1)
  rw [Nat.sub_add_cancel valid] at previous
  have extrapolated :
      trapezoidalEntry f 1 0 1 r 1 - (∫ x in (0 : ℝ)..1, f x) = (4 * E r - E (r - 1)) / 3 := by
    rw [trapezoidalEntry_sub_integral, funext base]
    norm_num [entry]
    change h (r - 1) = 2 * h r at previous
    rw [previous]
    ring
  have fine : |E r| ≤ h r ^ 4 / 360 := base_grid_higher_error smooth bound r
  have coarse : |E (r - 1)| ≤ (2 * h r) ^ 4 / 360 := by
    change h (r - 1) = 2 * h r at previous
    have b : |E (r - 1)| ≤ h (r - 1) ^ 4 / 360 := base_grid_higher_error smooth bound (r - 1)
    rwa [previous] at b
  rw [extrapolated, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ (4 * |E r| + |E (r - 1)|) / 3 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] using
        norm_sub_le (4 * E r) (E (r - 1))
    _ ≤ (4 * (h r ^ 4 / 360) + (2 * h r) ^ 4 / 360) / 3 :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left fine (by norm_num)) coarse) (by norm_num)
    _ = _ := by dsimp only [h]; ring

/-- Math Workspace anchor: h-af1664e5e67db6fe
The Simpson-specific fourth-derivative bound applies to the identical table entry. -/
theorem first_column_simpson_bound {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {r : ℕ} (valid : 1 ≤ r)
    (smooth : ClosedIntervalDerivatives f d 4 0 1) (bound : ∀ x ∈ Set.Icc 0 1, |d 4 x| ≤ 1) :
    |trapezoidalEntry f 1 0 1 r 1 - ∫ x in (0 : ℝ)..1, f x| ≤ dyadicStep 0 1 1 r ^ 4 / 180 := by
  have c₀ : ContinuousOn f (Set.Icc 0 1) := smooth.value ▸ smooth.continuous 0 (by decide)
  have next₀ : ∀ x ∈ Set.Ioo 0 1, HasDerivAt f (d 1 x) x := by
    simpa only [smooth.value] using smooth.next 0 (by decide)
  have smooth' : Simpson.C4OnInterval f (d 1) (d 2) (d 3) (d 4) 0 1 :=
    ⟨c₀, smooth.continuous 1 (by decide), smooth.continuous 2 (by decide),
      smooth.continuous 3 (by decide), smooth.continuous 4 (by decide),
      next₀, smooth.next 1 (by decide), smooth.next 2 (by decide), smooth.next 3 (by decide)⟩
  have step : Simpson.smallStep 0 1 (2 ^ (r - 1)) = dyadicStep 0 1 1 r := by
    simp only [Simpson.smallStep, dyadicStep, one_mul, row_panels r valid, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨y, hy, _, estimate⟩ :=
    Simpson.simpsonComposite_max_error (m := 2 ^ (r - 1)) (by norm_num) (by positivity) smooth'
  have coef : 0 ≤ dyadicStep 0 1 1 r ^ 4 / 180 :=
    div_nonneg (pow_nonneg (dyadicStep_pos (by norm_num) (by decide) r).le _) (by norm_num)
  rw [step, sub_zero, one_mul] at estimate
  have total := estimate.trans (mul_le_of_le_one_right coef (bound y hy))
  rw [first_column_is_simpson f 0 1 valid, abs_sub_comm]
  exact total

private theorem bound_order_iff (C : ℝ) (C_pos : 0 < C) (n r : ℕ) (n_pos : 0 < n)
    (before : ((2 : ℝ) ^ (n - 1)) ^ 4 < 40000 / C)
    (after : (40000 : ℝ) / C ≤ ((2 : ℝ) ^ n) ^ 4) :
    dyadicStep 0 1 1 r ^ 4 / C ≤ 1 / 40000 ↔ n ≤ r := by
  have all_powers : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos (by norm_num) _
  have reciprocal : dyadicStep 0 1 1 r ^ 4 / C = 1 / (C * ((2 : ℝ) ^ r) ^ 4) := by
    simp only [dyadicStep, one_mul, sub_zero, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
    ring
  rw [reciprocal, div_le_iff₀ (mul_pos C_pos (pow_pos all_powers _))]
  constructor
  · intro enough
    by_contra! small
    have monotone : ((2 : ℝ) ^ r) ^ 4 ≤ ((2 : ℝ) ^ (n - 1)) ^ 4 :=
      pow_le_pow_left₀ (pow_nonneg (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (by omega)) _
    have below := monotone.trans_lt before
    rw [lt_div_iff₀ C_pos] at below
    linarith
  · intro large
    have monotone : ((2 : ℝ) ^ n) ^ 4 ≤ ((2 : ℝ) ^ r) ^ 4 :=
      pow_le_pow_left₀ (pow_nonneg (by norm_num) _) (pow_le_pow_right₀ (by norm_num) large) _
    have above := after.trans monotone
    rw [div_le_iff₀ C_pos] at above
    linarith

/-- Math Workspace anchor: h-811caa42fc6a1635
The least valid rows certified by the two explicit bounds are three and two. -/
theorem two_first_column_thresholds (r : ℕ) :
    (dyadicStep 0 1 1 r ^ 4 / 54 ≤ 1 / 40000 ↔ 3 ≤ r) ∧
    (dyadicStep 0 1 1 r ^ 4 / 180 ≤ 1 / 40000 ↔ 2 ≤ r) := by
  exact ⟨bound_order_iff 54 (by norm_num) 3 r (by decide) (by norm_num) (by norm_num),
    bound_order_iff 180 (by norm_num) 2 r (by decide) (by norm_num) (by norm_num)⟩

end

end MathLibrary.NumericalAnalysis.Quadrature.Romberg
