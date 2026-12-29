import MathLibrary.NumericalAnalysis.Quadrature.Periodic.RandomPhase.Moments
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exact periodic trapezoidal errors for the Poisson kernel -/

open Complex Filter MeasureTheory
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

/-- The real Poisson kernel in the example. -/
def poissonKernel (r t : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2)

private def poissonFactor (r : ℝ) (z : ℂ) : ℂ :=
  1 - (r : ℂ) * Complex.exp (z * I)

/-- Its complex extension in factored form. -/
def poissonExtension (r : ℝ) (z : ℂ) : ℂ :=
  (1 - (r : ℂ) ^ 2) / (poissonFactor r z * poissonFactor r (-z))

private theorem exp_mode_pair (z : ℂ) :
    Complex.exp (z * I) * Complex.exp ((-z) * I) = 1 := by
  rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]

private theorem poisson_factorization (r : ℝ) (z : ℂ) :
    poissonFactor r z * poissonFactor r (-z) = 1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2 := by
  unfold poissonFactor Complex.cos
  rw [show -z * I = -(z * I) by ring]
  have modes : Complex.exp (z * I) * Complex.exp (-(z * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ring_nf
  linear_combination ((r : ℂ) ^ 2) * modes

private theorem poissonExtension_real (r t : ℝ) :
    poissonExtension r (t : ℂ) = (poissonKernel r t : ℂ) := by
  rw [poissonExtension, poisson_factorization, poissonKernel, ← Complex.ofReal_cos]
  push_cast
  rfl

/-- The proposed Fourier coefficients of the kernel. -/
def poissonCoefficient (r : ℝ) (k : ℤ) : ℂ :=
  ((r ^ k.natAbs : ℝ) : ℂ)

theorem summable_poissonCoefficient {r : ℝ} (hr : 0 < r) (r_small : r < 1) :
    Summable (fun k => ‖poissonCoefficient r k‖) := by
  have h := summable_geometric_of_lt_one hr.le r_small
  apply Summable.of_nat_of_neg
  · simpa [poissonCoefficient, abs_of_nonneg (pow_nonneg hr.le _)] using h
  · simpa [poissonCoefficient, abs_of_nonneg (pow_nonneg hr.le _)] using h

private theorem mode_mul_nat (k : ℤ) (n : ℕ) (t : ℝ) :
    fourierMode (k * (n : ℤ)) t = fourierMode k t ^ n := by
  simp only [fourierMode, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem poisson_term_nat (r t : ℝ) (n : ℕ) :
    poissonCoefficient r (n : ℤ) * fourierMode (n : ℤ) t =
      ((r : ℂ) * fourierMode 1 t) ^ n := by
  have mode := mode_mul_nat 1 n t
  rw [one_mul] at mode
  rw [mode, mul_pow]
  simp [poissonCoefficient]

private theorem poisson_term_neg (r t : ℝ) (n : ℕ) :
    poissonCoefficient r (-(n : ℤ)) * fourierMode (-(n : ℤ)) t =
      ((r : ℂ) * fourierMode (-1) t) ^ n := by
  have mode := mode_mul_nat (-1) n t
  rw [neg_one_mul] at mode
  rw [mode, mul_pow]
  simp [poissonCoefficient]

private theorem mode_factor_pos (t : ℝ) :
    fourierMode 1 t = Complex.exp ((t : ℂ) * I) := by simp [fourierMode]

private theorem mode_factor_neg (t : ℝ) :
    fourierMode (-1) t = Complex.exp ((-(t : ℂ)) * I) := by simp [fourierMode]

private theorem geom_pair (a b : ℂ) (ha : a ≠ 1) (hb : b ≠ 1) :
    (1 - a)⁻¹ + (1 - b)⁻¹ - 1 = (1 - a * b) / ((1 - a) * (1 - b)) := by
  field_simp [sub_ne_zero.mpr ha.symm, sub_ne_zero.mpr hb.symm]
  ring

/-- Math Workspace anchor: h-95aa49fd60484b57
The actual rational function has the stated absolutely convergent Fourier representation. -/
theorem poissonKernel_fourier_series {r : ℝ} (hr : 0 < r) (r_small : r < 1) (t : ℝ) :
    (poissonKernel r t : ℂ) = ∑' k : ℤ, poissonCoefficient r k * fourierMode k t := by
  let a := (r : ℂ) * fourierMode 1 t
  let b := (r : ℂ) * fourierMode (-1) t
  have ha : ‖a‖ < 1 := by
    simpa [a, norm_fourierMode, abs_of_pos hr] using r_small
  have hb : ‖b‖ < 1 := by
    simpa [b, norm_fourierMode, abs_of_pos hr] using r_small
  have hane : a ≠ 1 := fun h => by simp [h] at ha
  have hbne : b ≠ 1 := fun h => by simp [h] at hb
  have harmonics := Summable.tsum_of_nat_of_neg (f := fun k : ℤ =>
    poissonCoefficient r k * fourierMode k t)
    (by simpa only [poisson_term_nat, a] using summable_geometric_of_norm_lt_one ha)
    (by simpa only [poisson_term_neg, b] using summable_geometric_of_norm_lt_one hb)
  simp_rw [poisson_term_nat, poisson_term_neg, ← show a = (r : ℂ) * fourierMode 1 t from rfl,
    ← show b = (r : ℂ) * fourierMode (-1) t from rfl] at harmonics
  rw [harmonics, tsum_geometric_of_norm_lt_one ha, tsum_geometric_of_norm_lt_one hb,
    show poissonCoefficient r 0 * fourierMode 0 t = 1 by simp [poissonCoefficient, fourierMode],
    geom_pair a b hane hbne, ← poissonExtension_real]
  have product : a * b = (r : ℂ) ^ 2 := by
    dsimp only [a, b]
    rw [mode_factor_pos, mode_factor_neg, mul_mul_mul_comm, exp_mode_pair, mul_one, pow_two]
  rw [product, poissonExtension]
  simp only [poissonFactor, a, b, mode_factor_pos, mode_factor_neg]

/-- Math Workspace anchor: h-95aa49fd60484b57
The coefficients of the Poisson kernel are its actual period integrals against the modes. -/
theorem poissonKernel_fourier_coefficient {r : ℝ} (hr : 0 < r) (r_small : r < 1) (k : ℤ) :
    fourierCoefficient (fun t : ℝ => (poissonKernel r t : ℂ)) k = poissonCoefficient r k := by
  letI : Fact (0 < gridPeriod 1) := ⟨gridPeriod_positive (by decide)⟩
  let G : C(AddCircle (gridPeriod 1), ℂ) := circleSynthesis (poissonCoefficient r)
  have coeff : fourierCoeff G k = poissonCoefficient r k :=
    circleSynthesis_coefficient (summable_poissonCoefficient hr r_small) k
  have traced (x : ℝ) : G (x : AddCircle (gridPeriod 1)) = (poissonKernel r x : ℂ) := by
    rw [show G = circleSynthesis (poissonCoefficient r) from rfl,
      circleSynthesis_apply (summable_poissonCoefficient hr r_small),
      poissonKernel_fourier_series hr r_small]
    simp_rw [grid_fourier 1 (by decide), Nat.cast_one, mul_one]
  rw [← coeff, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, fourierCoefficient, complexPeriodMean]
  simp_rw [traced, grid_fourier 1 (by decide), Nat.cast_one, mul_one, smul_eq_mul,
    mul_comm (fourierMode (-k) _)]
  change (∫ t in (0 : ℝ)..(2 * Real.pi), (poissonKernel r t : ℂ) * fourierMode (-k) t) /
      ((2 * Real.pi : ℝ) : ℂ) =
    (1 / gridPeriod 1 : ℝ) • (∫ t in (0 : ℝ)..gridPeriod 1,
      (poissonKernel r t : ℂ) * fourierMode (-k) t)
  simp only [gridPeriod, Nat.cast_one, div_one]
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div, div_eq_inv_mul]

/-- Math Workspace anchor: h-95aa49fd60484b57
The normalized period integral is one. -/
theorem poissonKernel_periodMean {r : ℝ} (hr : 0 < r) (small : r < 1) :
    complexPeriodMean (fun t : ℝ => (poissonKernel r t : ℂ)) = 1 := by
  rw [← fourierCoefficient_zero, poissonKernel_fourier_coefficient hr small]
  simp [poissonCoefficient]

private theorem poissonKernel_shift {r : ℝ} (hr : 0 < r) (small : r < 1) {N : ℕ}
    (positive : 0 < N) (θ : ℝ) :
    periodicError N (fun x => (poissonKernel r x : ℂ)) θ =
      (poissonKernel (r ^ N) ((N : ℝ) * θ) : ℂ) - 1 := by
  let f := fun x : ℝ => (poissonKernel r x : ℂ)
  have coeff (k : ℤ) : fourierCoefficient f k = poissonCoefficient r k :=
    poissonKernel_fourier_coefficient hr small k
  have absolute : Summable (fun k => ‖fourierCoefficient f k‖) := by
    simp_rw [coeff]
    exact summable_poissonCoefficient hr small
  have represents (t : ℝ) : f t = ∑' k : ℤ, fourierCoefficient f k * fourierMode k t := by
    simp_rw [coeff]
    exact poissonKernel_fourier_series hr small t
  have scaling (k : ℤ) :
      poissonCoefficient r (k * (N : ℤ)) * fourierMode (k * (N : ℤ)) θ =
        poissonCoefficient (r ^ N) k * fourierMode k ((N : ℝ) * θ) := by
    have modes : fourierMode (k * (N : ℤ)) θ = fourierMode k ((N : ℝ) * θ) := by
      simp only [fourierMode, Int.cast_mul, Int.cast_natCast, mul_assoc]
    rw [modes, poissonCoefficient, poissonCoefficient, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.mul_comm k.natAbs N, pow_mul]
  change complexSampleMean N f θ - complexPeriodMean f = _
  rw [absolute_fourier_aliasing positive θ absolute represents]
  simp_rw [coeff, scaling]
  let q := r ^ N
  have q_pos : 0 < q := pow_pos hr N
  have q_small : q < 1 := pow_lt_one₀ hr.le small positive.ne'
  rw [poissonKernel_fourier_series q_pos q_small]
  let g := fun k : ℤ => poissonCoefficient (r ^ N) k * fourierMode k ((N : ℝ) * θ)
  have g_sum : Summable g := by
    apply Summable.of_norm
    simpa only [g, norm_mul, norm_fourierMode, mul_one] using summable_poissonCoefficient q_pos q_small
  have split := g_sum.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  have zero : g 0 = 1 := by simp [g, poissonCoefficient, fourierMode]
  rw [Finset.sum_singleton, zero] at split
  change (∑' k : {k : ℤ // k ≠ 0}, g k.val) = (∑' k : ℤ, g k) - 1
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm, ← split]
  congr 1
  exact tsum_congr_subtype g (fun _ => (not_congr Finset.mem_singleton).symm)

private theorem poisson_zero_scalar {q : ℝ} (small : q < 1) :
    poissonKernel q 0 - 1 = 2 * q / (1 - q) := by
  have hn : 1 - q ≠ 0 := (sub_pos.mpr small).ne'
  have denom : 1 - 2 * q * Real.cos 0 + q ^ 2 = (1 - q) ^ 2 := by rw [Real.cos_zero]; ring
  rw [poissonKernel, denom]
  field_simp [hn]
  ring

private theorem poisson_quarter_scalar (q : ℝ) :
    poissonKernel q (Real.pi / 2) - 1 = -2 * q ^ 2 / (1 + q ^ 2) := by
  rw [poissonKernel, Real.cos_pi_div_two, mul_zero, sub_zero]
  have hn : (1 + q ^ 2) ≠ 0 := by positivity
  field_simp [hn]
  ring

/-- Math Workspace anchor: h-95aa49fd60484b57
The unshifted error is the stated positive geometric fraction. -/
theorem poissonKernel_zero_error {r : ℝ} (hr : 0 < r) (small : r < 1) {N : ℕ}
    (positive : 0 < N) :
    periodicError N (fun x => (poissonKernel r x : ℂ)) 0 =
      ((2 * r ^ N / (1 - r ^ N) : ℝ) : ℂ) := by
  rw [poissonKernel_shift hr small positive, mul_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact congrArg (fun q : ℝ => (q : ℂ))
    (poisson_zero_scalar (pow_lt_one₀ hr.le small positive.ne'))

/-- Math Workspace anchor: h-fee71039295edba4
The exact quarter-grid error for the original rational integrand. -/
theorem poissonKernel_quarter_error {r : ℝ} (hr : 0 < r) (small : r < 1) {N : ℕ}
    (positive : 0 < N) :
    periodicError N (fun x => (poissonKernel r x : ℂ)) (Real.pi / (2 * (N : ℝ))) =
      ((-2 * r ^ (2 * N) / (1 + r ^ (2 * N)) : ℝ) : ℂ) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have phase : (N : ℝ) * (Real.pi / (2 * (N : ℝ))) = Real.pi / 2 := by field_simp [hn]
  rw [poissonKernel_shift hr small positive, phase, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    poisson_quarter_scalar, ← pow_mul, mul_comm N 2]

/-- Math Workspace anchor: h-cbfbbdedc7fff2dc
At a quarter shift the odd paired modes cancel and the even paired modes alternate. -/
theorem quarter_grid_alias_parity (j : ℕ) :
    Real.cos ((2 * (j : ℝ) + 1) * Real.pi / 2) = 0 ∧
      Real.cos (2 * (j : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ j := by
  constructor
  · rw [show (2 * (j : ℝ) + 1) * Real.pi / 2 = (j : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  · rw [show 2 * (j : ℝ) * Real.pi / 2 = (j : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]

/-- Math Workspace anchor: h-cbfbbdedc7fff2dc
Quarter-grid shifts give negative error, while the same grid at zero has positive error. -/
theorem poissonKernel_error_signs {r : ℝ} (hr : 0 < r) (small : r < 1) {N : ℕ}
    (positive : 0 < N) :
    (periodicError N (fun x => (poissonKernel r x : ℂ)) (Real.pi / (2 * (N : ℝ)))).re < 0 ∧
      0 < (periodicError N (fun x => (poissonKernel r x : ℂ)) 0).re := by
  rw [poissonKernel_quarter_error hr small positive, poissonKernel_zero_error hr small positive]
  simp only [ofReal_re]
  exact ⟨div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (pow_pos hr _)) (by positivity),
    div_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hr.le small positive.ne'))⟩

private theorem root_of_geometric_factor {q : ℝ} (hq : 0 < q) {a : ℕ → ℝ}
    (eventually_nonnegative : ∀ᶠ N in atTop, 0 ≤ a N)
    (factor_limit : Tendsto a atTop (𝓝 2)) :
    Tendsto (fun N : ℕ => (a N * q ^ N) ^ ((N : ℝ)⁻¹)) atTop (𝓝 q) := by
  have root_limit : Tendsto (fun N : ℕ => a N ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using factor_limit.rpow tendsto_inv_atTop_nhds_zero_nat (Or.inl (by norm_num))
  have constant : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  have product := root_limit.mul constant
  rw [one_mul] at product
  apply product.congr'
  filter_upwards [eventually_nonnegative, eventually_gt_atTop (0 : ℕ)] with n ha hn
  rw [Real.mul_rpow ha (pow_nonneg hq.le _), ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- Math Workspace anchor: h-95aa49fd60484b57
The (N)-th root of the actual error at zero converges to the radius parameter. -/
theorem poissonKernel_zero_root_limit {r : ℝ} (hr : 0 < r) (small : r < 1) :
    Tendsto (fun N : ℕ => ‖periodicError N (fun x => (poissonKernel r x : ℂ)) 0‖ ^
      ((N : ℝ)⁻¹)) atTop (𝓝 r) := by
  have power_limit := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le small
  have input_limit : Tendsto (fun N : ℕ => (2 : ℝ) / (1 - r ^ N)) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.div (tendsto_const_nhds.sub power_limit)
      (show (1 : ℝ) - 0 ≠ 0 by norm_num)
  have root := root_of_geometric_factor hr (a := fun N : ℕ => 2 / (1 - r ^ N))
    (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact div_nonneg (by norm_num) (sub_nonneg.mpr (pow_lt_one₀ hr.le small hn.ne').le))
    input_limit
  apply root.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [poissonKernel_zero_error hr small hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr (pow_lt_one₀ hr.le small hn.ne').le))]
  congr 1
  ring

/-- Math Workspace anchor: h-cbfbbdedc7fff2dc
The quarter-grid error has (N)-th root limit (r^2). -/
theorem poissonKernel_quarter_root_limit {r : ℝ} (hr : 0 < r) (small : r < 1) :
    Tendsto (fun N : ℕ => ‖periodicError N (fun x => (poissonKernel r x : ℂ))
      (Real.pi / (2 * (N : ℝ)))‖ ^ ((N : ℝ)⁻¹)) atTop (𝓝 (r ^ 2)) := by
  have q_pos : 0 < r ^ 2 := pow_pos hr _
  have q_small : r ^ 2 < 1 := pow_lt_one₀ hr.le small (by decide)
  have power_limit := tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_small
  have input_limit : Tendsto (fun N : ℕ => (2 : ℝ) / (1 + (r ^ 2) ^ N)) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.div (tendsto_const_nhds.add power_limit)
      (show (1 : ℝ) + 0 ≠ 0 by norm_num)
  have root := root_of_geometric_factor q_pos (a := fun N : ℕ => 2 / (1 + (r ^ 2) ^ N))
    (Eventually.of_forall fun _ => by positivity) input_limit
  apply root.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [poissonKernel_quarter_error hr small hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg hr.le _)) (by positivity)), pow_mul]
  congr 1
  ring

private theorem poissonFactor_off_height {r : ℝ} (hr : 0 < r) (small : r < 1) {z : ℂ}
    (height : |z.im| ≠ -Real.log r) : poissonFactor r z ≠ 0 := by
  intro hz
  have equality : (r : ℂ) * Complex.exp (z * I) = 1 := (sub_eq_zero.mp hz).symm
  have size := congrArg norm equality
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp,
    Complex.mul_I_re, norm_one] at size
  have expo : Real.exp (-z.im) = Real.exp (-Real.log r) := by
    apply mul_left_cancel₀ hr.ne'
    rw [size, Real.exp_neg, Real.exp_log hr, mul_inv_cancel₀ hr.ne']
  have h := Real.exp_injective expo
  apply height
  rw [← h]
  exact abs_of_nonpos (by linarith [Real.log_neg hr small])

/-- Math Workspace anchor: h-95aa49fd60484b57
The extension is analytic off the two possible pole heights. -/
theorem poissonExtension_analytic_off_levels {r : ℝ} (hr : 0 < r) (small : r < 1)
    {z : ℂ} (height : |z.im| ≠ -Real.log r) : AnalyticAt ℂ (poissonExtension r) z := by
  have reflected : |(-z).im| ≠ -Real.log r := by simpa using height
  unfold poissonExtension
  exact analyticAt_const.div (by unfold poissonFactor; fun_prop)
    (mul_ne_zero (poissonFactor_off_height hr small height)
      (poissonFactor_off_height hr small reflected))

private theorem factor_order_at_zero {f : ℂ → ℂ} {z : ℂ} (analytic : AnalyticAt ℂ f z)
    (zero : f z = 0) (simple : deriv f z ≠ 0) : meromorphicOrderAt f z = 1 := by
  have order := analytic.analyticOrderAt_sub_eq_one_of_deriv_ne_zero simple
  rw [zero] at order
  simp only [sub_zero] at order
  simp [analytic.meromorphicOrderAt_eq, order]

private theorem upper_poisson_pole {r : ℝ} (hr : 0 < r) (small : r < 1) :
    meromorphicOrderAt (poissonExtension r) (((-Real.log r : ℝ) : ℂ) * I) = -1 := by
  let w : ℂ := ((-Real.log r : ℝ) : ℂ) * I
  have mode : Complex.exp (w * I) = r := by
    have angle : w * I = (Real.log r : ℂ) := by
      dsimp [w]
      push_cast
      rw [mul_assoc, Complex.I_mul_I]
      ring
    rw [angle, ← Complex.ofReal_exp, Real.exp_log hr]
  have negativeMode : Complex.exp (-w * I) = (r : ℂ)⁻¹ := by
    rw [neg_mul, Complex.exp_neg, mode]
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have numerator : (1 - (r : ℂ) ^ 2) ≠ 0 := by
    have r2 : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le small (by decide))
    exact_mod_cast r2.ne'
  let g := fun z : ℂ => poissonFactor r (-z)
  have ha : AnalyticAt ℂ (poissonFactor r) w := by unfold poissonFactor; fun_prop
  have hg : AnalyticAt ℂ g w := by unfold g poissonFactor; fun_prop
  have regular : meromorphicOrderAt (poissonFactor r) w = 0 := by
    have nonzero : poissonFactor r w ≠ 0 := by
      rw [poissonFactor, mode, ← pow_two]
      exact numerator
    simp [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr nonzero]
  have zero : g w = 0 := by
    change 1 - (r : ℂ) * Complex.exp (-w * I) = 0
    rw [negativeMode, mul_inv_cancel₀ hn, sub_self]
  have simple : deriv g w ≠ 0 := by
    have derivative :=
      ((Complex.hasDerivAt_exp (-w * I)).comp w
        (((hasDerivAt_id w).neg).mul_const I)).const_mul (r : ℂ)
    have desired : HasDerivAt g I w := by
      convert derivative.const_sub 1 using 1
      rw [negativeMode]
      have cancel : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hn
      linear_combination -I * cancel
    rw [desired.deriv]
    exact I_ne_zero
  change meromorphicOrderAt ((fun _ : ℂ => 1 - (r : ℂ) ^ 2) / (poissonFactor r * g)) w = _
  rw [meromorphicOrderAt_div analyticAt_const.meromorphicAt (ha.mul hg).meromorphicAt,
    meromorphicOrderAt_mul ha.meromorphicAt hg.meromorphicAt, regular,
    factor_order_at_zero hg zero simple, meromorphicOrderAt_const]
  simp [numerator]

/-- Math Workspace anchor: h-95aa49fd60484b57
Both pole heights are attained by simple poles on the imaginary axis. -/
theorem poissonExtension_nearest_poles {r : ℝ} (hr : 0 < r) (small : r < 1) :
    meromorphicOrderAt (poissonExtension r) (((-Real.log r : ℝ) : ℂ) * I) = -1 ∧
    meromorphicOrderAt (poissonExtension r) (-(((-Real.log r : ℝ) : ℂ) * I)) = -1 := by
  let w : ℂ := ((-Real.log r : ℝ) : ℂ) * I
  have upper := upper_poisson_pole hr small
  have periodic_even : (poissonExtension r ∘ fun z : ℂ => -z) = poissonExtension r := by
    funext z
    simp [poissonExtension, mul_comm]
  have d : deriv (fun z : ℂ => -z) (-w) ≠ 0 := by
    have d' : HasDerivAt (fun z : ℂ => -z) (-1) (-w) := (hasDerivAt_id (-w)).neg
    rw [d'.deriv]
    simp
  have order := meromorphicOrderAt_comp_of_deriv_ne_zero (f := poissonExtension r)
    (x := -w) (g := fun z : ℂ => -z) (by fun_prop) d
  simp only [periodic_even, neg_neg] at order
  exact ⟨upper, order.trans upper⟩

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
