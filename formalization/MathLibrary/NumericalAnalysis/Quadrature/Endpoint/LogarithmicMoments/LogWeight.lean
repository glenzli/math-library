import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic moments and regularity at a singular endpoint -/

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Endpoint

noncomputable section

private abbrev unit : Set ℝ := Icc 0 1

/-- The endpoint power with one logarithmic factor. -/
def logWeight (r x : ℝ) : ℝ := x ^ r * Real.log x

private theorem logWeight_continuous_positive (r : ℝ) : ContinuousOn (logWeight r) (Ioi 0) :=
  (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx)).mul
    (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)

private theorem parameter_derivative (x r : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => x ^ u) (logWeight r x) r := by
  simpa only [logWeight, id_eq, mul_one, one_mul, mul_comm] using (hasDerivAt_id r).const_rpow hx

/-- Math Workspace anchor: h-d608f10aa3f471fd
Differentiating the power integral in its exponent gives the integrable logarithmic moment. -/
theorem logarithmic_moment {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (logWeight r) volume 0 1 ∧ (∫ x in (0 : ℝ)..1, logWeight r x) = -((r + 1) ^ 2)⁻¹ := by
  let δ : ℝ := (r + 1) / 3
  have δpos : 0 < δ := by dsimp [δ]; linarith
  have rδ : -1 < r - 2 * δ := by dsimp [δ]; linarith
  let neighborhood : Set ℝ := Ioi (r - δ)
  have hnear : neighborhood ∈ 𝓝 r := Ioi_mem_nhds (by dsimp [δ]; linarith)
  have meas_power (u : ℝ) : AEStronglyMeasurable (fun x : ℝ => x ^ u) (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (mem_Ioc.mp hx).1))).aestronglyMeasurable
      measurableSet_Ioc
  have meas_log : AEStronglyMeasurable (logWeight r) (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact ((logWeight_continuous_positive r).mono (fun _ hx => (mem_Ioc.mp hx).1)).aestronglyMeasurable
      measurableSet_Ioc
  have integral_bound : IntervalIntegrable (fun x : ℝ => x ^ (r - 2 * δ) * (1 / δ)) volume 0 1 :=
    (intervalIntegrable_rpow' rδ).mul_const _
  have bound (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ neighborhood) :
      ‖logWeight u x‖ ≤ x ^ (r - 2 * δ) * (1 / δ) := by
    rw [uIoc_of_le zero_le_one] at hx
    have hu' : r - δ ≤ u := (mem_Ioi.mp hu).le
    rw [logWeight, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
    calc
      _ ≤ x ^ (r - δ) * |Real.log x| :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hu') (abs_nonneg _)
      _ = x ^ (r - 2 * δ) * |Real.log x * x ^ δ| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
          show r - δ = r - 2 * δ + δ by ring, Real.rpow_add hx.1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.abs_log_mul_self_rpow_lt x δ hx.1 hx.2 δpos).le
        (Real.rpow_nonneg hx.1.le _)
  obtain ⟨integrable, derivative⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x : ℝ => x ^ u) (F' := logWeight) (bound := fun x => x ^ (r - 2 * δ) * (1 / δ))
    hnear (Eventually.of_forall meas_power) (intervalIntegrable_rpow' hr) meas_log
    (Eventually.of_forall bound) integral_bound (Eventually.of_forall fun x hx u _ => by
      rw [uIoc_of_le zero_le_one] at hx
      exact parameter_derivative x u hx.1)
  have reciprocal : HasDerivAt (fun u : ℝ => (u + 1)⁻¹) (-((r + 1) ^ 2)⁻¹) r := by
    have nonzero : r + 1 ≠ 0 := (by linarith : 0 < r + 1).ne'
    simpa [id_eq, div_eq_mul_inv] using ((hasDerivAt_id r).add_const 1).inv nonzero
  have agree : (fun u : ℝ => (u + 1)⁻¹) =ᶠ[𝓝 r] fun u => ∫ x in (0 : ℝ)..1, x ^ u := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    have h : -1 < u := hu
    rw [integral_rpow (Or.inl h), Real.zero_rpow (by linarith : u + 1 ≠ 0), Real.one_rpow,
      sub_zero, one_div]
  exact ⟨integrable, derivative.unique (reciprocal.congr_of_eventuallyEq agree.symm)⟩

private theorem logWeight_right_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (logWeight r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [logWeight, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero hr

private theorem logWeight_within_derivative {r : ℝ} (hr : 1 < r) {x : ℝ} (hx : x ∈ unit) :
    HasDerivWithinAt (logWeight r) (r * logWeight (r - 1) x + x ^ (r - 1)) unit x := by
  rcases hx.1.eq_or_lt with change_zero | pos
  · subst x
    rw [show r * logWeight (r - 1) 0 + (0 : ℝ) ^ (r - 1) = 0 by
      simp [logWeight, Real.zero_rpow (by linarith : r - 1 ≠ 0)]]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have punctured : unit \ {(0 : ℝ)} = Ioc 0 1 := by
      ext y
      change (0 ≤ y ∧ y ≤ 1) ∧ y ∉ ({0} : Set ℝ) ↔ 0 < y ∧ y ≤ 1
      simp only [mem_singleton_iff]
      constructor
      · rintro ⟨⟨hle, hhi⟩, hne⟩
        exact ⟨lt_of_le_of_ne hle (Ne.symm hne), hhi⟩
      · rintro ⟨hlo, hhi⟩
        exact ⟨⟨hlo.le, hhi⟩, hlo.ne'⟩
    rw [punctured, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    apply (logWeight_right_zero (by linarith : 0 < r - 1)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    rw [slope_def_module, smul_eq_mul, sub_zero, logWeight, logWeight, logWeight,
      Real.rpow_sub_one hy'.ne', Real.log_zero, mul_zero]
    field_simp
    ring
  · have derivative := (Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl pos.ne')).mul
      (Real.hasDerivAt_log pos.ne')
    apply HasDerivAt.hasDerivWithinAt
    convert derivative using 1
    rw [logWeight, Real.rpow_sub_one pos.ne']
    ring

/-- Math Workspace anchor: h-4a1a75a387ccdcfc
Above the derivative order, the logarithmic factor does not spoil closed-interval smoothness. -/
theorem logWeight_contDiffOn {r : ℝ} (n : ℕ) (hr : (n : ℝ) < r) :
    ContDiffOn ℝ n (logWeight r) unit := by
  induction n generalizing r with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    rcases hx.1.eq_or_lt with change_zero | pos
    · subst x
      have positive : 0 < r := by simpa using hr
      have h : ContinuousWithinAt (logWeight r) (Ioc (0 : ℝ) 1) 0 := by
        rw [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one, show logWeight r 0 = 0 by simp [logWeight]]
        exact logWeight_right_zero positive
      have insert_zero : insert (0 : ℝ) (Ioc 0 1) = unit := by
        ext y
        simp only [mem_insert_iff, mem_Ioc, mem_Icc, unit]
        constructor
        · rintro (rfl | ⟨h₁, h₂⟩)
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨h₁.le, h₂⟩
        · rintro ⟨h₁, h₂⟩
          rcases h₁.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨h, h₂⟩
      rw [← insert_zero]
      exact h.insert
    · exact ((logWeight_continuous_positive r) x pos).continuousAt (Ioi_mem_nhds pos) |>.continuousWithinAt
  | succ n ih =>
    have r_gt_one : 1 < r := by
      simp only [Nat.cast_succ] at hr
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun x hx => (logWeight_within_derivative r_gt_one hx).differentiableWithinAt, by simp, ?_⟩
    have hn : (n : ℝ) < r - 1 := by simpa only [Nat.cast_succ, lt_sub_iff_add_lt] using hr
    have power : ContDiffOn ℝ n (fun x : ℝ => x ^ (r - 1)) unit :=
      (contDiff_id.contDiffOn : ContDiffOn ℝ n id unit).rpow_const_of_le hn.le
    exact ((contDiffOn_const.mul (ih hn)).add power).congr fun x hx =>
      (logWeight_within_derivative r_gt_one hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Math Workspace anchor: h-4a1a75a387ccdcfc
Multiplying the weight by a four-times continuously differentiable factor preserves the threshold. -/
theorem logWeight_mul_contDiffOn {r : ℝ} {f : ℝ → ℝ} (hr : 4 < r)
    (smooth : ContDiffOn ℝ 4 f unit) : ContDiffOn ℝ 4 (fun x => logWeight r x * f x) unit := by
  exact (logWeight_contDiffOn 4 (by simpa using hr)).mul smooth

private def logPolynomial (a b r x : ℝ) : ℝ := a * logWeight r x + b * x ^ r

private theorem logPolynomial_derivative {r x : ℝ} (a b : ℝ) (hr : 1 < r) (hx : x ∈ unit) :
    HasDerivWithinAt (logPolynomial a b r) (logPolynomial (a * r) (a + b * r) (r - 1) x) unit x := by
  have left := (logWeight_within_derivative hr hx).const_mul a
  have right : HasDerivWithinAt (fun y : ℝ => b * y ^ r) (b * (r * x ^ (r - 1))) unit x :=
    ((Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inr hr.le)).const_mul b).hasDerivWithinAt
  convert left.add right using 1
  unfold logPolynomial
  ring

private theorem logPolynomial_smooth_derivative {n : ℕ} {a b r : ℝ} (hr : 1 < r)
    (smooth : ContDiffOn ℝ (n + 1 : ℕ) (logPolynomial a b r) unit) :
    ContDiffOn ℝ n (logPolynomial (a * r) (a + b * r) (r - 1)) unit := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)] at smooth
  exact smooth.2.2.congr fun x hx =>
    ((logPolynomial_derivative a b hr hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)).symm

/-- Math Workspace anchor: h-4a1a75a387ccdcfc
At the borderline exponent four the fourth derivative cannot extend continuously. -/
theorem logWeight_four_not_contDiffOn : ¬ ContDiffOn ℝ 4 (logWeight 4) unit := by
  intro smooth
  have start : ContDiffOn ℝ (3 + 1 : ℕ) (logPolynomial 1 0 4) unit := by
    exact smooth.congr (fun x _ => by simp [logPolynomial])
  have first := logPolynomial_smooth_derivative (by norm_num : (1 : ℝ) < 4) start
  norm_num at first
  have second := logPolynomial_smooth_derivative (n := 2) (by norm_num : (1 : ℝ) < 3) first
  norm_num at second
  have third := logPolynomial_smooth_derivative (n := 1) (by norm_num : (1 : ℝ) < 2) second
  norm_num at third
  have derivative := (third.differentiableOn_one 0 (by norm_num : (0 : ℝ) ∈ unit)).hasDerivWithinAt
  have finite := hasDerivWithinAt_iff_tendsto_slope.mp derivative
  have punctured : unit \ {(0 : ℝ)} = Ioc 0 1 := by
    ext y
    change (0 ≤ y ∧ y ≤ 1) ∧ y ∉ ({0} : Set ℝ) ↔ 0 < y ∧ y ≤ 1
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨⟨hle, hhi⟩, hne⟩
      exact ⟨lt_of_le_of_ne hle (Ne.symm hne), hhi⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨hlo.le, hhi⟩, hlo.ne'⟩
  rw [punctured, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at finite
  have divergent : Tendsto (fun x : ℝ => 24 * Real.log x + 26) (𝓝[>] (0 : ℝ)) atBot := by
    simpa only [mul_comm] using tendsto_atBot_add_const_right _ (26 : ℝ)
      (Real.tendsto_log_nhdsGT_zero.atBot_mul_const (by norm_num : (0 : ℝ) < 24))
  apply not_tendsto_nhds_of_tendsto_atBot divergent _
  apply finite.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have pos : 0 < x := hx
  simp only [slope_def_module, sub_zero, smul_eq_mul, logPolynomial, logWeight,
    Real.rpow_one, Real.log_zero, mul_zero, add_zero]
  field_simp

/-- A bounded continuous factor preserves integrability of the logarithmic endpoint weight. -/
theorem logWeight_mul_intervalIntegrable {r : ℝ} (hr : -1 < r) {f : ℝ → ℝ}
    (continuous : ContinuousOn f unit) : IntervalIntegrable (fun x => logWeight r x * f x) volume 0 1 := by
  obtain ⟨y, _, max_on⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) continuous.norm
  apply ((logarithmic_moment hr).1.mul_const ‖f y‖).mono_fun
  · rw [uIoc_of_le zero_le_one]
    exact (((logWeight_continuous_positive r).mono fun _ hx => (mem_Ioc.mp hx).1).mul
      (continuous.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_left (isMaxOn_iff.mp max_on x (Ioc_subset_Icc_self hx)) (norm_nonneg _)

/-- Math Workspace anchor: h-677ac510ec74058e
The two source moments have the exact values used in the subtraction. -/
theorem exercise_log_moments :
    (∫ x in (0 : ℝ)..1, logWeight (-1 / 3) x) = -9 / 4 ∧
      (∫ x in (0 : ℝ)..1, logWeight (2 / 3) x) = -9 / 25 := by
  exact ⟨(logarithmic_moment (by norm_num : (-1 : ℝ) < -1 / 3)).2.trans (by norm_num),
    (logarithmic_moment (by norm_num : (-1 : ℝ) < 2 / 3)).2.trans (by norm_num)⟩

/-- Math Workspace anchor: h-ad02c375f1a1997f
The exact exercise integral is the sum of its two logarithmic moments. -/
theorem exercise_log_integral : (∫ x in (0 : ℝ)..1, logWeight (-1 / 3) x * (1 + x)) = -261 / 100 := by
  have ha := (logarithmic_moment (by norm_num : (-1 : ℝ) < -1 / 3)).1
  have hb := (logarithmic_moment (by norm_num : (-1 : ℝ) < 2 / 3)).1
  calc
    _ = ∫ x in (0 : ℝ)..1, logWeight (-1 / 3) x + logWeight (2 / 3) x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with x hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [logWeight, logWeight, show (2 / 3 : ℝ) = -1 / 3 + 1 by norm_num,
        Real.rpow_add hx.1, Real.rpow_one]
      ring
    _ = _ := by rw [intervalIntegral.integral_add ha hb, exercise_log_moments.1, exercise_log_moments.2]; norm_num

/-- Math Workspace anchor: h-ad02c375f1a1997f
Five is the least number of terms under the sufficient exponent condition of the text. -/
theorem exercise_log_minimum : IsLeast {m : ℕ | (4 : ℝ) < (m : ℝ) - 1 / 3} 5 := by
  refine ⟨by norm_num, ?_⟩
  intro m hm
  change (4 : ℝ) < (m : ℝ) - 1 / 3 at hm
  have larger : (4 : ℝ) < (m : ℝ) := by linarith
  exact (by exact_mod_cast larger : (4 : ℕ) < m)

end
end MathLibrary.NumericalAnalysis.Quadrature.Endpoint
