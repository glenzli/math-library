import MathLibrary.ComplexAnalysis.Chapter4PowerSeries

/-! # Circle estimates and the finite Taylor remainder -/

namespace MathLibrary.ComplexAnalysis

open Complex Metric Real Set
open scoped Interval

/-- Math Workspace anchor: h-466d245208efd024
The normalized circle integral is bounded by the circle average of the norm. -/
theorem normalizedCircleIntegral_norm_le_average {g : ℂ → ℂ} {a : ℂ} {r M : ℝ}
    (hr : 0 < r) (hg : ContinuousOn g (sphere a r)) (hM : ∀ z ∈ sphere a r, ‖g z‖ ≤ M) :
    ‖(2 * π * I : ℂ)⁻¹ • ∮ z in C(a, r), g z‖ ≤
      r / (2 * π) * (∫ t : ℝ in 0..2 * π, ‖g (circleMap a r t)‖) ∧
    r / (2 * π) * (∫ t : ℝ in 0..2 * π, ‖g (circleMap a r t)‖) ≤ r * M := by
  constructor
  swap
  · have hcont : Continuous (fun t : ℝ => ‖g (circleMap a r t)‖) :=
      (continuousOn_univ.mp (hg.comp (continuous_circleMap a r).continuousOn
        fun t _ => circleMap_mem_sphere a hr.le t)).norm
    have hb := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
      (hcont.intervalIntegrable 0 (2 * π)) intervalIntegrable_const
      (fun t _ => hM _ (circleMap_mem_sphere a hr.le t))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
    calc
      _ ≤ r / (2 * π) * (2 * π * M) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by field_simp
  have hn : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp [Real.pi_pos.le]
  rw [norm_smul, hn, circleIntegral]
  calc
    _ ≤ (2 * π)⁻¹ * ∫ t : ℝ in 0..2 * π, ‖deriv (circleMap a r) t • g (circleMap a r t)‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
        (by positivity)
    _ = _ := by
      simp only [norm_smul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos hr, intervalIntegral.integral_const_mul]
      ring

/-- Math Workspace anchor: h-466d245208efd024
The normalized circle integral selects precisely the exponent `-1`. -/
theorem normalizedCircleIntegral_centered_zpow (a : ℂ) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(a, r), (z - a) ^ m = if m = -1 then 1 else 0 := by
  split_ifs with hm
  · rw [hm]
    simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv a hr.ne', smul_eq_mul,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  · rw [circleIntegral.integral_sub_zpow_of_ne hm a a r, smul_zero]

/-- Math Workspace anchor: h-466d245208efd024
The textbook uniform bound for the finite Taylor remainder on a smaller closed disk. -/
theorem cauchyTaylor_remainder_bound {f : ℂ → ℂ} {a z : ℂ} {ρ r M : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) (hf : DifferentiableOn ℂ f (closedBall a r))
    (hM : ∀ ζ ∈ sphere a r, ‖f ζ‖ ≤ M) (hz : z ∈ closedBall a ρ) (N : ℕ) :
    ‖f z - powerSeriesPartialSum a (centeredTaylorCoefficient f a) (N + 1) z‖ ≤
      r * M / (r - ρ) * (ρ / r) ^ (N + 1) := by
  let K : ℂ → ℂ := fun ζ => f ζ / (ζ - z)
  let T : ℕ → ℂ → ℂ := fun n ζ => (z - a) ^ n * (f ζ / (ζ - a) ^ (n + 1))
  let E : ℂ → ℂ := fun ζ => f ζ * (((z - a) / (ζ - a)) ^ (N + 1) / (ζ - z))
  have hr := hρ.trans hρr
  have hzBall : z ∈ ball a r := closedBall_subset_ball hρr hz
  have hzρ : ‖z - a‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hfc := hf.continuousOn.mono sphere_subset_closedBall
  have ha : a ∉ sphere a r := by simp [hr.ne]
  have hK : CircleIntegrable K a r :=
    (hfc.div (continuous_id.sub continuous_const).continuousOn fun ζ hζ =>
      sub_ne_zero.mpr (ne_of_mem_of_not_mem hζ (sphere_disjoint_ball.notMem_of_mem_right hzBall)))
      |>.circleIntegrable hr.le
  have hT (n : ℕ) (_ : n ∈ Finset.range (N + 1)) : CircleIntegrable (T n) a r :=
    (continuousOn_const.mul (hfc.div ((continuous_id.sub continuous_const).pow _).continuousOn
      fun ζ hζ => pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hζ ha)))).circleIntegrable hr.le
  have hfz : f z = (2 * π * I : ℂ)⁻¹ • circleIntegral K a r := by
    have he : K = fun ζ => (ζ - z)⁻¹ • f ζ := by
      funext ζ
      exact div_eq_inv_mul _ _
    rw [he, hf.circleIntegral_sub_inv_smul hzBall, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
  have hsum : powerSeriesPartialSum a (centeredTaylorCoefficient f a) (N + 1) z =
      (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, r), ∑ n ∈ Finset.range (N + 1), T n ζ := by
    rw [powerSeriesPartialSum, circleIntegral.integral_fun_sum hT, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← cauchyCircleCoefficient_eq_centeredTaylorCoefficient hf hr, cauchyCircleCoefficient]
    change _ = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, r), (z - a) ^ n * (f ζ / (ζ - a) ^ (n + 1))
    rw [circleIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring
  have hsplit : EqOn (fun ζ => K ζ - ∑ n ∈ Finset.range (N + 1), T n ζ) E (sphere a r) := by
    intro ζ hζ
    have hζr : ‖ζ - a‖ = r := by simpa [mem_sphere, dist_eq_norm] using hζ
    have hn : (∑ n ∈ Finset.range (N + 1), T n ζ) =
        f ζ * ∑ n ∈ Finset.range (N + 1), (z - a) ^ n / (ζ - a) ^ (n + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [T, div_eq_mul_inv]
      ring
    have h := (cauchyKernel_finite_expansion hρ hρr hzρ hζr N).1
    change K ζ - _ = E ζ
    rw [hn]
    simp only [K, E]
    rw [div_eq_mul_inv, ← mul_sub, h, add_sub_cancel_left]
  have herr : f z - powerSeriesPartialSum a (centeredTaylorCoefficient f a) (N + 1) z =
      (2 * π * I : ℂ)⁻¹ • circleIntegral E a r := by
    rw [hfz, hsum, ← smul_sub, ← circleIntegral.integral_sub hK (CircleIntegrable.fun_sum _ hT),
      circleIntegral.integral_congr hr.le hsplit]
  rw [herr]
  have hE (ζ : ℂ) (hζ : ζ ∈ sphere a r) : ‖E ζ‖ ≤ M * ((ρ / r) ^ (N + 1) / (r - ρ)) := by
    have hζr : ‖ζ - a‖ = r := by simpa [mem_sphere, dist_eq_norm] using hζ
    rw [show E ζ = f ζ * (((z - a) / (ζ - a)) ^ (N + 1) / (ζ - z)) from rfl, norm_mul]
    exact mul_le_mul (hM ζ hζ) (cauchyKernel_finite_expansion hρ hρr hzρ hζr N).2
      (norm_nonneg _) ((norm_nonneg _).trans (hM ζ hζ))
  convert circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hE using 1
  ring

end MathLibrary.ComplexAnalysis
