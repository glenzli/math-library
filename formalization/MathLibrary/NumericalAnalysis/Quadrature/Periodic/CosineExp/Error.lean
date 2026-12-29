import MathLibrary.NumericalAnalysis.Quadrature.Periodic.AnalyticStrip.Estimate
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The exponential of cosine example for the analytic periodic rule -/

open Finset Set

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

/-- The entire extension of `x ↦ exp (cos x)`. -/
def cosineExp (z : ℂ) : ℂ :=
  Complex.exp (Complex.cos z)

private theorem cosineExp_on_real (x : ℝ) :
    cosineExp (x : ℂ) = (Real.exp (Real.cos x) : ℂ) := by
  rw [cosineExp, Complex.ofReal_exp, Complex.ofReal_cos]

private theorem cosineExp_entire : Differentiable ℂ cosineExp := by
  unfold cosineExp
  fun_prop

private theorem cosineExp_periodic :
    Function.Periodic (fun x : ℝ => cosineExp (x : ℂ)) (2 * Real.pi) := by
  intro x
  change cosineExp ((↑(x + 2 * Real.pi) : ℂ)) = cosineExp (x : ℂ)
  rw [cosineExp_on_real, cosineExp_on_real, Real.cos_add_two_pi]

private theorem norm_cosineExp (z : ℂ) :
    ‖cosineExp z‖ = Real.exp (Real.cos z.re * Real.cosh z.im) := by
  rw [cosineExp, Complex.norm_exp, Complex.cos_eq]
  simp [Complex.mul_re, Complex.cos_ofReal_re]

private theorem cosineExp_norm_real (x : ℝ) : ‖cosineExp (x : ℂ)‖ ≤ Real.exp 1 := by
  rw [norm_cosineExp]
  simpa using Real.cos_le_one x

/-- Math Workspace anchor: h-3df1ffaaa1674bbf
The strip boundary maximum is attained on the imaginary axis. -/
theorem cosineExp_strip_maximum (a : ℝ) :
    stripBoundaryMax cosineExp a = Real.exp (Real.cosh a) := by
  have length_nonnegative : 0 ≤ 2 * Real.pi := by positivity
  have boundary_point : (a : ℂ) * Complex.I ∈ stripBoundary a := by
    rw [stripBoundary, Complex.mem_reProdIm]
    simpa [Complex.mul_I_re, Complex.mul_I_im] using length_nonnegative
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, boundary_point, ?_⟩, ?_⟩
  · simp [norm_cosineExp]
  · rintro _ ⟨z, hz, rfl⟩
    have side : z.im = -a ∨ z.im = a := by simpa using (Complex.mem_reProdIm.mp hz).2
    have same_height : Real.cosh z.im = Real.cosh a :=
      side.elim (fun h => by rw [h, Real.cosh_neg]) (fun h => by rw [h])
    change ‖cosineExp z‖ ≤ _
    rw [norm_cosineExp, Real.exp_le_exp, same_height]
    exact mul_le_of_le_one_left (Real.cosh_pos a).le (Real.cos_le_one z.re)

private abbrev cosineExpError (N : ℕ) (θ : ℝ) : ℝ :=
  ‖complexSampleMean N (fun x : ℝ => cosineExp (x : ℂ)) θ -
    complexPeriodMean (fun x : ℝ => cosineExp (x : ℂ))‖

private theorem cosineExp_bounded_error {N : ℕ} (positive : 0 < N) :
    BddAbove (Set.range (cosineExpError N)) := by
  let C := Real.exp 1
  let f := fun x : ℝ => cosineExp (x : ℂ)
  have sample_bound (θ : ℝ) : ‖complexSampleMean N f θ‖ ≤ C := by
    rw [complexSampleMean, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ (Nat.cast_pos.mpr positive)).mpr
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range N, C := sum_le_sum fun j _ => cosineExp_norm_real (sampleAngle N θ j)
      _ = _ := by simp [mul_comm]
  have integral_bound : ‖complexPeriodMean f‖ ≤ C := by
    have length_positive : 0 < 2 * Real.pi := by positivity
    rw [complexPeriodMean, norm_div, Complex.norm_real, Real.norm_of_nonneg length_positive.le]
    apply (div_le_iff₀ length_positive).mpr
    simpa only [sub_zero, abs_of_pos length_positive] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := f) (C := C) fun x _ => cosineExp_norm_real x)
  refine ⟨C + C, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (sample_bound θ) integral_bound)

/-- Math Workspace anchor: h-a53c30ea3b442974
The first bound in the paired solution, using the strip height `log N`. -/
theorem cosineExp_log_strip_error {N : ℕ} (enough : 2 ≤ N) (θ : ℝ) :
    cosineExpError N θ ≤ 2 * Real.exp (((N : ℝ) + (N : ℝ)⁻¹) / 2) / ((N : ℝ) ^ N - 1) := by
  have positive : 0 < N := by omega
  have n_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr positive
  have n_large : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let a := Real.log (N : ℝ)
  have a_pos : 0 < a := Real.log_pos n_large
  have width : a < a + 1 := by linarith
  have h := analytic_periodic_trapezoidal_error (width := a + 1) (N := N)
    cosineExp_entire.differentiableOn cosineExp_periodic a_pos width positive
  rw [cosineExp_strip_maximum] at h
  have scale : Real.exp (a * (N : ℝ)) = (N : ℝ) ^ N := by
    rw [mul_comm, Real.exp_nat_mul, show Real.exp a = (N : ℝ) from Real.exp_log n_pos]
  rw [scale, show Real.cosh a = ((N : ℝ) + (N : ℝ)⁻¹) / 2 from Real.cosh_log n_pos] at h
  exact (le_csSup (cosineExp_bounded_error positive) ⟨θ, rfl⟩).trans h

/-- Math Workspace anchor: h-a53c30ea3b442974
The explicit absolute constant in the paired solution works for every real shift. -/
theorem cosineExp_explicit_error {N : ℕ} (enough : 2 ≤ N) (θ : ℝ) :
    cosineExpError N θ ≤ 4 * Real.exp (1 / 4) * (Real.exp (1 / 2) / (N : ℝ)) ^ N := by
  let n : ℝ := (N : ℝ)
  have n2 : 2 ≤ n := by
    change (2 : ℝ) ≤ (N : ℝ)
    exact_mod_cast enough
  have n_pos : 0 < n := by linarith
  have n_power : n ≤ n ^ N := by
    simpa only [pow_one] using pow_le_pow_right₀ (a := n) (by linarith) (show 1 ≤ N by omega)
  have p2 : 2 ≤ n ^ N := n2.trans n_power
  have half_positive : 0 < n ^ N / 2 := by linarith
  have inv_le : n⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    apply (div_le_div_iff₀ n_pos (by norm_num : 0 < (2 : ℝ))).mpr
    linarith
  have exp_bound : Real.exp ((n + n⁻¹) / 2) ≤ Real.exp (1 / 4) * Real.exp (n / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    _ ≤ 2 * Real.exp ((n + n⁻¹) / 2) / (n ^ N - 1) := cosineExp_log_strip_error enough θ
    _ ≤ 2 * Real.exp ((n + n⁻¹) / 2) / (n ^ N / 2) := by
      exact div_le_div_of_nonneg_left (by positivity) half_positive (by linarith)
    _ ≤ (2 * (Real.exp (1 / 4) * Real.exp (n / 2))) / (n ^ N / 2) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left exp_bound (by norm_num))
        half_positive.le
    _ = _ := by
      have pulled_power : Real.exp (n / 2) = Real.exp (1 / 2) ^ N := by
        rw [show n / 2 = (N : ℝ) * (1 / 2) by dsimp [n]; ring, Real.exp_nat_mul]
      change 2 * (Real.exp (1 / 4) * Real.exp (n / 2)) / (n ^ N / 2) =
        4 * Real.exp (1 / 4) * (Real.exp (1 / 2) / n) ^ N
      rw [pulled_power, div_pow]
      ring

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
