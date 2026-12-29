import MathLibrary.NumericalAnalysis.Quadrature.Periodic.AnalyticStrip.Estimate
import Mathlib.Algebra.Ring.Parity

/-! # Nested periodic grids and a failure of agreement as an error indicator -/

open Complex Finset Set

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

private theorem sum_interleaved (g : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ range (2 * N), g j) =
      (∑ j ∈ range N, g (2 * j)) + (∑ j ∈ range N, g (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- Math Workspace anchor: h-927d0e3fee163788
The physical half-grid shift partitions the doubled grid into its odd and even nodes. -/
theorem half_grid_sample_average {N : ℕ} (positive : 0 < N) (f : ℝ → ℂ) :
    (complexSampleMean N f 0 + complexSampleMean N f (Real.pi / (N : ℝ))) / 2 =
      complexSampleMean (2 * N) f 0 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have even (j : ℕ) : sampleAngle (2 * N) 0 (2 * j) = sampleAngle N 0 j := by
    simp only [sampleAngle, zero_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hn]
  have odd (j : ℕ) : sampleAngle (2 * N) 0 (2 * j + 1) =
      sampleAngle N (Real.pi / (N : ℝ)) j := by
    simp only [sampleAngle, zero_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hn]
    ring
  simp only [complexSampleMean]
  rw [sum_interleaved (fun j => f (sampleAngle (2 * N) 0 j)) N]
  simp_rw [even, odd, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Math Workspace anchor: h-927d0e3fee163788
The average of the two phases leaves precisely the even aliases. -/
theorem half_grid_alias_filter {N : ℕ} (positive : 0 < N) (k : ℤ) :
    (1 + fourierMode (k * (N : ℤ)) (Real.pi / (N : ℝ))) / 2 =
      if Even k then (1 : ℂ) else 0 := by
  have exponent : (((((k * (N : ℤ) : ℤ) : ℝ) * (Real.pi / (N : ℝ))) : ℝ) : ℂ) * I =
      (k : ℂ) * ((Real.pi : ℂ) * I) := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr positive.ne']
  rw [fourierMode, exponent, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  split <;> norm_num

private theorem sampled_cosine {N : ℕ} (positive : 0 < N) (k : ℕ) (θ : ℝ) :
    sampleMean N (fun x => Real.cos ((k : ℝ) * x)) θ =
      if N ∣ k then Real.cos ((k : ℝ) * θ) else 0 := by
  simpa only [Real.sin_add_pi_div_two] using sampled_sine positive k θ (Real.pi / 2)

private theorem cosine_mean_zero {k : ℕ} (positive : 0 < k) :
    periodMean (fun x => Real.cos ((k : ℝ) * x)) = 0 := by
  simpa only [Real.sin_add_pi_div_two] using sine_period_mean positive (Real.pi / 2)

/-- The entire cosine mode corresponding to the given positive or zero integer frequency. -/
def analyticCosine (k : ℕ) (z : ℂ) : ℂ :=
  Complex.cos ((k : ℂ) * z)

private theorem analyticCosine_on_real (k : ℕ) (x : ℝ) :
    analyticCosine k (x : ℂ) = (Real.cos ((k : ℝ) * x) : ℂ) := by
  rw [analyticCosine, ofReal_cos, ofReal_mul, ofReal_natCast]

private theorem cosine_reads_one {M k : ℕ} (positive : 0 < M) (divides : M ∣ k) (j : ℕ) :
    Real.cos ((k : ℝ) * sampleAngle M 0 j) = 1 := by
  obtain ⟨q, rfl⟩ := divides
  have phase : (((M * q : ℕ) : ℝ) * sampleAngle M 0 j) = ((q * j : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast [sampleAngle]
    field_simp [Nat.cast_ne_zero.mpr positive.ne']
    ring
  rw [phase]
  exact Real.cos_nat_mul_two_pi (q * j)

/-- Math Workspace anchor: h-97e6f94a64958c79
The specific nonzero real trace of the entire cosine mode fools both grids at once. -/
theorem doubled_cosine_error_certificate {N : ℕ} (positive : 0 < N) :
    let f := fun t : ℝ => Real.cos (((2 * N : ℕ) : ℝ) * t)
    (∀ z : ℂ, AnalyticAt ℂ (analyticCosine (2 * N)) z) ∧
      (∀ t : ℝ, analyticCosine (2 * N) (t : ℂ) = (f t : ℂ)) ∧
      Function.Periodic f (2 * Real.pi) ∧ f 0 = 1 ∧
      (∀ j, f (sampleAngle N 0 j) = 1 ∧ f (sampleAngle (2 * N) 0 j) = 1) ∧
      sampleMean N f 0 = 1 ∧ sampleMean (2 * N) f 0 = 1 ∧ periodMean f = 0 := by
  let k := 2 * N
  have k_pos : 0 < k := Nat.mul_pos (by decide) positive
  have divides : N ∣ k := by exact ⟨2, Nat.mul_comm _ _⟩
  have entire (z : ℂ) : AnalyticAt ℂ (analyticCosine k) z := by unfold analyticCosine; fun_prop
  have periodic : Function.Periodic (fun t : ℝ => Real.cos ((k : ℝ) * t)) (2 * Real.pi) := by
    intro x
    change Real.cos ((k : ℝ) * (x + 2 * Real.pi)) = Real.cos ((k : ℝ) * x)
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  refine ⟨entire, analyticCosine_on_real k, periodic, by simp, fun j => ⟨cosine_reads_one positive divides j,
    cosine_reads_one k_pos dvd_rfl j⟩, ?_, ?_, cosine_mean_zero k_pos⟩
  · change sampleMean N (fun t => Real.cos ((k : ℝ) * t)) 0 = 1
    rw [sampled_cosine positive, if_pos divides, mul_zero, Real.cos_zero]
  · change sampleMean k (fun t => Real.cos ((k : ℝ) * t)) 0 = 1
    rw [sampled_cosine k_pos, if_pos dvd_rfl, mul_zero, Real.cos_zero]

/-- Math Workspace anchor: h-1f3fc8c816e98500
Once the frequency is held fixed, any larger grid integrates this mode exactly. -/
theorem cosine_fixed_mode_exact {k M : ℕ} (positive : 0 < k) (resolved : k < M) (θ : ℝ) :
    sampleMean M (fun t => Real.cos ((k : ℝ) * t)) θ =
      periodMean (fun t => Real.cos ((k : ℝ) * t)) := by
  have larger : 0 < M := positive.trans resolved
  have excluded : ¬ M ∣ k := fun h => (not_le_of_gt resolved) (Nat.le_of_dvd positive h)
  rw [sampled_cosine larger, if_neg excluded, cosine_mean_zero positive]

private theorem analyticCosine_norm_bound (k : ℕ) (z : ℂ) :
    ‖analyticCosine k z‖ ≤ Real.cosh ((k : ℝ) * z.im) := by
  rw [analyticCosine, Complex.cos, norm_div]
  change ‖Complex.exp (((k : ℂ) * z) * I) + Complex.exp (-((k : ℂ) * z) * I)‖ /
      ‖(2 : ℂ)‖ ≤ _
  refine div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _) |>.trans_eq ?_
  simp [Complex.norm_exp, Complex.mul_im, Real.cosh_eq]
  ring

/-- Math Workspace anchor: h-1f3fc8c816e98500
The strip maximum in the diagnostic example is the actual attained hyperbolic cosine. -/
theorem analyticCosine_strip_maximum (k : ℕ) (a : ℝ) :
    stripBoundaryMax (analyticCosine k) a = Real.cosh ((k : ℝ) * a) := by
  have length_nonnegative : 0 ≤ 2 * Real.pi := by positivity
  have point : (a : ℂ) * I ∈ stripBoundary a := by
    rw [stripBoundary, mem_reProdIm]
    simpa [Complex.mul_I_re, Complex.mul_I_im] using length_nonnegative
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, point, ?_⟩, ?_⟩
  · change ‖analyticCosine k ((a : ℂ) * I)‖ = Real.cosh ((k : ℝ) * a)
    rw [analyticCosine, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.cos_mul_I,
      ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  · rintro _ ⟨z, hz, rfl⟩
    have edge : z.im = -a ∨ z.im = a := by simpa using (mem_reProdIm.mp hz).2
    refine (analyticCosine_norm_bound k z).trans_eq ?_
    rcases edge with h | h
    · rw [h, mul_neg, Real.cosh_neg]
    · rw [h]

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
