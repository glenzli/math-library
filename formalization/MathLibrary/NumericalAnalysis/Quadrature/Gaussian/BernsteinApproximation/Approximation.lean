import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.BernsteinGeometry.Ellipse
import MathLibrary.NumericalAnalysis.Quadrature.Periodic.AnalyticStrip.Estimate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Truncating the Chebyshev series of a function analytic on a Bernstein ellipse -/

open Complex Filter Finset Polynomial Polynomial.Chebyshev Set
open MathLibrary.NumericalAnalysis.Quadrature.Periodic
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private abbrev period : ℝ := 2 * Real.pi

private theorem period_pos : 0 < period := by
  dsimp [period]
  positivity

private def angularTrace (f : ℂ → ℂ) (t : ℝ) : ℂ := f (Complex.cos (t : ℂ))

/-- The Laurent coefficients in angular coordinates, evaluated by the actual Fourier integrals. -/
def bernsteinCoefficients (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  fourierCoefficient (angularTrace f) k

private theorem trace_periodic (f : ℂ → ℂ) : Function.Periodic (angularTrace f) period := by
  intro t
  unfold angularTrace period
  push_cast
  rw [Complex.cos_add_two_pi]

private theorem circle_fourier_mode (k : ℤ) (t : ℝ) :
    @fourier period k (t : AddCircle period) = fourierMode k t := by
  rw [fourier_coe_apply, fourierMode]
  congr 1
  unfold period
  push_cast
  field_simp [Real.pi_ne_zero]

private def angularCircle {f : ℂ → ℂ} (continuous_trace : Continuous (angularTrace f)) :
    C(AddCircle period, ℂ) :=
  ⟨(trace_periodic f).lift, by
    unfold Function.Periodic.lift
    exact continuous_trace.quotient_lift _⟩

private theorem angularCircle_fourier_coeff {f : ℂ → ℂ}
    (continuous_trace : Continuous (angularTrace f)) (k : ℤ) :
    letI : Fact (0 < period) := ⟨period_pos⟩
    fourierCoeff (angularCircle continuous_trace) k = bernsteinCoefficients f k := by
  letI : Fact (0 < period) := ⟨period_pos⟩
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, bernsteinCoefficients, fourierCoefficient,
    complexPeriodMean]
  change ((1 / period : ℝ) : ℂ) * (∫ x in (0 : ℝ)..period,
    fourier (-k) (x : AddCircle period) • angularCircle continuous_trace
      (x : AddCircle period)) = _
  rw [Complex.ofReal_div, Complex.ofReal_one, one_div, ← div_eq_inv_mul]
  simp_rw [circle_fourier_mode, angularCircle, ContinuousMap.coe_mk, Function.Periodic.lift_coe,
    smul_eq_mul, mul_comm (fourierMode (-k) _)]

private theorem summable_geometric_integer {q : ℝ} (q_nonneg : 0 ≤ q) (q_small : q < 1) :
    Summable (fun k : ℤ => q ^ k.natAbs) := by
  have h := summable_geometric_of_lt_one q_nonneg q_small
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

private theorem inverse_small {ρ : ℝ} (hρ : 1 < ρ) : ρ⁻¹ < 1 := by
  rw [← one_div]
  exact (div_lt_iff₀ (zero_lt_one.trans hρ)).mpr (by simpa using hρ)

private theorem bernstein_absolute {f : ℂ → ℂ} {ρ M : ℝ} (hρ : 1 < ρ)
    (bound : ∀ k : ℤ, ‖bernsteinCoefficients f k‖ ≤ M * (ρ⁻¹) ^ k.natAbs) :
    Summable (fun k : ℤ => ‖bernsteinCoefficients f k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound
    ((summable_geometric_integer (inv_nonneg.mpr (zero_lt_one.trans hρ).le) (inverse_small hρ)).mul_left M)

/-- Math Workspace anchor: h-1e522d4c7a7366a5
The exact angular coefficients decay at the original ellipse radius and synthesize the real trace. -/
theorem bernstein_fourier_data {f : ℂ → ℂ} {ρ M : ℝ} {U : Set ℂ}
    (hρ : 1 < ρ) (open_U : IsOpen U) (inside : bernsteinEllipse ρ ⊆ U)
    (holomorphic : DifferentiableOn ℂ f U)
    (boundary_bound : ∀ z ∈ bernsteinBoundary ρ, ‖f z‖ ≤ M) :
    (∀ k : ℤ, ‖bernsteinCoefficients f k‖ ≤ M * (ρ⁻¹) ^ k.natAbs) ∧
      (∀ t : ℝ, angularTrace f t = ∑' k : ℤ, bernsteinCoefficients f k * fourierMode k t) := by
  obtain ⟨w, hw, maps⟩ := cos_wider_strip hρ open_U inside
  let a := Real.log ρ
  let g := f ∘ Complex.cos
  have a_pos : 0 < a := Real.log_pos hρ
  have g_diff : DifferentiableOn ℂ g (analyticStrip w) :=
    holomorphic.comp Complex.differentiable_cos.differentiableOn (fun _ hz => maps _ hz)
  have g_period : Function.Periodic (fun t : ℝ => g (t : ℂ)) period := trace_periodic f
  have maximum : stripBoundaryMax g a ≤ M := by
    unfold stripBoundaryMax
    apply csSup_le
    · refine ⟨_, (a : ℂ) * I, ?_, rfl⟩
      rw [stripBoundary, mem_reProdIm]
      simpa [period, mul_I_re, mul_I_im] using period_pos.le
    · rintro _ ⟨z, hz, rfl⟩
      have edge : z.im = -a ∨ z.im = a := by simpa using (mem_reProdIm.mp hz).2
      exact boundary_bound (Complex.cos z) (cos_boundary_bernstein edge)
  have bound (k : ℤ) : ‖bernsteinCoefficients f k‖ ≤ M * (ρ⁻¹) ^ k.natAbs := by
    have hk := strip_fourier_coefficient_bound g_diff g_period a_pos hw k
    have geometric : Real.exp (-a * (k.natAbs : ℝ)) = (ρ⁻¹) ^ k.natAbs := by
      rw [mul_comm, Real.exp_nat_mul, show a = Real.log ρ from rfl,
        Real.exp_neg, Real.exp_log (zero_lt_one.trans hρ)]
    rw [geometric] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right maximum (pow_nonneg (by positivity) _))
  refine ⟨bound, fun t => ?_⟩
  letI : Fact (0 < period) := ⟨period_pos⟩
  have continuous_trace : Continuous (angularTrace f) :=
    continuousOn_univ.mp (g_diff.continuousOn.comp continuous_ofReal.continuousOn (by
      intro t _
      simpa [analyticStrip] using (a_pos.trans hw)))
  let G := angularCircle continuous_trace
  have absolute := bernstein_absolute hρ bound
  have synthesis : Summable (fourierCoeff G) :=
    absolute.of_norm.congr fun k => (angularCircle_fourier_coeff continuous_trace k).symm
  have result := (has_pointwise_sum_fourier_series_of_summable synthesis
    (t : AddCircle period)).tsum_eq
  have lifted : G (t : AddCircle period) = angularTrace f t := (trace_periodic f).lift_coe t
  simpa only [angularCircle_fourier_coeff continuous_trace, G, circle_fourier_mode,
    smul_eq_mul, lifted] using result.symm

private theorem profile_reflection (f : ℂ → ℂ) (t : ℝ) :
    angularTrace f (period - t) = angularTrace f t := by
  unfold angularTrace
  rw [Complex.ofReal_sub, sub_eq_add_neg, add_comm]
  have p : (period : ℂ) = 2 * (Real.pi : ℂ) := by dsimp [period]; push_cast; rfl
  rw [p, Complex.cos_add_two_pi, Complex.cos_neg]

private theorem mode_reflection (k : ℤ) (t : ℝ) :
    fourierMode (-k) (period - t) = fourierMode k t := by
  unfold fourierMode
  have angle : ((↑(((-k : ℤ) : ℝ) * (period - t)) : ℂ) * I) =
      ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) + ((↑((k : ℝ) * t) : ℂ) * I) := by
    unfold period
    push_cast
    ring
  rw [angle, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Math Workspace anchor: h-1e522d4c7a7366a5
The two signed coefficients coincide by reflection on the actual integration interval. -/
theorem bernsteinCoefficients_even (f : ℂ → ℂ) (k : ℤ) :
    bernsteinCoefficients f (-k) = bernsteinCoefficients f k := by
  let g := fun t : ℝ => angularTrace f t * fourierMode (-k) t
  have same (t : ℝ) : angularTrace f t * fourierMode k t = g (period - t) := by
    simp only [g, profile_reflection, mode_reflection]
  simp only [bernsteinCoefficients, fourierCoefficient, complexPeriodMean, neg_neg]
  simp_rw [same]
  congr 1
  simpa only [sub_self, sub_zero, g] using
    intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := period) g period

private theorem chebyshev_eval_cos (n : ℕ) (t : ℝ) :
    (T ℂ (n : ℤ)).eval (Real.cos t : ℂ) = (Real.cos ((n : ℝ) * t) : ℂ) := by
  rw [Complex.ofReal_cos, T_complex_cos, Complex.ofReal_cos, Complex.ofReal_mul,
    Complex.ofReal_natCast, Int.cast_natCast]

private theorem mode_pair (f : ℂ → ℂ) (n : ℕ) (t : ℝ) :
    bernsteinCoefficients f (n : ℤ) * fourierMode (n : ℤ) t +
      bernsteinCoefficients f (-(n : ℤ)) * fourierMode (-(n : ℤ)) t =
      (2 : ℂ) * bernsteinCoefficients f n * (T ℂ (n : ℤ)).eval (Real.cos t : ℂ) := by
  rw [bernsteinCoefficients_even, chebyshev_eval_cos, Complex.ofReal_cos, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.cos]
  simp only [fourierMode, Int.cast_natCast, Int.cast_neg, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_neg]
  ring

private def chebyTerm (f : ℂ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  (2 : ℂ) * bernsteinCoefficients f (n + 1 : ℕ) * (T ℂ ((n + 1 : ℕ) : ℤ)).eval (x : ℂ)

private theorem summable_signed (f : ℂ → ℂ)
    (absolute : Summable (fun k : ℤ => ‖bernsteinCoefficients f k‖)) (t : ℝ) :
    Summable (fun k : ℤ => bernsteinCoefficients f k * fourierMode k t) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_fourierMode, mul_one] using absolute

private theorem plus_index_injective : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) :=
  fun i j h => by
    change ((i + 1 : ℕ) : ℤ) = ↑(j + 1 : ℕ) at h
    exact Nat.succ.inj (Int.ofNat.inj h)

private theorem minus_index_injective : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) :=
  fun _ _ h => plus_index_injective (neg_injective h)

set_option maxHeartbeats 450000 in
private theorem chebyshev_synthesis {f : ℂ → ℂ}
    (absolute : Summable (fun k : ℤ => ‖bernsteinCoefficients f k‖))
    (synthesized : ∀ t, angularTrace f t =
      ∑' k : ℤ, bernsteinCoefficients f k * fourierMode k t)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    f (x : ℂ) = bernsteinCoefficients f 0 + ∑' n : ℕ, chebyTerm f x n := by
  let t := Real.arccos x
  have cos_t : Real.cos t = x := Real.cos_arccos hx.1 hx.2
  let u := fun k : ℤ => bernsteinCoefficients f k * fourierMode k t
  have hu : Summable u := summable_signed f absolute t
  have pos_sum : Summable (fun n : ℕ => u ((n + 1 : ℕ) : ℤ)) :=
    hu.comp_injective plus_index_injective
  have neg_sum : Summable (fun n : ℕ => u (-((n + 1 : ℕ) : ℤ))) :=
    hu.comp_injective minus_index_injective
  have total :
      (∑' k : ℤ, u k) = (∑' n : ℕ, u ((n + 1 : ℕ) : ℤ)) + u 0 +
        (∑' n : ℕ, u (-((n + 1 : ℕ) : ℤ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tsum_of_add_one_of_neg_add_one (f := u) pos_sum neg_sum
  have identity (n : ℕ) :
      u ((n + 1 : ℕ) : ℤ) + u (-((n + 1 : ℕ) : ℤ)) = chebyTerm f x n := by
    simpa only [u, cos_t, chebyTerm] using mode_pair f (n + 1) t
  have split :
      (∑' k : ℤ, u k) = bernsteinCoefficients f 0 + ∑' n : ℕ, chebyTerm f x n := by
    have zero_term : u 0 = bernsteinCoefficients f 0 := by
      simp only [u, fourierMode, Int.cast_zero, zero_mul, ofReal_zero, Complex.exp_zero, mul_one]
    rw [← funext identity, Summable.tsum_add pos_sum neg_sum, total, zero_term]
    abel
  rw [← split, ← synthesized t]
  simp only [angularTrace, ← Complex.ofReal_cos, cos_t]

private def chebyshevTruncation (f : ℂ → ℂ) (m : ℕ) : ℂ[X] :=
  C (bernsteinCoefficients f 0) +
    ∑ n ∈ range m, C ((2 : ℂ) * bernsteinCoefficients f (n + 1 : ℕ)) * T ℂ ((n + 1 : ℕ) : ℤ)

private theorem chebyshevTruncation_degree (f : ℂ → ℂ) (m : ℕ) :
    (chebyshevTruncation f m).natDegree ≤ m := by
  unfold chebyshevTruncation
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · apply (natDegree_sum_le _ _).trans
    change (range m).sup (fun n => (C ((2 : ℂ) * bernsteinCoefficients f
      (n + 1 : ℕ)) * T ℂ ((n + 1 : ℕ) : ℤ)).natDegree) ≤ m
    rw [Finset.sup_le_iff]
    intro n hn
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add, natDegree_T, Int.natAbs_natCast]
    exact Nat.succ_le_of_lt (mem_range.mp hn)

private theorem chebyshev_term_bound {f : ℂ → ℂ} {ρ M : ℝ}
    (bound : ∀ k : ℤ, ‖bernsteinCoefficients f k‖ ≤ M * (ρ⁻¹) ^ k.natAbs)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    ‖chebyTerm f x n‖ ≤ 2 * M * (ρ⁻¹) ^ (n + 1) := by
  have hT : ‖(T ℂ ((n + 1 : ℕ) : ℤ)).eval (x : ℂ)‖ ≤ 1 := by
    rw [← Real.cos_arccos hx.1 hx.2, chebyshev_eval_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [chebyTerm, norm_mul, norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ (2 * ‖bernsteinCoefficients f (n + 1 : ℕ)‖) * 1 :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ 2 * M * (ρ⁻¹) ^ (n + 1) := by
      rw [mul_one, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Int.natAbs_natCast] using bound ((n + 1 : ℕ) : ℤ)

/-- Math Workspace anchor: h-1e522d4c7a7366a5
The original uniform truncation bound holds with complex coefficients. -/
theorem bernstein_chebyshev_approximation {f : ℂ → ℂ} {ρ M : ℝ} {U : Set ℂ}
    (hρ : 1 < ρ) (open_U : IsOpen U) (inside : bernsteinEllipse ρ ⊆ U)
    (holomorphic : DifferentiableOn ℂ f U)
    (boundary_bound : ∀ z ∈ bernsteinBoundary ρ, ‖f z‖ ≤ M) (m : ℕ) :
    ∃ p : ℂ[X], p.natDegree ≤ m ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖f (x : ℂ) - p.eval (x : ℂ)‖ ≤ 2 * M * (ρ⁻¹) ^ (m + 1) / (1 - ρ⁻¹) := by
  obtain ⟨bound, series⟩ := bernstein_fourier_data hρ open_U inside holomorphic boundary_bound
  have q0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hρ).le
  have q1 := inverse_small hρ
  refine ⟨chebyshevTruncation f m, chebyshevTruncation_degree f m, ?_⟩
  intro x hx
  have geom := summable_geometric_of_lt_one q0 q1
  have all_norm : Summable (fun n : ℕ => ‖chebyTerm f x n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (chebyshev_term_bound bound hx)
      ?_
    simpa only [pow_succ, mul_assoc, mul_left_comm] using (geom.mul_right (ρ⁻¹)).mul_left (2 * M)
  have rest :
      f (x : ℂ) - (chebyshevTruncation f m).eval (x : ℂ) =
        ∑' n : ℕ, chebyTerm f x (n + m) := by
    have expansion := chebyshev_synthesis (bernstein_absolute hρ bound) series hx
    have split := all_norm.of_norm.sum_add_tsum_nat_add m
    rw [expansion, ← split]
    simp only [chebyshevTruncation, eval_add, eval_C, eval_finset_sum, eval_mul, chebyTerm]
    abel
  have tail_bound (n : ℕ) :
      ‖chebyTerm f x (n + m)‖ ≤ (2 * M * (ρ⁻¹) ^ (m + 1)) * (ρ⁻¹) ^ n := by
    have h := chebyshev_term_bound bound hx (n + m)
    rw [show n + m + 1 = m + 1 + n by omega, pow_add, ← mul_assoc] at h
    exact h
  have absolute_tail : Summable (fun n : ℕ => ‖chebyTerm f x (n + m)‖) :=
    all_norm.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  rw [rest]
  calc
    _ ≤ ∑' n : ℕ, ‖chebyTerm f x (n + m)‖ := norm_tsum_le_tsum_norm absolute_tail
    _ ≤ ∑' n : ℕ, (2 * M * (ρ⁻¹) ^ (m + 1)) * (ρ⁻¹) ^ n :=
      absolute_tail.tsum_le_tsum tail_bound (geom.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one q0 q1, div_eq_mul_inv]

private def realCoefficients (p : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ range (p.natDegree + 1), monomial i (p.coeff i).re

private theorem realCoefficients_degree (p : ℂ[X]) :
    (realCoefficients p).natDegree ≤ p.natDegree := by
  unfold realCoefficients
  apply (natDegree_sum_le _ _).trans
  change (range (p.natDegree + 1)).sup
    (fun i => (monomial i (p.coeff i).re).natDegree) ≤ p.natDegree
  rw [Finset.sup_le_iff]
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem realCoefficients_eval (p : ℂ[X]) (x : ℝ) :
    (realCoefficients p).eval x = (p.eval (x : ℂ)).re := by
  rw [realCoefficients, eval_finset_sum, eval_eq_sum_range, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp [eval_monomial, ← Complex.ofReal_pow, Complex.mul_re]

/-- Math Workspace anchor: h-1e522d4c7a7366a5
The same bound gives the real polynomial used by a real Gauss–Legendre rule. -/
theorem bernstein_chebyshev_approximation_real {f : ℂ → ℂ} {ρ M : ℝ} {U : Set ℂ}
    (hρ : 1 < ρ) (open_U : IsOpen U) (inside : bernsteinEllipse ρ ⊆ U)
    (holomorphic : DifferentiableOn ℂ f U)
    (boundary_bound : ∀ z ∈ bernsteinBoundary ρ, ‖f z‖ ≤ M) (m : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      |(f (x : ℂ)).re - p.eval x| ≤ 2 * M * (ρ⁻¹) ^ (m + 1) / (1 - ρ⁻¹) := by
  obtain ⟨p, degree, bound⟩ := bernstein_chebyshev_approximation
    hρ open_U inside holomorphic boundary_bound m
  refine ⟨realCoefficients p, (realCoefficients_degree p).trans degree, fun x hx => ?_⟩
  rw [realCoefficients_eval, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (bound x hx)

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
