import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.ComplexStrip.Uniform
import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Infinite.FourierBound
import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Infinite.Truncation
import Mathlib.Analysis.Fourier.PoissonSummation

/-! # The infinite trapezoidal rule and the exact tanh–sinh error estimate -/

open Complex Filter MeasureTheory Set TopologicalSpace
open MathLibrary.NumericalAnalysis.Quadrature.Periodic (analyticStrip)
open scoped FourierTransform Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

private theorem summable_int_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℤ => q ^ k.natAbs) := by
  have h := summable_geometric_of_lt_one hq0 hq1
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

private theorem exp_int_decay (c : ℝ) (k : ℤ) :
    Real.exp (-c * |(k : ℝ)|) = Real.exp (-c) ^ k.natAbs := by
  rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]

private theorem off_zero_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : {k : ℤ // k ≠ 0}, q ^ k.val.natAbs) = 2 * (q / (1 - q)) := by
  have even : Function.Even (fun k : ℤ => q ^ k.natAbs) := fun k => by simp
  have split := (summable_int_geometric hq0 hq1).sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  rw [Finset.sum_singleton, tsum_int_eq_zero_add_two_mul_tsum_pnat even (summable_int_geometric hq0 hq1)] at split
  have tail := add_left_cancel split
  have one_side : (∑' k : ℕ+, q ^ ((k : ℕ) : ℤ).natAbs) = q / (1 - q) := by
    simp only [Int.natAbs_natCast]
    rw [tsum_pnat_eq_tsum_succ]
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
    exact mul_comm _ _
  rw [← tsum_congr_subtype (fun k : ℤ => q ^ k.natAbs)
    (fun _ => not_congr Finset.mem_singleton), tail, one_side, two_nsmul]
  ring

/-- Math Workspace anchor: h-7a0b921eca2a6487
The angular transform at the reciprocal grid point, with the Lebesgue scale included. -/
theorem scaled_grid_fourier (g : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (k : ℤ) :
    𝓕 (fun x : ℝ => g (x * h)) (k : ℝ) =
      h⁻¹ • angularFourier g (2 * Real.pi * (k : ℝ) / h) := by
  let F := fun x : ℝ => g x * Complex.exp ((-((2 * Real.pi * (k : ℝ) / h) * x) : ℝ) * I)
  have point (x : ℝ) :
      Complex.exp ((-2 * Real.pi * x * (k : ℝ) : ℝ) * I) • g (x * h) = F (h * x) := by
    rw [smul_eq_mul]
    change Complex.exp ((-2 * Real.pi * x * (k : ℝ) : ℝ) * I) * g (x * h) = _
    unfold F
    rw [mul_comm h x, mul_comm (g (x * h))]
    have freq : -2 * Real.pi * x * (k : ℝ) = -(2 * Real.pi * (k : ℝ) / h * (x * h)) := by
      field_simp [hh.ne']
    rw [freq]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [point]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh)]
  rfl

private theorem shifted_sample_bound {g : ℝ → ℂ} {A B h : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hh : 0 < h)
    (bound : ∀ t : ℝ, ‖g t‖ ≤ A * Real.exp (-B * Real.exp |t|)) (x : ℝ) (k : ℤ) :
    ‖g ((x + (k : ℝ)) * h)‖ ≤
      (A * Real.exp (B * h * |x|)) * Real.exp (-(B * h)) ^ k.natAbs := by
  have length : |(k : ℝ)| ≤ |x + (k : ℝ)| + |x| := by
    simpa only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using abs_sub_le (x + (k : ℝ)) 0 x
  have rate : -B * |(x + (k : ℝ)) * h| ≤ B * h * |x| + (-(B * h)) * |(k : ℝ)| := by
    rw [abs_mul, abs_of_pos hh]
    nlinarith [mul_le_mul_of_nonneg_left length (mul_nonneg hb.le hh.le)]
  calc
    _ ≤ A * Real.exp (-B * Real.exp |(x + (k : ℝ)) * h|) := bound _
    _ ≤ A * Real.exp (-B * |(x + (k : ℝ)) * h|) := mul_le_mul_of_nonneg_left (envelope_le_exp _ hb.le) ha
    _ ≤ A * Real.exp (B * h * |x| + (-(B * h)) * |(k : ℝ)|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate) ha
    _ = _ := by
      rw [Real.exp_add, exp_int_decay]
      ring

private theorem fourier_samples_bound {f : ℂ → ℂ} {width d A B h : ℝ}
    (hf : DifferentiableOn ℂ f (analyticStrip width)) (hd : d < width) (hd₀ : 0 < d)
    (ha : 0 ≤ A) (hb : 0 < B) (hh : 0 < h)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|)) (k : ℤ) :
    ‖angularFourier (fun x : ℝ => f (x : ℂ)) (2 * Real.pi * (k : ℝ) / h)‖ ≤
      boundaryMass f d * Real.exp (-(2 * Real.pi * d / h)) ^ k.natAbs := by
  rw [← exp_int_decay]
  convert angular_fourier_strip_bound hf hd hd₀.le ha hb bound (2 * Real.pi * (k : ℝ) / h) using 3
  rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  ring

/-- Math Workspace anchor: h-7a0b921eca2a6487
Poisson summation after rescaling, with absolute convergence of the two series. -/
theorem poisson_grid {f : ℂ → ℂ} {width d A B h : ℝ}
    (hf : DifferentiableOn ℂ f (analyticStrip width)) (hd : d < width) (hd₀ : 0 < d)
    (ha : 0 ≤ A) (hb : 0 < B) (hh : 0 < h)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|)) :
    Summable (fun k : ℤ => ‖f (Complex.ofReal ((k : ℝ) * h))‖) ∧
      Summable (fun k : ℤ => ‖angularFourier (fun x : ℝ => f (x : ℂ)) (2 * Real.pi * (k : ℝ) / h)‖) ∧
      infiniteSum (fun x : ℝ => f (x : ℂ)) h =
        ∑' k : ℤ, angularFourier (fun x : ℝ => f (x : ℂ)) (2 * Real.pi * (k : ℝ) / h) := by
  let g := fun x : ℝ => f (x : ℂ)
  let F := fun k : ℤ => angularFourier g (2 * Real.pi * (k : ℝ) / h)
  let q := Real.exp (-(B * h))
  let qF := Real.exp (-(2 * Real.pi * d / h))
  have real_bound (t : ℝ) : ‖g t‖ ≤ A * Real.exp (-B * Real.exp |t|) :=
    bound (t : ℂ) (by simpa using hd₀.le)
  have cont_g : Continuous g :=
    continuousOn_univ.mp (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun (x : ℝ) _ => by simpa [analyticStrip] using hd₀.trans hd))
  let scaled : C(ℝ, ℂ) := ⟨fun x : ℝ => g (x * h), cont_g.comp (by fun_prop)⟩
  have geom : Summable (fun k : ℤ => q ^ k.natAbs) :=
    summable_int_geometric (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb hh)))
  have grid_sum : Summable (fun k : ℤ => ‖g ((k : ℝ) * h)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      simpa [q] using shifted_sample_bound ha hb hh real_bound 0 k) (geom.mul_left A)
  have qF1 : qF < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have freq_sum : Summable (fun k : ℤ => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fourier_samples_bound hf hd hd₀ ha hb hh bound)
      ((summable_int_geometric (Real.exp_pos _).le qF1).mul_left (boundaryMass f d))
  have locally_sum : ∀ K : Compacts ℝ,
      Summable fun k : ℤ => ‖(scaled.comp (ContinuousMap.addRight k)).restrict K‖ := by
    intro K
    obtain ⟨R, contained⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp K.isCompact.isBounded
    let R' := max R 0
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (geom.mul_left (A * Real.exp (B * h * R')))
    intro k
    apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ (A * Real.exp (B * h * R')) * q ^ k.natAbs)).mpr
    intro x
    change ‖g ((x.val + (k : ℝ)) * h)‖ ≤ _
    have abs_le_R : |x.val| ≤ R' := by
      have in_ball := contained x.property
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at in_ball
      exact in_ball.trans (le_max_left _ _)
    have rate := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left abs_le_R (mul_nonneg hb.le hh.le))
    exact (shifted_sample_bound ha hb hh real_bound x.val k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rate ha) (by positivity [Real.exp_pos]))
  have freq_scale (k : ℤ) : 𝓕 (scaled : ℝ → ℂ) (k : ℝ) = h⁻¹ • F k := scaled_grid_fourier g hh k
  have transform_sum : Summable (fun k : ℤ => 𝓕 (scaled : ℝ → ℂ) (k : ℝ)) := by
    simp_rw [freq_scale, Complex.real_smul]
    exact freq_sum.of_norm.mul_left _
  have identity := Real.tsum_eq_tsum_fourier locally_sum transform_sum 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, freq_scale] at identity
  change (∑' j : ℤ, g ((j : ℝ) * h)) = ∑' k : ℤ, h⁻¹ • F k at identity
  refine ⟨grid_sum, freq_sum, ?_⟩
  change h • (∑' j : ℤ, g ((j : ℝ) * h)) = ∑' k : ℤ, F k
  rw [identity]
  simp only [Complex.real_smul, tsum_mul_left, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul]

/-- Math Workspace anchor: h-7a0b921eca2a6487
The exact infinite-grid discretization error, independently of any choice of cutoff. -/
theorem infinite_trapezoid_step {f : ℂ → ℂ} {width d A B h : ℝ}
    (hf : DifferentiableOn ℂ f (analyticStrip width)) (hd : d < width) (hd₀ : 0 < d)
    (ha : 0 ≤ A) (hb : 0 < B) (hh : 0 < h)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|)) :
    Summable (fun k : ℤ => ‖f (Complex.ofReal ((k : ℝ) * h))‖) ∧
      ‖(∫ x : ℝ, f (x : ℂ)) - infiniteSum (fun x : ℝ => f (x : ℂ)) h‖ ≤
        stepBound (boundaryMass f d) d h := by
  obtain ⟨grid_sum, absolute, poisson⟩ := poisson_grid hf hd hd₀ ha hb hh bound
  refine ⟨grid_sum, ?_⟩
  let F := fun k : ℤ => angularFourier (fun x : ℝ => f (x : ℂ)) (2 * Real.pi * (k : ℝ) / h)
  let rate :=  2 * Real.pi * d / h
  let q := Real.exp (-rate)
  have positive : 0 < rate := by dsimp [rate]; positivity
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr positive)
  have split := absolute.of_norm.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  change (∑ j ∈ ({0} : Finset ℤ), F j) + (∑' j : {k : ℤ // k ∉ ({0} : Finset ℤ)}, F j.val) =
    ∑' j : ℤ, F j at split
  have zero_term : F 0 = ∫ x : ℝ, f (x : ℂ) := by simp [F]
  rw [Finset.sum_singleton, zero_term] at split
  rw [poisson, ← split, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  have comp_sum : Summable (fun j : {k : ℤ // k ∉ ({0} : Finset ℤ)} => ‖F j.val‖) :=
    absolute.comp_injective Subtype.val_injective
  calc
    _ ≤ ∑' j : {k : ℤ // k ∉ ({0} : Finset ℤ)}, ‖F j.val‖ := norm_tsum_le_tsum_norm comp_sum
    _ ≤ ∑' j : {k : ℤ // k ∉ ({0} : Finset ℤ)}, boundaryMass f d * q ^ j.val.natAbs :=
      comp_sum.tsum_le_tsum (fun j => fourier_samples_bound hf hd hd₀ ha hb hh bound j.val)
        (((summable_int_geometric q0 q1).comp_injective Subtype.val_injective).mul_left _)
    _ = _ := by
      rw [tsum_mul_left, tsum_congr_subtype (fun k : ℤ => q ^ k.natAbs)
        (fun _ => not_congr Finset.mem_singleton), off_zero_geometric q0 q1]
      change boundaryMass f d * (2 * (q / (1 - q))) = 2 * boundaryMass f d / (Real.exp rate - 1)
      have exp_nonzero := (Real.exp_pos rate).ne'
      have exp_ne_one : Real.exp rate ≠ 1 := (Real.one_lt_exp_iff.mpr positive).ne'
      simp only [q, Real.exp_neg]
      field_simp [exp_nonzero, exp_ne_one]

/-- Math Workspace anchor: h-7a0b921eca2a6487
The full step and truncation error for the actual tanh–sinh profile. -/
theorem tanhSinh_trapezoidal_error {α β d h A B : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {w : ℂ → ℂ} (entire : Differentiable ℂ w) (hd₀ : 0 < d) (hd : d < halfWidth)
    (hh : 0 < h) (ha : 0 ≤ A) (hb : 0 < B)
    (bound : ∀ z : ℂ, |z.im| ≤ d →
      ‖complexProfile α β w z‖ ≤ A * Real.exp (-B * Real.exp |z.re|)) (N : ℕ) :
    ‖(∫ x in (-1 : ℝ)..1, originalIntegrand α β (fun t : ℝ => w (t : ℂ)) x) -
      truncatedSum (transformedIntegrand α β (fun t : ℝ => w (t : ℂ))) h N‖ ≤
        stepBound (boundaryMass (complexProfile α β w) d) d h + tailBound A B h N := by
  let f := complexProfile α β w
  let g := fun x : ℝ => f (x : ℂ)
  have complete :
      (∫ x in (-1 : ℝ)..1, originalIntegrand α β (fun t : ℝ => w (t : ℂ)) x) =
        ∫ t : ℝ, transformedIntegrand α β (fun s : ℝ => w (s : ℂ)) t :=
    (tanhSinh_change_of_variables hα hβ
      (entire.continuous.comp Complex.continuous_ofReal).continuousOn).2.2
  have trace : g = transformedIntegrand α β (fun t : ℝ => w (t : ℂ)) :=
    funext (complexProfile_trace α β w)
  have axis (t : ℝ) : ‖g t‖ ≤ A * Real.exp (-B * Real.exp |t|) :=
    bound (t : ℂ) (by simpa using hd₀.le)
  obtain ⟨grid_sum, step⟩ := infinite_trapezoid_step
    (complexProfile_analytic α β entire).differentiableOn hd hd₀ ha hb hh bound
  have tail := infinite_trapezoid_tail (g := g) ha hb hh grid_sum axis N
  rw [complete, ← trace]
  change ‖(∫ x : ℝ, g x) - truncatedSum g h N‖ ≤ stepBound (boundaryMass f d) d h + tailBound A B h N
  have decomp : (∫ x : ℝ, g x) - truncatedSum g h N =
      ((∫ x : ℝ, g x) - infiniteSum g h) + (infiniteSum g h - truncatedSum g h N) := by abel
  rw [decomp]
  exact (norm_add_le _ _).trans (add_le_add step tail)

/-- Math Workspace anchor: h-7a0b921eca2a6487
The constants promised by the strip lemma yield (14.3) simultaneously for every grid. -/
theorem tanhSinh_trapezoidal_error_exists {α β d : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {w : ℂ → ℂ} (entire : Differentiable ℂ w) (hd₀ : 0 < d) (hd : d < halfWidth) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (∀ z : ℂ, |z.im| ≤ d → ‖complexProfile α β w z‖ ≤ A * Real.exp (-B * Real.exp |z.re|)) ∧
      ∀ {h : ℝ}, 0 < h → ∀ N : ℕ,
        ‖(∫ x in (-1 : ℝ)..1, originalIntegrand α β (fun t : ℝ => w (t : ℂ)) x) -
          truncatedSum (transformedIntegrand α β (fun t : ℝ => w (t : ℂ))) h N‖ ≤
            stepBound (boundaryMass (complexProfile α β w) d) d h + tailBound A B h N := by
  obtain ⟨A, B, ha, hb, bound⟩ := complexProfile_double_exponential hα hβ entire hd₀ hd
  exact ⟨A, B, ha, hb, bound, fun hh N => tanhSinh_trapezoidal_error hα hβ entire hd₀ hd hh ha.le hb bound N⟩

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh
