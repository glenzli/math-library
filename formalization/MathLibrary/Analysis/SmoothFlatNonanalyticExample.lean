import MathLibrary.Analysis.Taylor
import Mathlib.Data.Real.Sign

/-!
# The odd flat exponential

The even flat exponential supplies the derivatives on each half-axis. Its
zero derivative values allow multiplication by the sign at the origin.
-/

open Filter Polynomial Set
open scoped Topology

namespace MathLibrary.Analysis

private noncomputable def evenFlatExp (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-1 / x ^ 2)

private theorem evenFlatExp_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) evenFlatExp :=
  smooth_flat_exp_square.1

private theorem evenFlatExp_jet_zero (n : ℕ) : iteratedDeriv n evenFlatExp 0 = 0 :=
  smooth_flat_exp_square.2.1 n

/-- The textbook odd flat function, with the value zero at the origin. -/
noncomputable def smoothOddFlatExp (x : ℝ) : ℝ :=
  Real.sign x * evenFlatExp x

@[simp]
theorem smoothOddFlatExp_zero : smoothOddFlatExp 0 = 0 := by
  simp [smoothOddFlatExp]

theorem smoothOddFlatExp_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    smoothOddFlatExp x = Real.sign x * Real.exp (-1 / x ^ 2) := by
  simp [smoothOddFlatExp, evenFlatExp, hx]

theorem smoothOddFlatExp_odd : Function.Odd smoothOddFlatExp := by
  intro x
  have hEven : evenFlatExp (-x) = evenFlatExp x := by simp [evenFlatExp]
  rw [smoothOddFlatExp, smoothOddFlatExp, Real.sign_neg, hEven, neg_mul]

theorem smoothOddFlatExp_ne_zero {x : ℝ} (hx : x ≠ 0) : smoothOddFlatExp x ≠ 0 := by
  rw [smoothOddFlatExp_eq_of_ne_zero hx]
  exact mul_ne_zero (fun h => hx (Real.sign_eq_zero_iff.mp h)) (Real.exp_ne_zero _)

private theorem hasDerivAt_sign_mul {h : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt h d x)
    (hz : x = 0 → h x = 0 ∧ d = 0) :
    HasDerivAt (fun t => Real.sign t * h t) (Real.sign x * d) x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨hh, rfl⟩ := hz rfl
    have hSlope : slope h 0 = fun t => h t / t := by
      funext t
      simp [slope_def_field, hh]
    have hRatio : Tendsto (fun t => h t / t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      hSlope ▸ hasDerivAt_iff_tendsto_slope.mp hd
    have hNorm : Tendsto (fun t => ‖h t / t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [norm_zero] using hRatio.norm
    rw [mul_zero, hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hNorm
    have hSign : ‖Real.sign t‖ ≤ 1 := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · simp [Real.sign_of_neg ht]
      · simp
      · simp [Real.sign_of_pos ht]
    simp only [slope_def_field, Real.sign_zero, zero_mul, sub_zero, mul_div_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hSign
  · apply (hd.const_mul (Real.sign x)).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne hx with hNeg | hPos
    · filter_upwards [gt_mem_nhds hNeg] with y hy
      rw [Real.sign_of_neg hy, Real.sign_of_neg hNeg]
    · filter_upwards [lt_mem_nhds hPos] with y hy
      rw [Real.sign_of_pos hy, Real.sign_of_pos hPos]

private theorem hasDerivAt_signed_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => Real.sign t * iteratedDeriv n evenFlatExp t)
      (Real.sign x * iteratedDeriv (n + 1) evenFlatExp x) x := by
  have hlt : (n : WithTop ℕ∞) < (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)
  have hd := (evenFlatExp_smooth.differentiable_iteratedDeriv n hlt x).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  refine hasDerivAt_sign_mul hd ?_
  rintro rfl
  exact ⟨evenFlatExp_jet_zero n, evenFlatExp_jet_zero (n + 1)⟩

private theorem iteratedDeriv_oddFlat_eq (n : ℕ) :
    iteratedDeriv n smoothOddFlatExp = fun x => Real.sign x * iteratedDeriv n evenFlatExp x := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_signed_derivative n x).deriv

/-- All orders, including the zeroth, have actual jet value zero. -/
theorem smoothOddFlatExp_iteratedDeriv_zero (n : ℕ) : iteratedDeriv n smoothOddFlatExp 0 = 0 := by
  rw [iteratedDeriv_oddFlat_eq n]
  simp

theorem smoothOddFlatExp_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) smoothOddFlatExp := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iteratedDeriv_oddFlat_eq n]
  exact fun x => (hasDerivAt_signed_derivative n x).differentiableAt

private theorem hasDerivAt_evenFlat_polynomial (p : ℝ[X]) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => p.eval t⁻¹ * evenFlatExp t)
      ((2 * X ^ 3 * p - X ^ 2 * p.derivative).eval x⁻¹ * evenFlatExp x) x := by
  have hi := hasDerivAt_inv hx
  have hPoly := (p.hasDerivAt x⁻¹).comp x hi
  have hExp := (hi.pow 2).neg.exp
  have hNear : (fun t => p.eval t⁻¹ * evenFlatExp t) =ᶠ[𝓝 x]
      (fun t => p.eval t⁻¹ * Real.exp (-(t⁻¹ ^ 2))) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simp [evenFlatExp, ht, div_eq_mul_inv, inv_pow]
  convert (hPoly.mul hExp).congr_of_eventuallyEq hNear using 1
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_ofNat, evenFlatExp, if_neg hx, div_eq_mul_inv, inv_pow, Function.comp_apply,
    Pi.neg_apply, Pi.pow_apply]
  ring_nf

private theorem iteratedDeriv_evenFlat_polynomial (n : ℕ) :
    ∃ p : ℝ[X], ∀ x : ℝ, x ≠ 0 → iteratedDeriv n evenFlatExp x = p.eval x⁻¹ * evenFlatExp x := by
  induction n with
  | zero => exact ⟨1, fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨2 * X ^ 3 * p - X ^ 2 * p.derivative, fun x hx => ?_⟩
    have hNear : iteratedDeriv n evenFlatExp =ᶠ[𝓝 x] fun t => p.eval t⁻¹ * evenFlatExp t := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact hp t ht
    rw [iteratedDeriv_succ]
    exact ((hasDerivAt_evenFlat_polynomial p hx).congr_of_eventuallyEq hNear).deriv

/-- On each punctured half-axis the nth derivative is an inverse-power
polynomial times the exponential, with the corresponding sign. -/
theorem smoothOddFlatExp_iteratedDeriv_polynomial (n : ℕ) :
    ∃ p : ℝ[X], ∀ x : ℝ, x ≠ 0 →
      iteratedDeriv n smoothOddFlatExp x = Real.sign x * p.eval x⁻¹ * Real.exp (-1 / x ^ 2) := by
  obtain ⟨p, hp⟩ := iteratedDeriv_evenFlat_polynomial n
  refine ⟨p, fun x hx => ?_⟩
  rw [iteratedDeriv_oddFlat_eq n]
  change Real.sign x * iteratedDeriv n evenFlatExp x = _
  rw [hp x hx, evenFlatExp, if_neg hx, mul_assoc]

/-- Both the derivatives and their first difference quotients vanish at
the origin in the limit. -/
theorem smoothOddFlatExp_iteratedDeriv_decay (n : ℕ) :
    Tendsto (iteratedDeriv n smoothOddFlatExp) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun x => iteratedDeriv n smoothOddFlatExp x / x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have h := hasDerivAt_signed_derivative n 0
  rw [← iteratedDeriv_oddFlat_eq n, Real.sign_zero, zero_mul] at h
  refine ⟨?_, ?_⟩
  · have hCont := h.continuousAt.tendsto
    rwa [smoothOddFlatExp_iteratedDeriv_zero n] at hCont
  · have hSlope : slope (iteratedDeriv n smoothOddFlatExp) 0 =
        fun x => iteratedDeriv n smoothOddFlatExp x / x := by
      funext x
      simp [slope_def_field, smoothOddFlatExp_iteratedDeriv_zero n]
    exact hSlope ▸ hasDerivAt_iff_tendsto_slope.mp h

/-- The actual Taylor series is zero, whereas the odd flat exponential is
nonzero at every punctured point. -/
theorem smoothOddFlatExp_not_analyticAt_zero : ¬ AnalyticAt ℝ smoothOddFlatExp 0 := by
  intro h
  have hZeroSeries : FormalMultilinearSeries.ofScalars ℝ
      (fun n => iteratedDeriv n smoothOddFlatExp 0 / (n.factorial : ℝ)) = 0 := by
    ext n
    simp [smoothOddFlatExp_iteratedDeriv_zero]
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (h.hasFPowerSeriesAt.locally_zero_iff.mpr hZeroSeries)
  have hPos : 0 < r / 2 := half_pos hr
  have hMem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hPos]
    exact half_lt_self hr
  exact smoothOddFlatExp_ne_zero hPos.ne' (hBall hMem)

end MathLibrary.Analysis
