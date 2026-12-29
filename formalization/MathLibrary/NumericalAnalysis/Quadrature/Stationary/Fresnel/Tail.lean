import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Uniform Gaussian tails and the ordinary improper limit -/

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

/-- The damped quadratic kernel, including parameters on the imaginary axis. -/
def gaussianKernel (c : ℂ) (x : ℝ) : ℂ := Complex.exp (-c * (x : ℂ) ^ 2)

theorem gaussianKernel_continuous (c : ℂ) : Continuous (gaussianKernel c) := by
  unfold gaussianKernel
  fun_prop

theorem gaussianKernel_even (c : ℂ) : Function.Even (gaussianKernel c) := by
  intro x
  simp [gaussianKernel]

theorem gaussianKernel_norm_le_one {c : ℂ} (hc : 0 ≤ c.re) (x : ℝ) :
    ‖gaussianKernel c x‖ ≤ 1 := by
  rw [gaussianKernel, norm_cexp_neg_mul_sq]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg x))

theorem gaussianKernel_deriv (c : ℂ) (x : ℝ) :
    HasDerivAt (gaussianKernel c) ((-2 * c) * (x : ℂ) * gaussianKernel c x) x := by
  have d := ((Complex.hasDerivAt_exp (-c * (x : ℂ) ^ 2)).comp (x : ℂ)
    (((hasDerivAt_id (x : ℂ)).pow 2).const_mul (-c))).comp_ofReal
  convert d using 1
  simp [gaussianKernel]
  ring

private theorem reciprocal_abs_integrable {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi L) := by
  apply (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hL).congr_fun _ measurableSet_Ioi
  intro t ht
  have positive : 0 ≤ t := hL.le.trans ht.le
  change t ^ (-(2 : ℝ)) = (t ^ (2 : ℕ))⁻¹
  rw [Real.rpow_neg positive, Real.rpow_ofNat]

private theorem tail_correction_integrable {c : ℂ} (hc : 0 ≤ c.re) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun x : ℝ => gaussianKernel c x / (x : ℂ) ^ 2) (Ioi L) := by
  have continuous : ContinuousOn (fun x : ℝ => gaussianKernel c x / (x : ℂ) ^ 2) (Ioi L) :=
    (gaussianKernel_continuous c).continuousOn.div (Complex.continuous_ofReal.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hL.trans hx).ne'))
  refine (reciprocal_abs_integrable hL).mono' (continuous.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have xpos := hL.trans hx
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos xpos, ← one_div]
  exact div_le_div_of_nonneg_right (gaussianKernel_norm_le_one hc x) (sq_nonneg x)

private theorem finite_reciprocal_sq {L R : ℝ} (hL : 0 < L) (order : L ≤ R) :
    (∫ x in L..R, (x ^ 2)⁻¹) = L⁻¹ - R⁻¹ := by
  have d (x : ℝ) (hx : x ∈ uIcc L R) : HasDerivAt (fun y : ℝ => -y⁻¹) (x ^ 2)⁻¹ x := by
    rw [uIcc_of_le order] at hx
    simpa only [neg_neg] using (hasDerivAt_inv (hL.trans_le hx.1).ne').neg
  have cont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Icc L R) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero _ (hL.trans_le hx.1).ne')
  rw [integral_eq_sub_of_hasDerivAt d (cont.intervalIntegrable_of_Icc order)]
  ring

/-- Math Workspace anchor: h-84ee15f375cfe050
The exact finite integration by parts formula behind the uniform tail bound. -/
theorem gaussian_tail_parts {c : ℂ} (cn : c ≠ 0) {L R : ℝ} (hL : 0 < L) (order : L ≤ R) :
    (∫ x in L..R, gaussianKernel c x) =
      (gaussianKernel c R / (R : ℂ) - gaussianKernel c L / (L : ℂ) +
        ∫ x in L..R, gaussianKernel c x / (x : ℂ) ^ 2) / (-2 * c) := by
  let K := -2 * c
  let g := gaussianKernel c
  let u := fun x : ℝ => (x : ℂ)⁻¹
  let du := fun x : ℝ => -((x : ℂ) ^ 2)⁻¹
  let v' := fun x : ℝ => K * (x : ℂ) * g x
  have kn : K ≠ 0 := mul_ne_zero (by norm_num) cn
  have x_ne (x : ℝ) (hx : x ∈ uIcc L R) : (x : ℂ) ≠ 0 := by
    rw [uIcc_of_le order] at hx
    exact Complex.ofReal_ne_zero.mpr (hL.trans_le hx.1).ne'
  have cont_u : ContinuousOn u (uIcc L R) :=
    Complex.continuous_ofReal.continuousOn.inv₀ x_ne
  have cont_du : ContinuousOn du (uIcc L R) :=
    (((Complex.continuous_ofReal.pow 2).continuousOn.inv₀
      (fun x hx => pow_ne_zero _ (x_ne x hx)))).neg
  have cont_v' : Continuous v' :=
    (continuous_const.mul Complex.continuous_ofReal).mul (gaussianKernel_continuous c)
  have u_derivative (x : ℝ) (hx : x ∈ Ioo (min L R) (max L R)) : HasDerivAt u (du x) x :=
    (hasDerivAt_inv (x_ne x (Ioo_subset_Icc_self hx))).comp_ofReal
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cont_u
    (gaussianKernel_continuous c).continuousOn u_derivative (fun x _ => gaussianKernel_deriv c x)
    (cont_du.intervalIntegrable) (cont_v'.intervalIntegrable L R)
  change (∫ x in L..R, u x * v' x) = u R * g R - u L * g L - ∫ x in L..R, du x * g x at parts
  have left : (∫ x in L..R, u x * v' x) = K * ∫ x in L..R, g x := by
    calc
      _ = ∫ x in L..R, K * g x := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp [u, v']
        field_simp [x_ne x hx]
      _ = _ := intervalIntegral.integral_const_mul K g
  have right : (∫ x in L..R, du x * g x) = -(∫ x in L..R, g x / (x : ℂ) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [du]
    ring
  rw [left, right] at parts
  change (∫ x in L..R, g x) = (g R / (R : ℂ) - g L / (L : ℂ) +
    ∫ x in L..R, g x / (x : ℂ) ^ 2) / K
  apply (eq_div_iff kn).mpr
  rw [mul_comm, parts]
  dsimp [u]
  simp only [div_eq_mul_inv]
  ring

/-- Math Workspace anchor: h-84ee15f375cfe050
The finite tail bound is uniform all the way down to zero damping. -/
theorem gaussian_tail_bound {c : ℂ} (hc : 0 ≤ c.re) (cn : c ≠ 0) {L R : ℝ}
    (hL : 0 < L) (order : L ≤ R) :
    ‖∫ x in L..R, gaussianKernel c x‖ ≤ 2 / (‖(-2 : ℂ) * c‖ * L) := by
  have bound_reciprocal {x : ℝ} (hx : 0 < x) : ‖gaussianKernel c x / (x : ℂ)‖ ≤ x⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, ← one_div]
    exact div_le_div_of_nonneg_right (gaussianKernel_norm_le_one hc x) hx.le
  have cont :
      ContinuousOn (fun x : ℝ => gaussianKernel c x / (x : ℂ) ^ 2) (Icc L R) :=
    (gaussianKernel_continuous c).continuousOn.div (Complex.continuous_ofReal.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hL.trans_le hx.1).ne'))
  have envelope : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Icc L R) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero _ (hL.trans_le hx.1).ne')
  have error_integral :
      ‖∫ x in L..R, gaussianKernel c x / (x : ℂ) ^ 2‖ ≤ L⁻¹ - R⁻¹ := by
    rw [← finite_reciprocal_sq hL order]
    refine (intervalIntegral.norm_integral_le_integral_norm order).trans ?_
    apply intervalIntegral.integral_mono_on order (cont.norm.intervalIntegrable_of_Icc order)
      (envelope.intervalIntegrable_of_Icc order)
    intro x hx
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hL.trans_le hx.1), ← one_div]
    exact div_le_div_of_nonneg_right (gaussianKernel_norm_le_one hc x) (sq_nonneg x)
  have hb := (norm_add_le (gaussianKernel c R / (R : ℂ) - gaussianKernel c L / (L : ℂ))
    (∫ x in L..R, gaussianKernel c x / (x : ℂ) ^ 2)).trans
    (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (bound_reciprocal (hL.trans_le order)) (bound_reciprocal hL))) error_integral)
  rw [gaussian_tail_parts cn hL order, norm_div]
  calc
    _ ≤ (R⁻¹ + L⁻¹ + (L⁻¹ - R⁻¹)) / ‖(-2 : ℂ) * c‖ :=
      div_le_div_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by ring

/-- Explicit value for the convergent positive tail, using only an absolutely integrable correction. -/
def gaussianTail (c : ℂ) (L : ℝ) : ℂ :=
  (-gaussianKernel c L / (L : ℂ) + ∫ x in Ioi L, gaussianKernel c x / (x : ℂ) ^ 2) / (-2 * c)

/-- Math Workspace anchor: h-84ee15f375cfe050
The actual finite tails converge to the displayed improper tail. -/
theorem gaussian_tail_tendsto {c : ℂ} (hc : 0 ≤ c.re) (cn : c ≠ 0) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun R : ℝ => ∫ x in L..R, gaussianKernel c x) atTop (𝓝 (gaussianTail c L)) := by
  have boundary : Tendsto (fun R : ℝ => gaussianKernel c R / (R : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, ← one_div]
    exact div_le_div_of_nonneg_right (gaussianKernel_norm_le_one hc R) hR.le
  have correction :=
    intervalIntegral_tendsto_integral_Ioi L (tail_correction_integrable hc hL) tendsto_id
  have limit := ((boundary.sub_const (gaussianKernel c L / (L : ℂ))).add correction).div_const (-2 * c)
  have formula : Tendsto (fun R : ℝ =>
    (gaussianKernel c R / (R : ℂ) - gaussianKernel c L / (L : ℂ) +
      ∫ x in L..R, gaussianKernel c x / (x : ℂ) ^ 2) / (-2 * c)) atTop (𝓝 (gaussianTail c L)) := by
    simpa [gaussianTail, neg_div] using limit
  exact formula.congr' (by filter_upwards [eventually_ge_atTop L] with R hR; exact (gaussian_tail_parts cn hL hR).symm)

theorem gaussian_tail_improper_bound {c : ℂ} (hc : 0 ≤ c.re) (cn : c ≠ 0) {L : ℝ} (hL : 0 < L) :
    ‖gaussianTail c L‖ ≤ 2 / (‖(-2 : ℂ) * c‖ * L) :=
  le_of_tendsto (gaussian_tail_tendsto hc cn hL).norm
    ((eventually_ge_atTop L).mono (fun _ hR => gaussian_tail_bound hc cn hL hR))

/-- The positive half of the ordinary improper integral, with its finite first portion. -/
def gaussianHalf (c : ℂ) : ℂ := (∫ x in (0 : ℝ)..1, gaussianKernel c x) + gaussianTail c 1

theorem gaussian_half_tendsto {c : ℂ} (hc : 0 ≤ c.re) (cn : c ≠ 0) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, gaussianKernel c x) atTop (𝓝 (gaussianHalf c)) := by
  exact ((gaussian_tail_tendsto hc cn (by norm_num : (0 : ℝ) < 1)).const_add
    (∫ x in (0 : ℝ)..1, gaussianKernel c x)).congr (fun R => integral_add_adjacent_intervals
      ((gaussianKernel_continuous c).intervalIntegrable _ _) ((gaussianKernel_continuous c).intervalIntegrable _ _))

/-- The finite positive cutoff differs from the ordinary half-line integral by the proven tail. -/
theorem gaussian_half_minus_cutoff {c : ℂ} (hc : 0 ≤ c.re) (cn : c ≠ 0) {L : ℝ} (hL : 0 < L) :
    gaussianHalf c - (∫ x in (0 : ℝ)..L, gaussianKernel c x) = gaussianTail c L := by
  have residual := (gaussian_half_tendsto hc cn).sub_const (∫ x in (0 : ℝ)..L, gaussianKernel c x)
  apply tendsto_nhds_unique residual
  exact (gaussian_tail_tendsto hc cn hL).congr (fun R => by
    rw [← integral_add_adjacent_intervals ((gaussianKernel_continuous c).intervalIntegrable 0 L)
      ((gaussianKernel_continuous c).intervalIntegrable L R)]
    abel)

/-- Math Workspace anchor: h-84ee15f375cfe050
For positive damping this ordinary improper value is the actual half-line Bochner integral. -/
theorem gaussian_half_of_pos {c : ℂ} (hp : 0 < c.re) :
    gaussianHalf c = (Real.pi / c : ℂ) ^ (1 / 2 : ℂ) / 2 := by
  have cn : c ≠ 0 := by intro h; rw [h, Complex.zero_re] at hp; exact (lt_irrefl _ hp)
  rw [← integral_gaussian_complex_Ioi hp]
  exact tendsto_nhds_unique (gaussian_half_tendsto hp.le cn)
    (intervalIntegral_tendsto_integral_Ioi 0 (integrable_cexp_neg_mul_sq hp).integrableOn tendsto_id)

/-- Transfer a regularized value to the ordinary improper integral using uniformly small tails. -/
theorem improper_eq_of_uniform_tail {δ : Filter ℝ} [NeBot δ]
    {v : ℝ → ℝ → ℂ} {regularized : ℝ → ℂ} {error : ℝ → ℝ} {F G : ℂ}
    (regularized_limit : Tendsto regularized δ (𝓝 G))
    (truncated_limit : ∀ R > 0, Tendsto (fun η => v η R) δ (𝓝 (v 0 R)))
    (tail : ∀ R > 0, ∀ᶠ η in δ, ‖regularized η - v η R‖ ≤ error R)
    (improper_limit : Tendsto (v 0) atTop (𝓝 F)) (vanishes : Tendsto error atTop (𝓝 0)) :
    F = G := by
  have cutoff (R : ℝ) (hR : 0 < R) : ‖G - v 0 R‖ ≤ error R :=
    le_of_tendsto ((regularized_limit.sub (truncated_limit R hR)).norm) (tail R hR)
  have zero : Tendsto (fun R : ℝ => G - v 0 R) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono cutoff) vanishes
  have eq := tendsto_nhds_unique (tendsto_const_nhds.sub improper_limit) zero
  exact (sub_eq_zero.mp eq).symm

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
