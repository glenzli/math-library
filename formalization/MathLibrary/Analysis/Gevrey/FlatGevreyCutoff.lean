import MathLibrary.Analysis.Gevrey.GevreyFlatCutoffDefinition
import MathLibrary.Analysis.Gevrey.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Filter Metric Set
open scoped ContDiff Topology

theorem gevreyFlatCutoff_one : gevreyFlatCutoff 1 = expNegInvGlue := by
  funext x
  by_cases hx : 0 < x
  · simp [gevreyFlatCutoff, expNegInvGlue, hx, Real.rpow_neg_one]
  · simp [gevreyFlatCutoff, expNegInvGlue, hx, le_of_not_gt hx]

private noncomputable def cutoffGerm (p x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((x ^ (-p) : ℝ) : ℂ) * (z / (x : ℂ)) ^ ((-p : ℝ) : ℂ))

private theorem cutoffGerm_differentiableOn (p x : ℝ) :
    DifferentiableOn ℂ (cutoffGerm p x)
      ((fun z : ℂ => z / (x : ℂ)) ⁻¹' Complex.slitPlane) := by
  intro z hz
  have hPower := (differentiableAt_id.div_const (x : ℂ)).cpow_const
    (show z / (x : ℂ) ∈ Complex.slitPlane from hz)
    (c := ((-p : ℝ) : ℂ))
  exact ((hPower.const_mul (-((x ^ (-p) : ℝ) : ℂ))).cexp).differentiableWithinAt

private theorem cutoffGerm_eqOn_real (p : ℝ) {x : ℝ} (hx : 0 < x) :
    EqOn (fun y : ℝ => (cutoffGerm p x (y : ℂ)).re) (gevreyFlatCutoff p) (Ioi 0) := by
  intro y hy
  have hy' : 0 < y := hy
  have hDiv : 0 ≤ y / x := (div_pos hy' hx).le
  have hPower : x ^ (-p) * (y / x) ^ (-p) = y ^ (-p) := by
    rw [← Real.mul_rpow hx.le hDiv, mul_comm x, div_mul_cancel₀ y hx.ne']
  have hExponent : -((x ^ (-p) : ℝ) : ℂ) * ((y : ℂ) / (x : ℂ)) ^ ((-p : ℝ) : ℂ) =
      ((-(y ^ (-p)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_cpow hDiv, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, neg_mul, hPower]
  change (cutoffGerm p x (y : ℂ)).re = gevreyFlatCutoff p y
  rw [cutoffGerm, hExponent, ← Complex.ofReal_exp, Complex.ofReal_re, gevreyFlatCutoff, if_pos hy']

private theorem half_le_re_cpow_on_small_ball (p : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ z : ℂ, ‖z - 1‖ ≤ θ → (1 / 2 : ℝ) ≤ (z ^ ((-p : ℝ) : ℂ)).re := by
  have hCont : ContinuousAt (fun z : ℂ => (z ^ ((-p : ℝ) : ℂ)).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_cpow_const Complex.one_mem_slitPlane)
  have hNear : ∀ᶠ z in 𝓝 (1 : ℂ), (1 / 2 : ℝ) < (z ^ ((-p : ℝ) : ℂ)).re := by
    apply hCont.eventually
    apply lt_mem_nhds
    simp only [Complex.one_cpow, Complex.one_re]
    norm_num
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨min (r / 2) (1 / 2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro z hz
  have hzr : z ∈ ball (1 : ℂ) r := by
    rw [mem_ball, dist_eq_norm]
    exact hz.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  exact (hBall hzr).le

private theorem div_sub_one_norm_le {x θ : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ closedBall (x : ℂ) (θ * x)) : ‖z / (x : ℂ) - 1‖ ≤ θ := by
  have hnx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hn : ‖z - (x : ℂ)‖ ≤ θ * x := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  have hSub : z / (x : ℂ) - 1 = (z - (x : ℂ)) / (x : ℂ) := by
    rw [sub_div, div_self hnx]
  rw [hSub, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le]
  exact (div_le_iff₀ hx).mpr hn

private theorem iteratedDeriv_real_part {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (n : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    iteratedDeriv n (fun y : ℝ => (F (y : ℂ)).re) x = (iteratedDeriv n F (x : ℂ)).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hNear : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ U :=
      Complex.continuous_ofReal.continuousAt (hU.mem_nhds hx)
    have hEq : iteratedDeriv n (fun y : ℝ => (F (y : ℂ)).re) =ᶠ[𝓝 x]
        (fun y : ℝ => (iteratedDeriv n F (y : ℂ)).re) := by
      filter_upwards [hNear] with y hy using ih hy
    have hAnalytic : AnalyticAt ℂ (iteratedDeriv n F) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hF.analyticAt (hU.mem_nhds hx)).iterated_deriv n
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hEq.deriv_eq]
    exact hAnalytic.differentiableAt.hasDerivAt.real_of_complex.deriv

/-- A single relative radius gives the Cauchy derivative estimate at every positive point. -/
theorem gevreyFlatCutoff_cauchy_bound (p : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (n : ℕ) (x : ℝ), 0 < x →
      |iteratedDeriv n (gevreyFlatCutoff p) x| ≤
        (n.factorial : ℝ) * Real.exp (-(x ^ (-p)) / 2) / (θ * x) ^ n := by
  obtain ⟨θ, hθ, hθ₁, hθPower⟩ := half_le_re_cpow_on_small_ball p
  refine ⟨θ, hθ, hθ₁, ?_⟩
  intro n x hx
  let U := (fun z : ℂ => z / (x : ℂ)) ⁻¹' Complex.slitPlane
  have hU : IsOpen U :=
    Complex.isOpen_slitPlane.preimage (continuous_id.div_const (x : ℂ))
  have hF : DifferentiableOn ℂ (cutoffGerm p x) U := cutoffGerm_differentiableOn p x
  have hClosed : closedBall (x : ℂ) (θ * x) ⊆ U := by
    intro z hz
    have hz' := (div_sub_one_norm_le hx hz).trans_lt hθ₁
    change z / (x : ℂ) ∈ Complex.slitPlane
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hz'
  have hDisc := hF.diffContOnCl_ball hClosed
  have hSphere : ∀ z ∈ sphere (x : ℂ) (θ * x),
      ‖cutoffGerm p x z‖ ≤ Real.exp (-(x ^ (-p)) / 2) := by
    intro z hz
    have hNorm := div_sub_one_norm_le hx (sphere_subset_closedBall hz)
    have hRe := hθPower _ hNorm
    rw [cutoffGerm, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact Real.exp_le_exp.mpr (by
      calc
        _ ≤ -(x ^ (-p)) * (1 / 2) :=
          mul_le_mul_of_nonpos_left hRe (neg_nonpos.mpr (Real.rpow_nonneg hx.le _))
        _ = _ := by ring)
  have hEq := (cutoffGerm_eqOn_real p hx).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
  have hxU : (x : ℂ) ∈ U := hClosed (mem_closedBall_self (mul_pos hθ hx).le)
  rw [← hEq.iteratedDeriv_eq n, iteratedDeriv_real_part hU hF n hxU]
  exact (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (mul_pos hθ hx) hDisc hSphere)

private theorem exp_div_pow_le_for_flat_cutoff {p x : ℝ} (hp : 0 < p) (hx : 0 < x)
    (n : ℕ) :
    Real.exp (-(x ^ (-p)) / 2) / x ^ n ≤
      ((p / 2) ^ (1 / p))⁻¹ ^ n * (n.factorial : ℝ) ^ (1 / p) := by
  let r := (p / 2) * x ^ (-p)
  let k := (p / 2) ^ (1 / p)
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  have hr : 0 < r := by positivity
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hSeries : r ^ n ≤ (n.factorial : ℝ) * Real.exp r := by
    simpa only [mul_comm] using (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp r hr.le n)
  have hRaised := Real.rpow_le_rpow (pow_nonneg hr.le n) hSeries (by positivity : 0 ≤ 1 / p)
  have hPow : (r ^ n) ^ (1 / p) = (r ^ (1 / p)) ^ n := by
    rw [← Real.rpow_natCast_mul hr.le, mul_comm (n : ℝ), Real.rpow_mul_natCast hr.le]
  have hScale : r ^ (1 / p) = k * x⁻¹ := by
    dsimp [r, k]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ p / 2) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, show -p * (1 / p) = -1 by field_simp, Real.rpow_neg_one]
  have hExp : (Real.exp r) ^ (1 / p) = Real.exp (x ^ (-p) / 2) := by
    rw [← Real.exp_mul]
    congr 1
    dsimp [r]
    field_simp
  rw [hPow, hScale, mul_pow, inv_pow, Real.mul_rpow hf.le (Real.exp_pos r).le, hExp]
    at hRaised
  have hDiv : (x ^ n)⁻¹ / Real.exp (x ^ (-p) / 2) ≤ (n.factorial : ℝ) ^ (1 / p) / k ^ n := by
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hk n)).2
    simpa only [mul_comm ((x ^ n)⁻¹)] using hRaised
  rw [show -(x ^ (-p)) / 2 = -(x ^ (-p) / 2) by ring, Real.exp_neg]
  change (Real.exp (x ^ (-p) / 2))⁻¹ / x ^ n ≤ k⁻¹ ^ n * (n.factorial : ℝ) ^ (1 / p)
  simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hDiv

private theorem gevreyFlatCutoff_iteratedDeriv_eq_zero_of_neg (p : ℝ) (n : ℕ)
    {x : ℝ} (hx : x < 0) : iteratedDeriv n (gevreyFlatCutoff p) x = 0 := by
  have hEq : gevreyFlatCutoff p =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [gevreyFlatCutoff, not_lt_of_ge (le_of_lt (mem_Iio.mp hy))]
  exact (hEq.iteratedDeriv_eq n).trans (by simp)

private theorem gevreyFlatCutoff_quadratic_bound {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 < x →
      |iteratedDeriv n (gevreyFlatCutoff p) x| ≤ D * x ^ 2 := by
  obtain ⟨θ, hθ, _, hCauchy⟩ := gevreyFlatCutoff_cauchy_bound p
  let B := ((p / 2) ^ (1 / p))⁻¹
  let D := ((n.factorial : ℝ) * θ⁻¹ ^ n) *
    (B ^ (n + 2) * ((n + 2).factorial : ℝ) ^ (1 / p))
  refine ⟨D, by positivity, ?_⟩
  intro x hx
  calc
    _ ≤ (n.factorial : ℝ) * Real.exp (-(x ^ (-p)) / 2) / (θ * x) ^ n := hCauchy n x hx
    _ = (n.factorial : ℝ) * θ⁻¹ ^ n *
          (Real.exp (-(x ^ (-p)) / 2) / x ^ (n + 2)) * x ^ 2 := by
      rw [mul_pow, inv_pow, pow_add]
      field_simp
    _ ≤ D * x ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
      exact mul_le_mul_of_nonneg_left (exp_div_pow_le_for_flat_cutoff hp hx (n + 2))
        (by positivity)

private theorem hasDerivAt_gevreyFlatCutoff_iteratedDeriv_zero {p : ℝ} (hp : 0 < p)
    (n : ℕ) (hZero : iteratedDeriv n (gevreyFlatCutoff p) 0 = 0) :
    HasDerivAt (iteratedDeriv n (gevreyFlatCutoff p)) 0 0 := by
  obtain ⟨D, hD, hBound⟩ := gevreyFlatCutoff_quadratic_bound hp n
  rw [hasDerivAt_iff_tendsto]
  simp only [hZero, sub_zero, smul_zero]
  have hLimit : Tendsto (fun x : ℝ => D * ‖x‖) (𝓝 0) (𝓝 0) := by
    have hNorm : Tendsto (fun x : ℝ => ‖x‖) (𝓝 0) (𝓝 ‖(0 : ℝ)‖) :=
      continuous_norm.continuousAt
    have hConst : Tendsto (fun _ : ℝ => D) (𝓝 0) (𝓝 D) := tendsto_const_nhds
    simpa only [norm_zero, mul_zero] using hConst.mul hNorm
  refine squeeze_zero (fun x => by positivity) (fun x => ?_) hLimit
  by_cases hx : x = 0
  · simp [hx]
  have hQuadratic : ‖iteratedDeriv n (gevreyFlatCutoff p) x‖ ≤ D * ‖x‖ ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [gevreyFlatCutoff_iteratedDeriv_eq_zero_of_neg p n hneg, abs_zero]
      positivity
    · exact hBound x hpos
  calc
    _ ≤ ‖x‖⁻¹ * (D * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hQuadratic (by positivity)
    _ = _ := by field_simp [norm_ne_zero_iff.mpr hx]

/-- All orders of the actual derivative vanish at the zero endpoint. -/
theorem gevreyFlatCutoff_iteratedDeriv_zero {p : ℝ} (hp : 0 < p) (n : ℕ) :
    iteratedDeriv n (gevreyFlatCutoff p) 0 = 0 := by
  induction n with
  | zero => simp [gevreyFlatCutoff]
  | succ n ih =>
    rw [iteratedDeriv_succ, (hasDerivAt_gevreyFlatCutoff_iteratedDeriv_zero hp n ih).deriv]

/-- The one-sided cutoff is smooth at every real point. -/
theorem gevreyFlatCutoff_contDiff {p : ℝ} (hp : 0 < p) : ContDiff ℝ ∞ (gevreyFlatCutoff p) := by
  apply contDiff_infty.mpr
  intro m
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _ x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hEq : iteratedDeriv n (gevreyFlatCutoff p) =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact gevreyFlatCutoff_iteratedDeriv_eq_zero_of_neg p n (mem_Iio.mp hy)
    exact (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hEq
  · exact (hasDerivAt_gevreyFlatCutoff_iteratedDeriv_zero hp n
      (gevreyFlatCutoff_iteratedDeriv_zero hp n)).differentiableAt
  · have hEq : gevreyFlatCutoff p =ᶠ[𝓝 x] (fun y : ℝ => Real.exp (-(y ^ (-p)))) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact if_pos (mem_Ioi.mp hy)
    have hPositive : ContDiffAt ℝ (1 + (n : WithTop ℕ∞)) (gevreyFlatCutoff p) x :=
      (((contDiffAt_id.rpow_const_of_ne hx.ne').neg).exp).congr_of_eventuallyEq hEq
    have hIter : ContDiffAt ℝ 1 (iteratedFDeriv ℝ n (gevreyFlatCutoff p)) x :=
      hPositive.iteratedFDeriv_right le_rfl
    simpa only [iteratedDeriv_eq_iteratedFDeriv] using
      (hIter.differentiableAt (by norm_num)).continuousMultilinear_apply_const
        (fun _ : Fin n => (1 : ℝ))

/-- The flat cutoff has the global Gevrey bound of order `1 + 1/p`. -/
theorem gevreyFlatCutoff_global_bound {p : ℝ} (hp : 0 < p) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n (gevreyFlatCutoff p) x| ≤
        C * A ^ n * (n.factorial : ℝ) ^ (1 + 1 / p) := by
  obtain ⟨θ, hθ, _, hCauchy⟩ := gevreyFlatCutoff_cauchy_bound p
  let k := (p / 2) ^ (1 / p)
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨1, (θ * k)⁻¹, one_pos, inv_pos.mpr (mul_pos hθ hk), ?_⟩
  intro n x
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gevreyFlatCutoff_iteratedDeriv_eq_zero_of_neg p n hx, abs_zero]
    positivity
  · rw [gevreyFlatCutoff_iteratedDeriv_zero hp n, abs_zero]
    positivity
  · calc
      _ ≤ (n.factorial : ℝ) * Real.exp (-(x ^ (-p)) / 2) / (θ * x) ^ n := hCauchy n x hx
      _ = ((n.factorial : ℝ) * θ⁻¹ ^ n) *
            (Real.exp (-(x ^ (-p)) / 2) / x ^ n) := by
        rw [mul_pow, inv_pow]
        field_simp
      _ ≤ ((n.factorial : ℝ) * θ⁻¹ ^ n) * (k⁻¹ ^ n * (n.factorial : ℝ) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (exp_div_pow_le_for_flat_cutoff hp hx n) (by positivity)
      _ = _ := by
        have hInverse : (θ * k)⁻¹ = θ⁻¹ * k⁻¹ := by field_simp
        rw [Real.rpow_add hf, Real.rpow_one, hInverse, mul_pow]
        ring

/-- The smoothness, flatness and uniform Gevrey estimate of the same cutoff.

Math Workspace anchor: h-c887fa29e1e815c4
-/
theorem gevreyFlatCutoff_smooth_flat_and_global_bound {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ ∞ (gevreyFlatCutoff p) ∧ (∀ n : ℕ, iteratedDeriv n (gevreyFlatCutoff p) 0 = 0) ∧
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n (gevreyFlatCutoff p) x| ≤
        C * A ^ n * (n.factorial : ℝ) ^ (1 + 1 / p) :=
  ⟨gevreyFlatCutoff_contDiff hp, gevreyFlatCutoff_iteratedDeriv_zero hp,
    gevreyFlatCutoff_global_bound hp⟩

/-- The global estimate gives membership in the corresponding local Gevrey class. -/
theorem gevreyFlatCutoff_gevreyOn_univ {p : ℝ} (hp : 0 < p) :
    GevreyOn (1 + 1 / p) (gevreyFlatCutoff p) univ := by
  refine ⟨(gevreyFlatCutoff_contDiff hp).contDiffOn, ?_⟩
  intro a b _
  obtain ⟨C, A, hC, hA, hBound⟩ := gevreyFlatCutoff_global_bound hp
  exact ⟨C, A, hC, hA, fun n x _ => hBound n x⟩

end MathLibrary.Analysis
