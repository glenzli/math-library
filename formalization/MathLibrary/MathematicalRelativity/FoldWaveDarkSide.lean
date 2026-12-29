import MathLibrary.MathematicalRelativity.FoldWaveFreePropagation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Repeated nonstationary integration by parts for the actual two-dimensional fold model. -/

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- foldDarkPhase.
Math Workspace anchor: h-034b77b498331064 -/
noncomputable def foldDarkPhase (base curvature b : ℝ) (z : ℝ × ℝ) : ℝ :=
  base + curvature * z.2 ^ 2 / 2 + z.1 ^ 3 / 3 + b * z.1

/-- foldDarkSlope.
Math Workspace anchor: h-034b77b498331064 -/
noncomputable def foldDarkSlope (b t : ℝ) : ℝ := t ^ 2 + b

/-- fold dark slope bound.
Math Workspace anchor: h-034b77b498331064 -/
theorem fold_dark_slope_bound {b : ℝ} (hb : 0 < b) (t : ℝ) :
    b ≤ foldDarkSlope b t ∧ 0 < foldDarkSlope b t :=
  ⟨le_add_of_nonneg_left (sq_nonneg _), add_pos_of_nonneg_of_pos (sq_nonneg _) hb⟩

private noncomputable def darkQuotient (b : ℝ) (a : (ℝ × ℝ) → ℂ) (z : ℝ × ℝ) : ℂ :=
  a z / (foldDarkSlope b z.1 : ℂ)

/-- foldDarkOperator.
Math Workspace anchor: h-034b77b498331064 -/
noncomputable def foldDarkOperator (b : ℝ) (a : (ℝ × ℝ) → ℂ) (z : ℝ × ℝ) : ℂ :=
  fderiv ℝ (darkQuotient b a) z (1, 0)

private theorem dark_slope_complex_ne {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (foldDarkSlope b t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fold_dark_slope_bound hb t).2.ne'

private theorem dark_quotient_smooth {b : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℂ}
    (ha : ContDiff ℝ ⊤ a) : ContDiff ℝ ⊤ (darkQuotient b a) := by
  have hReal : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (foldDarkSlope b z.1)⁻¹) := by
    refine (show ContDiff ℝ ⊤ (fun z : ℝ × ℝ => foldDarkSlope b z.1) by unfold foldDarkSlope; fun_prop).inv
      (fun z => (fold_dark_slope_bound hb z.1).2.ne')
  have hComplex := Complex.ofRealCLM.contDiff.comp hReal
  have he : darkQuotient b a = fun z => a z * ((foldDarkSlope b z.1)⁻¹ : ℝ) := by
    funext z
    rw [darkQuotient, div_eq_mul_inv, Complex.ofReal_inv]
  rw [he]
  exact ha.mul hComplex

/-- fold dark operator smooth.
Math Workspace anchor: h-034b77b498331064 -/
theorem fold_dark_operator_smooth {b : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℂ}
    (ha : ContDiff ℝ ⊤ a) : ContDiff ℝ ⊤ (foldDarkOperator b a) :=
  ((dark_quotient_smooth hb ha).fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

/-- fold dark operator compact.
Math Workspace anchor: h-034b77b498331064 -/
theorem fold_dark_operator_compact (b : ℝ) {a : (ℝ × ℝ) → ℂ} (ha : HasCompactSupport a) :
    HasCompactSupport (foldDarkOperator b a) := by
  have h : HasCompactSupport (darkQuotient b a) := by
    simpa only [darkQuotient, div_eq_mul_inv, Pi.mul_apply] using
      ha.mul_right (f' := fun z => (foldDarkSlope b z.1 : ℂ)⁻¹)
  exact h.fderiv_apply ℝ (1, 0)

private theorem fibre_compact {f : (ℝ × ℝ) → ℂ} (hf : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport (fun t => f (t, x)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.image continuous_fst) ?_
  intro t ht
  exact ⟨(t, x), subset_tsupport f ht, rfl⟩

private theorem dark_phase_deriv (base curvature b x t : ℝ) :
    HasDerivAt (fun s => foldDarkPhase base curvature b (s, x)) (foldDarkSlope b t) t := by
  have h := (((hasDerivAt_pow 3 t).div_const 3).const_add (base + curvature * x ^ 2 / 2)).add
    ((hasDerivAt_id t).const_mul b)
  convert h using 1
  unfold foldDarkSlope
  ring

private theorem dark_wave_deriv (w base curvature b x t : ℝ) :
    HasDerivAt (fun s => foldWaveComplexKernel w (foldDarkPhase base curvature b) (s, x))
      ((I * (w : ℂ)) * (foldDarkSlope b t : ℂ) *
        foldWaveComplexKernel w (foldDarkPhase base curvature b) (t, x)) t := by
  have h := (((dark_phase_deriv base curvature b x t).ofReal_comp.const_mul (w : ℂ)).mul_const I).cexp
  convert h using 1
  simp only [foldWaveComplexKernel]
  ring

private theorem dark_fibre_quotient_deriv {b : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℂ}
    (ha : ContDiff ℝ ⊤ a) (x t : ℝ) :
    HasDerivAt (fun s => darkQuotient b a (s, x)) (foldDarkOperator b a (t, x)) t := by
  have hL : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((dark_quotient_smooth hb ha).differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hL

private theorem dark_fibre_parts {b : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℂ}
    (ha : ContDiff ℝ ⊤ a) (hca : HasCompactSupport a) (w base curvature x : ℝ) :
    (I * (w : ℂ)) * (∫ t : ℝ, a (t, x) * foldWaveComplexKernel w (foldDarkPhase base curvature b) (t, x)) =
      -(∫ t : ℝ, foldDarkOperator b a (t, x) * foldWaveComplexKernel w (foldDarkPhase base curvature b) (t, x)) := by
  let u := fun t => darkQuotient b a (t, x)
  let du := fun t => foldDarkOperator b a (t, x)
  let v := fun t => foldWaveComplexKernel w (foldDarkPhase base curvature b) (t, x)
  let dv := fun t => (I * (w : ℂ)) * (foldDarkSlope b t : ℂ) * v t
  have hLine : Continuous (fun t : ℝ => (t, x)) := by fun_prop
  have hU : Continuous u := (dark_quotient_smooth hb ha).continuous.comp hLine
  have hDu : Continuous du := (fold_dark_operator_smooth hb ha).continuous.comp hLine
  have hV : Continuous v := by unfold v foldWaveComplexKernel foldDarkPhase; fun_prop
  have hDv : Continuous dv := by unfold dv foldDarkSlope; fun_prop
  have hCQ : HasCompactSupport (darkQuotient b a) := by
    simpa only [darkQuotient, div_eq_mul_inv, Pi.mul_apply] using
      hca.mul_right (f' := fun z => (foldDarkSlope b z.1 : ℂ)⁻¹)
  have hSU : HasCompactSupport u := fibre_compact hCQ x
  have hSDu : HasCompactSupport du := fibre_compact (fold_dark_operator_compact b hca) x
  have hi1 : Integrable (u * dv) := (hU.mul hDv).integrable_of_hasCompactSupport hSU.mul_right
  have hi2 : Integrable (du * v) := (hDu.mul hV).integrable_of_hasCompactSupport hSDu.mul_right
  have hi3 : Integrable (u * v) := (hU.mul hV).integrable_of_hasCompactSupport hSU.mul_right
  have hParts := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => dark_fibre_quotient_deriv hb ha x t) (fun t _ => dark_wave_deriv w base curvature b x t)
    hi1 hi2 hi3
  have he (t : ℝ) : u t * dv t = (I * (w : ℂ)) * (a (t, x) * v t) := by
    unfold u dv darkQuotient
    field_simp [dark_slope_complex_ne hb t]
  calc
    _ = ∫ t : ℝ, (I * (w : ℂ)) * (a (t, x) * v t) :=
      (integral_const_mul (I * (w : ℂ)) (fun t => a (t, x) * v t)).symm
    _ = ∫ t : ℝ, u t * dv t := integral_congr_ae (Eventually.of_forall fun t => (he t).symm)
    _ = _ := hParts

private noncomputable def darkMoment (w base curvature b : ℝ) (a : (ℝ × ℝ) → ℂ) : ℂ :=
  ∫ z, a z * foldWaveComplexKernel w (foldDarkPhase base curvature b) z

private theorem dark_moment_parts {b : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℂ}
    (ha : ContDiff ℝ ⊤ a) (hca : HasCompactSupport a) (w base curvature : ℝ) :
    (I * (w : ℂ)) * darkMoment w base curvature b a = -darkMoment w base curvature b (foldDarkOperator b a) := by
  let v := foldWaveComplexKernel w (foldDarkPhase base curvature b)
  have hPhase : Continuous (foldDarkPhase base curvature b) := by unfold foldDarkPhase; fun_prop
  have hiA : Integrable (fun z => a z * v z) := fold_wave_compact_integrable w hPhase ha.continuous hca
  have hiB : Integrable (fun z => foldDarkOperator b a z * v z) :=
    fold_wave_compact_integrable w hPhase (fold_dark_operator_smooth hb ha).continuous
      (fold_dark_operator_compact b hca)
  change (I * (w : ℂ)) * (∫ z, a z * v z ∂((volume : Measure ℝ).prod volume)) =
    -(∫ z, foldDarkOperator b a z * v z ∂((volume : Measure ℝ).prod volume))
  rw [integral_prod_symm _ hiA, integral_prod_symm _ hiB]
  calc
    _ = ∫ x : ℝ, (I * (w : ℂ)) * (∫ t : ℝ, a (t, x) * v (t, x)) :=
      (integral_const_mul _ _).symm
    _ = ∫ x : ℝ, -(∫ t : ℝ, foldDarkOperator b a (t, x) * v (t, x)) :=
      integral_congr_ae (Eventually.of_forall fun x => dark_fibre_parts hb ha hca w base curvature x)
    _ = _ := integral_neg _

/-- foldDarkRepeat.
Math Workspace anchor: h-034b77b498331064 -/
noncomputable def foldDarkRepeat (b : ℝ) : ℕ → ((ℝ × ℝ) → ℂ) → (ℝ × ℝ) → ℂ
  | 0, a => a
  | n + 1, a => foldDarkRepeat b n (foldDarkOperator b a)

private theorem dark_repeat_regular {b : ℝ} (hb : 0 < b) (n : ℕ) {a : (ℝ × ℝ) → ℂ}
    (ha : ContDiff ℝ ⊤ a) (hca : HasCompactSupport a) :
    ContDiff ℝ ⊤ (foldDarkRepeat b n a) ∧ HasCompactSupport (foldDarkRepeat b n a) := by
  induction n generalizing a with
  | zero => exact ⟨ha,hca⟩
  | succ n ih =>
    exact ih (fold_dark_operator_smooth hb ha) (fold_dark_operator_compact b hca)

private theorem dark_moment_repeat {b : ℝ} (hb : 0 < b) (n : ℕ) {a : (ℝ × ℝ) → ℂ}
    (ha : ContDiff ℝ ⊤ a) (hca : HasCompactSupport a) (w base curvature : ℝ) :
    (I * (w : ℂ)) ^ n * darkMoment w base curvature b a =
      (-1 : ℂ) ^ n * darkMoment w base curvature b (foldDarkRepeat b n a) := by
  induction n generalizing a with
  | zero => simp [foldDarkRepeat]
  | succ n ih =>
    have hz := dark_moment_parts hb ha hca w base curvature
    calc
      _ = (I * (w : ℂ)) ^ n * ((I * (w : ℂ)) * darkMoment w base curvature b a) := by
        rw [pow_succ, mul_assoc]
      _ = -((I * (w : ℂ)) ^ n * darkMoment w base curvature b (foldDarkOperator b a)) := by
        rw [hz, mul_neg]
      _ = _ := by
        rw [ih (fold_dark_operator_smooth hb ha) (fold_dark_operator_compact b hca), pow_succ]
        simp only [foldDarkRepeat]
        ring

private theorem dark_moment_bound (w base curvature b : ℝ) (a : (ℝ × ℝ) → ℂ) :
    ‖darkMoment w base curvature b a‖ ≤ ∫ z, ‖a z‖ := by
  unfold darkMoment
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [] with z
  rw [norm_mul, fold_wave_kernel_norm, mul_one]

/-- fold dark fixed decay bound.
Math Workspace anchor: h-034b77b498331064 -/
theorem fold_dark_fixed_decay_bound {b : ℝ} (hb : 0 < b) (base curvature : ℝ)
    {a : (ℝ × ℝ) → ℂ} (ha : ContDiff ℝ ⊤ a) (hca : HasCompactSupport a) (N : ℕ) :
    ∃ C ≥ 0, ∀ w > 0,
      ‖foldWaveWeightedAmplitude w (foldDarkPhase base curvature b) a‖ ≤ C / w ^ N := by
  let A := ∫ z, ‖foldDarkRepeat b (N + 1) a z‖
  have hA : 0 ≤ A := integral_nonneg fun z => norm_nonneg _
  refine ⟨A / (2 * Real.pi), div_nonneg hA (by positivity), fun w hw => ?_⟩
  have hp : 0 < w ^ (N + 1) := pow_pos hw _
  have hI := congrArg norm (dark_moment_repeat hb (N + 1) ha hca w base curvature)
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hw, norm_neg, norm_one, one_pow] at hI
  have hBound : ‖darkMoment w base curvature b a‖ ≤ A / w ^ (N + 1) := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm, hI]
    exact dark_moment_bound w base curvature b _
  have hPref : ‖foldWaveFresnelPrefactor w‖ = w / (2 * Real.pi) := by
    simp [foldWaveFresnelPrefactor, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw, abs_of_pos Real.pi_pos]
  change ‖foldWaveFresnelPrefactor w * darkMoment w base curvature b a‖ ≤ _
  rw [norm_mul, hPref]
  calc
    _ ≤ (w / (2 * Real.pi)) * (A / w ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by
      rw [pow_succ]
      field_simp [hw.ne', Real.pi_ne_zero]

/-- fold dark fixed rapid decay.
Math Workspace anchor: h-034b77b498331064 -/
theorem fold_dark_fixed_rapid_decay {b : ℝ} (hb : 0 < b) (base curvature : ℝ)
    {a : (ℝ × ℝ) → ℂ} (ha : ContDiff ℝ ⊤ a) (hca : HasCompactSupport a) (N : ℕ) :
    (fun w => foldWaveWeightedAmplitude w (foldDarkPhase base curvature b) a) =O[atTop]
      (fun w : ℝ => (w ^ N)⁻¹) := by
  obtain ⟨C, _, hC⟩ := fold_dark_fixed_decay_bound hb base curvature ha hca N
  refine IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun w hw => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hw.le _)), ← div_eq_mul_inv]
  exact hC w hw

/-- fold dark scaled sigma.
Math Workspace anchor: h-034b77b498331064 -/
theorem fold_dark_scaled_sigma {w : ℝ} (hw : 0 < w) :
    w ^ (2 / 3 : ℝ) * (-(w ^ (-2 / 3 : ℝ))) = -1 := by
  rw [show (-2 / 3 : ℝ) = -(2 / 3) by ring, Real.rpow_neg hw.le, mul_neg,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hw _).ne']

/-- fold dark scaled no uniform gap.
Math Workspace anchor: h-034b77b498331064 -/
theorem fold_dark_scaled_no_uniform_gap :
    ¬ ∃ c > 0, ∀ᶠ w : ℝ in atTop, c ≤ w ^ (-2 / 3 : ℝ) := by
  rintro ⟨c, hc, h⟩
  have ht : Tendsto (fun w : ℝ => w ^ (-2 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3))
  exact hc.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds ht h)

end MathLibrary.MathematicalRelativity
