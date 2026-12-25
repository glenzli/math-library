import MathLibrary.Analysis.RiemannStieltjesIntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sine variation and the cosine Stieltjes integral over one period

The four monotone quarter periods give the true total variation. The
Stieltjes integral and the variation bound use the same closed ambient box.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open Set BoxIntegral
open scoped ENNReal

open MathLibrary.Analysis.Darboux (intervalBox)

private theorem eVariationOn_monoOn_eq_endpoint {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) : eVariationOn f (Icc a b) = edist (f b) (f a) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hL : eVariationOn f (Icc a b) ≤ ENNReal.ofReal (f b - f a) := by
    simpa only [inter_self] using hf.eVariationOn_le ha hb
  have hEndpoint : edist (f b) (f a) = ENNReal.ofReal (f b - f a) := by
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf ha hb hab))]
  exact le_antisymm (hL.trans_eq hEndpoint.symm) (eVariationOn.edist_le f hb ha)

private theorem eVariationOn_neg_eq {f : ℝ → ℝ} {s : Set ℝ} :
    eVariationOn (fun x => -f x) s = eVariationOn f s := by
  simp only [eVariationOn, edist_neg_neg]

private theorem eVariationOn_antiOn_eq_endpoint {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AntitoneOn f (Icc a b)) : eVariationOn f (Icc a b) = edist (f b) (f a) := by
  simpa only [eVariationOn_neg_eq, edist_neg_neg] using
    eVariationOn_monoOn_eq_endpoint (f := fun x => -f x) hab
      (fun _ hx _ hy hxy => neg_le_neg (hf hx hy hxy))

private theorem eVariationOn_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hab hbc (mem_univ b)

private theorem antitoneOn_sin_middle :
    AntitoneOn Real.sin (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
  intro x hx y hy hxy
  have hx' : x - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  simpa only [Real.sin_sub_pi, neg_neg] using
    neg_le_neg (Real.monotoneOn_sin hx' hy' (sub_le_sub_right hxy Real.pi))

private theorem monotoneOn_sin_last_quarter :
    MonotoneOn Real.sin (Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
  intro x hx y hy hxy
  have hx' : x - 2 * Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩
  have hy' : y - 2 * Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
  simpa only [Real.sin_sub_two_pi] using
    Real.monotoneOn_sin hx' hy' (sub_le_sub_right hxy (2 * Real.pi))

/-- The real sine has total variation four on the closed interval of one period. -/
theorem sin_eVariationOn_full_period : eVariationOn Real.sin (Icc 0 (2 * Real.pi)) = 4 := by
  have h₀₁ : 0 ≤ Real.pi / 2 := by positivity
  have h₁₂ : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have h₂₃ : Real.pi ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have h₃₄ : 3 * Real.pi / 2 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hFirst : MonotoneOn Real.sin (Icc 0 (Real.pi / 2)) :=
    Real.monotoneOn_sin.mono (Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  have hSecond : AntitoneOn Real.sin (Icc (Real.pi / 2) Real.pi) :=
    antitoneOn_sin_middle.mono (Icc_subset_Icc le_rfl h₂₃)
  have hThird : AntitoneOn Real.sin (Icc Real.pi (3 * Real.pi / 2)) :=
    antitoneOn_sin_middle.mono (Icc_subset_Icc h₁₂ le_rfl)
  have hAtThree : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [← eVariationOn_split (h₀₁.trans (h₁₂.trans h₂₃)) h₃₄, ← eVariationOn_split (h₀₁.trans h₁₂) h₂₃,
    ← eVariationOn_split h₀₁ h₁₂, eVariationOn_monoOn_eq_endpoint h₀₁ hFirst,
    eVariationOn_antiOn_eq_endpoint h₁₂ hSecond, eVariationOn_antiOn_eq_endpoint h₂₃ hThird,
    eVariationOn_monoOn_eq_endpoint h₃₄ monotoneOn_sin_last_quarter]
  norm_num [Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi, hAtThree, Real.sin_two_pi, edist_dist, Real.dist_eq]

/-- The interval ([0,2π]) as a one-dimensional box. -/
noncomputable def fullSinePeriodBox : Box (Fin 1) :=
  intervalBox (a := 0) (b := 2 * Real.pi) (by positivity)

/-- The tagged Riemann–Stieltjes sums of cosine against sine converge to (π). -/
theorem hasIntegral_cos_sin_full_period :
    HasIntegral fullSinePeriodBox IntegrationParams.Riemann (fun z => Real.cos (z 0))
      (increments Real.sin).toSMul Real.pi := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  let g := fun x => Real.cos x * derivWithin Real.sin (Icc 0 (2 * Real.pi)) x
  have hg : EqOn g (fun x => Real.cos x ^ 2) (Icc 0 (2 * Real.pi)) := by
    intro x hx
    have hd := (Real.hasDerivAt_sin x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
    dsimp only [g]
    rw [hd, pow_two]
  have hgC : ContinuousOn g (Icc 0 (2 * Real.pi)) :=
    (Real.continuous_cos.pow 2).continuousOn.congr hg
  have hgU : ContinuousOn g (uIcc 0 (2 * Real.pi)) := by simpa only [uIcc_of_le hab.le] using hgC
  have hgEq : EqOn g (fun x => Real.cos x ^ 2) (uIcc 0 (2 * Real.pi)) := by
    simpa only [uIcc_of_le hab.le] using hg
  have hValue : Darboux.lowerIntegral g 0 (2 * Real.pi) = Real.pi := by
    rw [← Darboux.orientedIntegral_of_le hab.le, Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn hgU,
      intervalIntegral.integral_congr hgEq, integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
    ring
  have h := (hasIntegral_of_contDiffOn_integrator (f := Real.cos) (α := Real.sin) hab
    Real.continuous_cos.continuousOn Real.contDiff_sin.contDiffOn).2
  change HasIntegral fullSinePeriodBox IntegrationParams.Riemann (fun z => Real.cos (z 0))
    (increments Real.sin).toSMul (Darboux.lowerIntegral g 0 (2 * Real.pi)) at h
  rwa [hValue] at h

theorem supNorm_cos_full_period :
    supNorm (fun z => Real.cos (z 0)) fullSinePeriodBox = 1 := by
  have hBound : ∀ u ∈ (fun z => |Real.cos (z 0)|) '' Box.Icc fullSinePeriodBox, u ≤ 1 := by
    rintro _ ⟨z, _, rfl⟩
    exact Real.abs_cos_le_one (z 0)
  have hOne : 1 ∈ (fun z => |Real.cos (z 0)|) '' Box.Icc fullSinePeriodBox := by
    refine ⟨fullSinePeriodBox.lower, fullSinePeriodBox.lower_mem_Icc, ?_⟩
    change |Real.cos 0| = 1
    norm_num
  exact le_antisymm (csSup_le ⟨1, hOne⟩ hBound) (le_csSup ⟨1, hBound⟩ hOne)

private theorem variationBound_sin_full_period : VariationBound Real.sin fullSinePeriodBox 4 := by
  have hBV : BoundedVariationOn Real.sin (Icc 0 (2 * Real.pi)) := by
    unfold BoundedVariationOn
    rw [sin_eVariationOn_full_period]
    simp
  have hV := variationBound_of_boundedVariationOn (I := fullSinePeriodBox) hBV
  change VariationBound Real.sin fullSinePeriodBox (eVariationOn Real.sin (Icc 0 (2 * Real.pi))).toReal at hV
  simpa [sin_eVariationOn_full_period] using hV

/-- The variation bound in (20.3) evaluates to four, while the actual
absolute Riemann–Stieltjes integral is strictly smaller. -/
theorem cos_sin_full_period_comparison :
    let value := BoxIntegral.integral fullSinePeriodBox IntegrationParams.Riemann
      (fun z => Real.cos (z 0)) (increments Real.sin).toSMul
    let bound := (eVariationOn Real.sin (Icc 0 (2 * Real.pi))).toReal *
      supNorm (fun z => Real.cos (z 0)) fullSinePeriodBox
    value = Real.pi ∧ |value| ≤ bound ∧ bound = 4 ∧ |value| < bound := by
  dsimp only
  have hI := hasIntegral_cos_sin_full_period
  have h := abs_le_of_hasIntegral variationBound_sin_full_period zero_le_one
    (fun z _ => Real.abs_cos_le_one (z 0)) hI
  rw [hI.integral_eq, sin_eVariationOn_full_period, supNorm_cos_full_period, ENNReal.toReal_ofNat, mul_one]
  exact ⟨rfl, by simpa only [mul_one] using h, rfl, (abs_of_pos Real.pi_pos).trans_lt Real.pi_lt_four⟩

end MathLibrary.Analysis.RiemannStieltjes
