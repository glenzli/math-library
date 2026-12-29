import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Space[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The bounded, continuously differentiable, compactly supported tests for
directional distributional variation. -/
def BVDirectionalTest {d : ℕ} (φ : Space[d] → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, |φ x| ≤ 1

/-- Directional total variation in the test-function definition. The
absolute value is equivalent to a signed supremum since tests are symmetric. -/
def bvDirectionalVariation {d : ℕ} (u : Space[d] → ℝ) (θ : Space[d]) : ℝ≥0∞ :=
  ⨆ φ : {φ : Space[d] → ℝ // BVDirectionalTest φ},
    ENNReal.ofReal |∫ x, u x * (fderiv ℝ φ.val x) θ|

/-- The true pointwise Euclidean translation difference. -/
def bvTranslationDifference {d : ℕ} (u : Space[d] → ℝ) (θ : Space[d]) (r : ℝ)
    (x : Space[d]) : ℝ :=
  u (x + r • θ) - u x

/-- The true Lebesgue `L¹` size of the translation difference. -/
def bvTranslationL1 {d : ℕ} (u : Space[d] → ℝ) (θ : Space[d]) (r : ℝ) : ℝ :=
  ∫ x, |bvTranslationDifference u θ r x|

/-- Pairing of the translated difference with a test function. -/
def bvTranslationPairing {d : ℕ} (u φ : Space[d] → ℝ) (θ : Space[d]) (r : ℝ) : ℝ :=
  ∫ x, bvTranslationDifference u θ r x * φ x

/-- The integral pairing with the test translated by `-r θ`. -/
def bvShiftedTestPairing {d : ℕ} (u φ : Space[d] → ℝ) (θ : Space[d]) (r : ℝ) : ℝ :=
  ∫ x, u x * φ (x + r • (-θ))

private theorem bv_integrable_translate {d : ℕ} {u : Space[d] → ℝ} (hu : Integrable u volume)
    (v : Space[d]) : Integrable (fun x => u (x + v)) volume :=
  (measurePreserving_add_right volume v).integrable_comp_of_integrable hu

theorem bv_translation_difference_integrable {d : ℕ} {u : Space[d] → ℝ}
    (hu : Integrable u volume) (θ : Space[d]) (r : ℝ) :
    Integrable (bvTranslationDifference u θ r) volume :=
  (bv_integrable_translate hu (r • θ)).sub hu

theorem bv_translation_l1_nonneg {d : ℕ} (u : Space[d] → ℝ) (θ : Space[d]) (r : ℝ) :
    0 ≤ bvTranslationL1 u θ r := integral_nonneg (fun _ => abs_nonneg _)

private theorem bv_test_product_integrable {d : ℕ} {u φ : Space[d] → ℝ}
    (hu : Integrable u volume) (hφ : BVDirectionalTest φ) : Integrable (fun x => u x * φ x) volume :=
  hu.mul_bdd hφ.1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hφ.2.2 x)

/-- Translating the test instead of the input uses the invariance of the
actual ambient Lebesgue measure. -/
theorem bv_translation_pairing_eq_sub {d : ℕ} {u φ : Space[d] → ℝ}
    (hu : Integrable u volume) (hφ : BVDirectionalTest φ) (θ : Space[d]) (r : ℝ) :
    bvTranslationPairing u φ θ r = bvShiftedTestPairing u φ θ r - bvShiftedTestPairing u φ θ 0 := by
  have hChange : (∫ x, u (x + r • θ) * φ x) = bvShiftedTestPairing u φ θ r := by
    simpa only [bvShiftedTestPairing, smul_neg, add_neg_cancel_right] using
      (integral_add_right_eq_self (fun y : Space[d] => u y * φ (y + r • (-θ))) (r • θ) (μ := volume))
  simp only [bvTranslationPairing, bvTranslationDifference, sub_mul]
  rw [integral_sub (bv_test_product_integrable (bv_integrable_translate hu (r • θ)) hφ)
      (bv_test_product_integrable hu hφ), hChange]
  simp only [bvShiftedTestPairing, zero_smul, add_zero]

/-- The absolute scalar pairing is dominated by the true Lebesgue `L¹`
translation difference, since every test has global absolute bound one. -/
theorem bv_translation_pairing_abs_le_l1 {d : ℕ} {u φ : Space[d] → ℝ}
    (hu : Integrable u volume) (hφ : BVDirectionalTest φ) (θ : Space[d]) (r : ℝ) :
    |bvTranslationPairing u φ θ r| ≤ bvTranslationL1 u θ r := by
  let g := bvTranslationDifference u θ r
  have hg : Integrable g volume := bv_translation_difference_integrable hu θ r
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (bv_test_product_integrable hg hφ).abs hg.abs
  intro x
  change |g x * φ x| ≤ |g x|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hφ.2.2 x)

private theorem bv_shifted_test_admissible {d : ℕ} {φ : Space[d] → ℝ}
    (hφ : BVDirectionalTest φ) (v : Space[d]) : BVDirectionalTest (fun x => φ (x + v)) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.1.comp_homeomorph (Homeomorph.addRight v),
    fun x => hφ.2.2 (x + v)⟩

private theorem bv_shifted_test_fderiv {d : ℕ} {φ : Space[d] → ℝ}
    (hφ : BVDirectionalTest φ) (v x : Space[d]) :
    fderiv ℝ (fun y => φ (y + v)) x = fderiv ℝ φ (x + v) := by
  simpa only [ContinuousLinearMap.comp_id] using
    (((hφ.1.differentiable_one (x + v)).hasFDerivAt).comp x ((hasFDerivAt_id x).add_const v)).fderiv

private theorem bv_test_abs_derivative_integral_le_variation {d : ℕ} {u φ : Space[d] → ℝ}
    {θ : Space[d]} (hV : bvDirectionalVariation u θ ≠ ∞) (hφ : BVDirectionalTest φ) :
    |∫ x, u x * (fderiv ℝ φ x) θ| ≤ (bvDirectionalVariation u θ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hV).mp
    (le_iSup (fun φ : {φ : Space[d] → ℝ // BVDirectionalTest φ} =>
      ENNReal.ofReal |∫ x, u x * (fderiv ℝ φ.val x) θ|) ⟨φ, hφ⟩)

/-- The actual translated-test pairing is differentiable. The derivative
inside the integral is dominated by a fixed multiple of `|u|`, since the
continuously differentiable test has compact support. -/
theorem hasDerivAt_bvShiftedTestPairing {d : ℕ} {u φ : Space[d] → ℝ}
    (hu : Integrable u volume) (hφ : BVDirectionalTest φ) (θ : Space[d]) (r : ℝ) :
    HasDerivAt (bvShiftedTestPairing u φ θ)
      (∫ x, u x * (fderiv ℝ φ (x + r • (-θ))) (-θ)) r := by
  let F (t : ℝ) (x : Space[d]) := u x * φ (x + t • (-θ))
  let D (x : Space[d]) := (fderiv ℝ φ x) (-θ)
  let F' (t : ℝ) (x : Space[d]) := u x * D (x + t • (-θ))
  have hDcont : Continuous D := (hφ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDcompact : HasCompactSupport D := hφ.2.1.fderiv_apply ℝ (-θ)
  obtain ⟨C, hC⟩ := hDcompact.exists_bound_of_continuous hDcont
  have hFmeas (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    hu.aestronglyMeasurable.mul (hφ.1.continuous.comp (continuous_add_const _)).aestronglyMeasurable
  have hF'meas (t : ℝ) : AEStronglyMeasurable (F' t) volume :=
    hu.aestronglyMeasurable.mul (hDcont.comp (continuous_add_const _)).aestronglyMeasurable
  have hDiff (x : Space[d]) (t : ℝ) : HasDerivAt (fun s => F s x) (F' t x) t := by
    have hRay : HasDerivAt (fun s : ℝ => x + s • (-θ)) (-θ) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (-θ)).const_add x
    exact (((hφ.1.differentiable_one _).hasFDerivAt).comp_hasDerivAt t hRay).const_mul (u x)
  have hDom (x : Space[d]) (t : ℝ) : ‖F' t x‖ ≤ ‖u x‖ * C := by
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := univ) (bound := fun x => ‖u x‖ * C) (x₀ := r) univ_mem
    (Eventually.of_forall hFmeas) (bv_test_product_integrable hu (bv_shifted_test_admissible hφ _))
    (hF'meas r) (Eventually.of_forall fun x t _ => hDom x t) (hu.norm.mul_const C)
    (Eventually.of_forall fun x t _ => hDiff x t)).2

/-- The finite true directional test variation controls every paired
translation difference for every real step. -/
theorem bv_translation_pairing_abs_le_variation {d : ℕ} {u φ : Space[d] → ℝ}
    {θ : Space[d]} (hu : Integrable u volume) (hV : bvDirectionalVariation u θ ≠ ∞)
    (hφ : BVDirectionalTest φ) (r : ℝ) :
    |bvTranslationPairing u φ θ r| ≤ (bvDirectionalVariation u θ).toReal * |r| := by
  have hDeriv (t : ℝ) : ‖deriv (bvShiftedTestPairing u φ θ) t‖ ≤ (bvDirectionalVariation u θ).toReal := by
    rw [(hasDerivAt_bvShiftedTestPairing hu hφ θ t).deriv, Real.norm_eq_abs]
    simp only [map_neg, mul_neg, integral_neg, abs_neg]
    have hShift := bv_test_abs_derivative_integral_le_variation hV
      (bv_shifted_test_admissible hφ (t • (-θ)))
    simp_rw [bv_shifted_test_fderiv hφ] at hShift
    exact hShift
  rw [bv_translation_pairing_eq_sub hu hφ]
  simpa only [Real.norm_eq_abs, sub_zero] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hasDerivAt_bvShiftedTestPairing hu hφ θ t).differentiableAt)
      (fun t _ => hDeriv t) convex_univ (mem_univ (0 : ℝ)) (mem_univ r))

/-- The paired difference quotient converges to the actual signed
distributional directional derivative paired against the test. -/
theorem bv_translation_pairing_quotient_tendsto {d : ℕ} {u φ : Space[d] → ℝ}
    (hu : Integrable u volume) (hφ : BVDirectionalTest φ) (θ : Space[d]) :
    Tendsto (fun r => bvTranslationPairing u φ θ r / r) (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ x, u x * (fderiv ℝ φ x) θ))) := by
  have hp := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hasDerivAt_bvShiftedTestPairing hu hφ θ 0)).2
  have hSlope : (fun r => bvTranslationPairing u φ θ r / r) = slope (bvShiftedTestPairing u φ θ) 0 := by
    funext r
    rw [slope_def_field, sub_zero, bv_translation_pairing_eq_sub hu hφ θ]
  rw [hSlope]
  simpa only [zero_smul, add_zero, map_neg, mul_neg, integral_neg] using hp

/-- The true directional test variation is a lower bound for the lower limit
of the positive-step Lebesgue `L¹` difference quotients. -/
theorem eventually_lt_bv_translation_l1_quotient {d : ℕ} {u : Space[d] → ℝ}
    {θ : Space[d]} (hu : Integrable u volume) (hV : bvDirectionalVariation u θ ≠ ∞)
    {c : ℝ} (hc : c < (bvDirectionalVariation u θ).toReal) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), c < bvTranslationL1 u θ r / r := by
  by_cases hcn : 0 ≤ c
  · have hSup := (ENNReal.ofReal_lt_iff_lt_toReal hcn hV).mpr hc
    obtain ⟨φ, hφ⟩ := lt_iSup_iff.mp hSup
    have hLt : c < |∫ x, u x * (fderiv ℝ φ.val x) θ| :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hcn).mp hφ
    have hTest := (continuous_abs.tendsto _).comp (bv_translation_pairing_quotient_tendsto hu φ.property θ)
    have hEventually : ∀ᶠ r in 𝓝[>] (0 : ℝ), c < |bvTranslationPairing u φ.val θ r / r| :=
      (tendsto_order.mp hTest).1 c (by simpa only [abs_neg] using hLt)
    filter_upwards [self_mem_nhdsWithin, hEventually] with r hr hlt
    have hrPos : 0 < r := hr
    rw [abs_div, abs_of_pos hrPos] at hlt
    exact hlt.trans_le (div_le_div_of_nonneg_right (bv_translation_pairing_abs_le_l1 hu φ.property θ r) hrPos.le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hrPos : 0 < r := hr
    exact (lt_of_not_ge hcn).trans_le (div_nonneg (bv_translation_l1_nonneg u θ r) hrPos.le)

end MathLibrary.GeometricMeasureTheory
