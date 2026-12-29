import MathLibrary.ComplexAnalysis.LineIntegralPaths
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Line integrals on the full circle and semicircle -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Real Set intervalIntegral
open scoped Topology

private theorem circleMap_center_ne_zero {R : ℝ} (hR : R ≠ 0) (t : ℝ) : circleMap 0 R t ≠ 0 :=
  circleMap_ne_center hR

theorem complexLineIntegral_inv_circleMap_interval {R : ℝ} (hR : R ≠ 0) (a b : ℝ) :
    complexLineIntegral (fun z => z⁻¹) (circleMap 0 R) a b = (↑(b - a) : ℂ) * I := by
  calc
    _ = ∫ _ in a..b, I := by
      apply integral_congr
      intro t _
      change (circleMap 0 R t)⁻¹ * deriv (circleMap 0 R) t = I
      rw [deriv_circleMap, ← mul_assoc, inv_mul_cancel₀ (circleMap_center_ne_zero hR t), one_mul]
    _ = _ := integral_const I

/-- Math Workspace anchor: h-fcc3106272cbaf52 -/
theorem complexLineIntegral_inv_fullCircle {R : ℝ} (hR : 0 < R) :
    complexLineIntegral (fun z => z⁻¹) (circleMap 0 R) 0 (2 * π) = 2 * (π : ℂ) * I := by
  simpa using complexLineIntegral_inv_circleMap_interval hR.ne' 0 (2 * π)

/-- Math Workspace anchor: h-fcc3106272cbaf52 -/
theorem complexLineIntegral_id_fullCircle (R : ℝ) :
    complexLineIntegral id (circleMap 0 R) 0 (2 * π) = 0 := by
  have hcoef : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hangle : (2 * I : ℂ) * ↑(2 * π) = 2 * (2 * (π : ℂ) * I) := by push_cast; ring
  calc
    _ = ∫ t in (0 : ℝ)..(2 * π), ((R : ℂ) ^ 2 * I) * exp ((2 * I) * (t : ℂ)) := by
      apply integral_congr
      intro t _
      change circleMap 0 R t * deriv (circleMap 0 R) t = ((R : ℂ) ^ 2 * I) * exp ((2 * I) * (t : ℂ))
      rw [deriv_circleMap, ← mul_assoc, ← pow_two, circleMap_zero_pow, circleMap_zero]
      have ht : (↑(↑(2 : ℕ) * t) : ℂ) * I = (2 * I) * (t : ℂ) := by push_cast; ring
      rw [ht]
      push_cast
      ring
    _ = ((R : ℂ) ^ 2 * I) * (∫ t in (0 : ℝ)..(2 * π), exp ((2 * I) * (t : ℂ))) :=
      integral_const_mul _ _
    _ = _ := by
      have he : exp (2 * (2 * (π : ℂ) * I)) = 1 := by
        simpa using exp_nat_mul_two_pi_mul_I 2
      rw [integral_exp_mul_complex hcoef, hangle, he]
      simp

theorem hasDerivAt_half_square (z : ℂ) : HasDerivAt (fun w => w ^ 2 / 2) z z := by
  convert (hasDerivAt_pow 2 z).div_const 2 using 1
  norm_num

theorem inv_difference_quotient {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) (hwz : w ≠ z) :
    (w⁻¹ - z⁻¹) / (w - z) = -(w * z)⁻¹ := by
  field_simp [sub_ne_zero.mpr hwz]
  ring

theorem differentiableOn_inv_punctured : DifferentiableOn ℂ (fun z => z⁻¹) ({0}ᶜ : Set ℂ) := by
  exact fun z hz => (hasDerivAt_inv (by simpa using hz)).differentiableAt.differentiableWithinAt

/-- Math Workspace anchor: h-fcc3106272cbaf52 -/
theorem not_exists_primitive_inv_punctured :
    ¬ ∃ F : ℂ → ℂ, ∀ z : ℂ, z ≠ 0 → HasDerivAt F z⁻¹ z := by
  rintro ⟨F, hF⟩
  have hγ := isPiecewiseC1CurveOn_of_contDiffOn Real.two_pi_pos
    (contDiff_circleMap 0 1).contDiffOn
  have hγU : MapsTo (circleMap 0 1) (Icc 0 (2 * π)) ({0}ᶜ : Set ℂ) := by
    intro t _
    exact circleMap_center_ne_zero one_ne_zero t
  have hclosed : IsClosedComplexCurveOn (circleMap 0 1) 0 (2 * π) := by
    simpa only [zero_add] using ((periodic_circleMap 0 1) 0).symm
  have hzero := complexLineIntegral_eq_zero_of_closed_primitive hγ hclosed hγU
    differentiableOn_inv_punctured.continuousOn (fun z hz => hF z (by simpa using hz))
  rw [complexLineIntegral_inv_fullCircle zero_lt_one] at hzero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero hzero

theorem complexCurveLength_circleMap_interval {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    complexCurveLength (circleMap 0 R) a b = (b - a) * R := by
  simp [complexCurveLength, deriv_circleMap, abs_of_nonneg hR]

theorem hasDerivAt_neg_inv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w => -w⁻¹) (z ^ 2)⁻¹ z := by
  simpa only [neg_neg] using (hasDerivAt_inv hz).neg

private theorem continuousOn_inv_square_punctured : ContinuousOn (fun z : ℂ => (z ^ 2)⁻¹) ({0}ᶜ : Set ℂ) :=
  (continuous_pow 2).continuousOn.inv₀ fun _ hz => pow_ne_zero 2 (by simpa using hz)

private theorem circleMap_mapsTo_punctured {R : ℝ} (hR : R ≠ 0) (a b : ℝ) :
    MapsTo (circleMap 0 R) (Icc a b) ({0}ᶜ : Set ℂ) := by
  intro t _
  simpa using circleMap_center_ne_zero hR t

/-- Math Workspace anchor: h-3b5fddba74f6e769 -/
theorem complexLineIntegral_inv_square_semicircle_ML {R : ℝ} (hR : 0 < R) :
    ‖complexLineIntegral (fun z => (z ^ 2)⁻¹) (circleMap 0 R) 0 π‖ ≤ π / R := by
  have hγ := isPiecewiseC1CurveOn_of_contDiffOn Real.pi_pos (contDiff_circleMap 0 R).contDiffOn
  have htrace : ContinuousOn (fun z : ℂ => (z ^ 2)⁻¹) (complexCurveTrace (circleMap 0 R) 0 π) :=
    continuousOn_inv_square_punctured.mono (circleMap_mapsTo_punctured hR.ne' 0 π).image_subset
  have hnorm (t : ℝ) : ‖((circleMap 0 R t) ^ 2)⁻¹‖ = (R ^ 2)⁻¹ := by
    simp [norm_inv, norm_pow, abs_of_pos hR]
  calc
    _ ≤ (R ^ 2)⁻¹ * complexCurveLength (circleMap 0 R) 0 π :=
      norm_complexLineIntegral_le_mul_length hγ htrace (fun t _ => (hnorm t).le)
    _ = _ := by
      rw [complexCurveLength_circleMap_interval hR.le, sub_zero]
      field_simp [hR.ne']

/-- Math Workspace anchor: h-3b5fddba74f6e769 -/
theorem complexLineIntegral_inv_square_semicircle {R : ℝ} (hR : 0 < R) :
    complexLineIntegral (fun z => (z ^ 2)⁻¹) (circleMap 0 R) 0 π = 2 / (R : ℂ) := by
  have hγ := isPiecewiseC1CurveOn_of_contDiffOn Real.pi_pos (contDiff_circleMap 0 R).contDiffOn
  rw [complexLineIntegral_eq_primitive_endpoints hγ (circleMap_mapsTo_punctured hR.ne' 0 π)
    continuousOn_inv_square_punctured (F := fun z => -z⁻¹) (fun _ hz => hasDerivAt_neg_inv (by simpa using hz))]
  simp only [circleMap_zero, Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, mul_neg, neg_inv, neg_neg]
  ring

/-- Math Workspace anchor: h-3b5fddba74f6e769 -/
theorem complexLineIntegral_inv_square_semicircle_lt_ML {R : ℝ} (hR : 0 < R) :
    ‖complexLineIntegral (fun z => (z ^ 2)⁻¹) (circleMap 0 R) 0 π‖ < π / R := by
  have hn : ‖(2 : ℂ)‖ = 2 := by norm_num [Complex.norm_def, Complex.normSq_apply]
  have hpi : (2 : ℝ) < π := by
    have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.pi_pos
      continuous_sin.continuousOn (continuous_const (y := (1 : ℝ))).continuousOn
      (fun t _ => sin_le_one t) ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simp⟩
    norm_num [integral_sin, Real.cos_pi] at h
    exact h
  rw [complexLineIntegral_inv_square_semicircle hR, norm_div, hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR]
  exact div_lt_div_of_pos_right hpi hR

end MathLibrary.ComplexAnalysis
