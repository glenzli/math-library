import MathLibrary.Analysis.GevreyFourier.FourierNormalization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open MeasureTheory
open scoped ContDiff

/-- Positive dilation of the input divides the Fourier amplitude and frequency
by the same factor, in the normalization with kernel `exp(-i x ξ)`.

Math Workspace anchor: h-c6a2fa692a077073
-/
theorem fourierUnscaled_comp_pos_mul (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    fourierUnscaled (fun x => f (a * x)) ξ = (a⁻¹ : ℝ) • fourierUnscaled f (ξ / a) := by
  let g : ℝ → ℂ := fun y => Complex.exp (-(y : ℂ) * ((ξ / a : ℝ) : ℂ) * Complex.I) * f y
  calc
    _ = ∫ x : ℝ, g (a * x) := by
      unfold fourierUnscaled
      rw [fourier_rescaled_eq_integral]
      apply integral_congr_ae
      filter_upwards [] with x
      have hPhase : -(x : ℂ) * (ξ : ℂ) * Complex.I =
          -((a * x : ℝ) : ℂ) * ((ξ / a : ℝ) : ℂ) * Complex.I := by
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
      dsimp only [g]
      rw [hPhase]
    _ = a⁻¹ • ∫ y : ℝ, g y := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha)]
      rfl
    _ = _ := by
      unfold fourierUnscaled
      rw [fourier_rescaled_eq_integral]

/-- The positive dilation preserves the stretching exponent and gives the
specified transformed positive amplitude and exponential constants.

Math Workspace anchor: h-c6a2fa692a077073
-/
theorem fourierUnscaled_comp_pos_mul_decay {f : ℝ → ℂ} {a s C c : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hc : 0 < c)
    (hDecay : ∀ ξ : ℝ, ‖fourierUnscaled f ξ‖ ≤ C * Real.exp (-c * |ξ| ^ (1 / s))) :
    0 < C / a ∧ 0 < c * a ^ (-1 / s) ∧ ∀ ξ : ℝ,
      ‖fourierUnscaled (fun x => f (a * x)) ξ‖ ≤
        (C / a) * Real.exp (-(c * a ^ (-1 / s)) * |ξ| ^ (1 / s)) := by
  refine ⟨div_pos hC ha, mul_pos hc (Real.rpow_pos_of_pos ha _), ?_⟩
  intro ξ
  have hScale : |ξ / a| ^ (1 / s) = a ^ (-1 / s) * |ξ| ^ (1 / s) := by
    calc
      _ = |ξ| ^ (1 / s) / a ^ (1 / s) := by
        rw [abs_div, abs_of_pos ha, Real.div_rpow (abs_nonneg ξ) ha.le]
      _ = _ := by
        rw [show (-1 : ℝ) / s = -(1 / s) by ring, Real.rpow_neg ha.le, div_eq_mul_inv]
        ring
  rw [fourierUnscaled_comp_pos_mul f ha ξ, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  calc
    _ ≤ a⁻¹ * (C * Real.exp (-c * |ξ / a| ^ (1 / s))) :=
      mul_le_mul_of_nonneg_left (hDecay (ξ / a)) (inv_pos.mpr ha).le
    _ = _ := by
      have hExponent : -c * |ξ / a| ^ (1 / s) = -(c * a ^ (-1 / s)) * |ξ| ^ (1 / s) := by
        rw [hScale]
        ring
      rw [hExponent, div_eq_mul_inv]
      ring

/-- Smooth compact support and all Gevrey derivative bounds survive positive
dilation. The resulting base `aA` gives the same Fourier decay scaling.

Math Workspace anchor: h-c6a2fa692a077073
-/
theorem compact_gevrey_comp_pos_mul {f : ℝ → ℂ} {a s M A : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hfSmooth : ContDiff ℝ ∞ f) (hfSupport : HasCompactSupport f)
    (hDeriv : ∀ (n : ℕ) (x : ℝ),
      ‖iteratedDeriv n f x‖ ≤ M * A ^ n * (n.factorial : ℝ) ^ s) :
    let g : ℝ → ℂ := fun x => f (a * x)
    HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ 0 < a * A ∧
      (∀ (n : ℕ) (x : ℝ),
        iteratedDeriv n g x = (a ^ n : ℝ) • iteratedDeriv n f (a * x) ∧
        ‖iteratedDeriv n g x‖ ≤ M * (a * A) ^ n * (n.factorial : ℝ) ^ s) ∧
      (a * A) ^ (-1 / s) = a ^ (-1 / s) * A ^ (-1 / s) := by
  dsimp only
  have hSupport : HasCompactSupport (fun x : ℝ => f (a * x)) := by
    simpa only [smul_eq_mul] using hfSupport.comp_smul ha.ne'
  have hSmooth : ContDiff ℝ ∞ (fun x : ℝ => f (a * x)) :=
    hfSmooth.comp (contDiff_const.mul contDiff_id)
  refine ⟨hSupport, hSmooth, mul_pos ha hA, ?_, Real.mul_rpow ha.le hA.le⟩
  intro n x
  have hScale := congrFun (iteratedDeriv_comp_const_smul (contDiff_infty.mp hfSmooth n) a) x
  refine ⟨hScale, ?_⟩
  rw [hScale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le n)]
  calc
    _ ≤ a ^ n * (M * A ^ n * (n.factorial : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_left (hDeriv n (a * x)) (pow_nonneg ha.le n)
    _ = _ := by rw [mul_pow]; ring

end MathLibrary.Analysis
