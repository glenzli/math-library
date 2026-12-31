import MathLibrary.MathematicalControl.ScalarPassiveCoupling
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Retaining the full dissipation of an unforced output
-/

namespace MathLibrary.MathematicalControl

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The total storage of the two scalar components.
Math Workspace anchor: h-69f9a1b25c84c4ea. -/
def scalarPassivePairEnergy (x₁ x₂ : ℝ) : ℝ := (x₁ ^ 2 + x₂ ^ 2) / 2

/-- The signed interconnection cancels the two internal power terms at every differentiable time.
Math Workspace anchor: h-69f9a1b25c84c4ea. -/
theorem scalar_passive_forced_energy_hasDerivAt (a₁ a₂ : ℝ) (x₁ x₂ d₁ d₂ : ℝ → ℝ) (t : ℝ)
    (h₁ : HasDerivAt x₁ (-a₁ * x₁ t + d₁ t - x₂ t) t)
    (h₂ : HasDerivAt x₂ (-a₂ * x₂ t + d₂ t + x₁ t) t) :
    HasDerivAt (fun s => scalarPassivePairEnergy (x₁ s) (x₂ s))
      (d₁ t * x₁ t + d₂ t * x₂ t - a₁ * x₁ t ^ 2 - a₂ * x₂ t ^ 2) t := by
  unfold scalarPassivePairEnergy
  convert ((h₁.pow 2).add (h₂.pow 2)).div_const 2 using 1
  norm_num
  ring

/-- An almost-everywhere scalar storage rate bound integrates with the indicated output coefficients.
Math Workspace anchor: h-69f9a1b25c84c4ea. -/
theorem integrate_scalar_passive_rate {T : ℝ} (hT : 0 ≤ T) {V q g₁ g₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hV : AbsolutelyContinuousOnInterval V 0 T) (hqi : IntervalIntegrable q volume 0 T)
    (hg₁ : IntervalIntegrable g₁ volume 0 T) (hg₂ : IntervalIntegrable g₂ volume 0 T)
    (hbound : ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv V t ≤ q t - c₁ * g₁ t - c₂ * g₂ t) :
    V T + c₁ * (∫ t in 0..T, g₁ t) + c₂ * (∫ t in 0..T, g₂ t) ≤ V 0 + ∫ t in 0..T, q t := by
  have hqi' : IntervalIntegrable (fun t => q t - c₁ * g₁ t - c₂ * g₂ t) volume 0 T :=
    (hqi.sub (hg₁.const_mul c₁)).sub (hg₂.const_mul c₂)
  have h := intervalIntegral.integral_mono_ae_restrict hT hV.intervalIntegrable_deriv hqi'
    ((ae_restrict_iff' measurableSet_Icc).2 hbound)
  rw [hV.integral_deriv_eq_sub, intervalIntegral.integral_sub (hqi.sub (hg₁.const_mul c₁)) (hg₂.const_mul c₂),
    intervalIntegral.integral_sub hqi (hg₁.const_mul c₁), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- With a₁=1, a₂=2 and zero second disturbance, the second output retains its full coefficient two.
Math Workspace anchor: h-69f9a1b25c84c4ea. -/
theorem scalar_passive_one_input_energy_bound {T : ℝ} (hT : 0 ≤ T) (x₁ x₂ d : ℝ → ℝ)
    (hx₁ : AbsolutelyContinuousOnInterval x₁ 0 T) (hx₂ : AbsolutelyContinuousOnInterval x₂ 0 T)
    (hd : MemLp d 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      HasDerivAt x₁ (-x₁ t + d t - x₂ t) t ∧ HasDerivAt x₂ (-2 * x₂ t + x₁ t) t) :
    scalarPassivePairEnergy (x₁ T) (x₂ T) + (1 / 2 : ℝ) * (∫ t in 0..T, x₁ t ^ 2) +
      2 * (∫ t in 0..T, x₂ t ^ 2) ≤ scalarPassivePairEnergy (x₁ 0) (x₂ 0) +
      (1 / 2 : ℝ) * (∫ t in 0..T, d t ^ 2) := by
  let V (t : ℝ) := scalarPassivePairEnergy (x₁ t) (x₂ t)
  have hV : AbsolutelyContinuousOnInterval V 0 T := by
    simpa [V, scalarPassivePairEnergy, pow_two, div_eq_mul_inv, mul_comm] using
      (((hx₁.fun_mul hx₁).add (hx₂.fun_mul hx₂)).const_mul (2 : ℝ)⁻¹)
  have hxd₁ : IntervalIntegrable (fun t => x₁ t ^ 2) volume 0 T :=
    (hx₁.continuousOn.pow 2).intervalIntegrable
  have hxd₂ : IntervalIntegrable (fun t => x₂ t ^ 2) volume 0 T :=
    (hx₂.continuousOn.pow 2).intervalIntegrable
  have hdi : IntervalIntegrable (fun t => d t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hd.integrable_sq
  have hbound : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      deriv V t ≤ (1 / 2 : ℝ) * d t ^ 2 - (1 / 2 : ℝ) * x₁ t ^ 2 - 2 * x₂ t ^ 2 := by
    filter_upwards [hode] with t ht hmem
    have h := ht hmem
    have hv : HasDerivAt V (d t * x₁ t - x₁ t ^ 2 - 2 * x₂ t ^ 2) t := by
      simpa only [V, Pi.zero_apply, zero_mul, add_zero, one_mul, neg_one_mul] using
        scalar_passive_forced_energy_hasDerivAt 1 2 x₁ x₂ d 0 t (by simpa using h.1) (by simpa using h.2)
    rw [hv.deriv]
    nlinarith [sq_nonneg (d t - x₁ t)]
  simpa only [V, intervalIntegral.integral_const_mul] using
    integrate_scalar_passive_rate hT hV (hdi.const_mul (1 / 2 : ℝ)) hxd₁ hxd₂ hbound

/-- The increase from coefficient one to two contributes another nonnegative output integral.
Math Workspace anchor: h-69f9a1b25c84c4ea. -/
theorem scalar_passive_second_output_improvement {T : ℝ} (hT : 0 ≤ T) (x₂ : ℝ → ℝ) :
    (∫ t in 0..T, x₂ t ^ 2) ≤ 2 * (∫ t in 0..T, x₂ t ^ 2) ∧
      ((∫ t in 0..T, x₂ t ^ 2) < 2 * (∫ t in 0..T, x₂ t ^ 2) ↔ 0 < ∫ t in 0..T, x₂ t ^ 2) := by
  have h : 0 ≤ ∫ t in 0..T, x₂ t ^ 2 := intervalIntegral.integral_nonneg hT (fun t _ => sq_nonneg _)
  constructor
  · linarith only [h]
  · constructor <;> intro h' <;> linarith only [h']

end

end MathLibrary.MathematicalControl
