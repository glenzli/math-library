import MathLibrary.MathematicalRelativity.RindlerRadialPulse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The flat Rindler clock family and an arbitrary outward pulse -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open scoped Interval

private theorem rindler_chart_null_coordinates (c R t ρ : ℝ) :
    let P := rindlerPlaneChart c R t ρ
    P.2 + P.1 = ρ * Real.exp (c * t / R) ∧
      P.2 - P.1 = ρ * Real.exp (-(c * t / R)) := by
  simp only [rindlerPlaneChart, ← mul_add, ← mul_sub, Real.cosh_add_sinh, Real.cosh_sub_sinh, and_self]

/-- The positive-half-radius Rindler chart has a positive determinant of its
actual tangent map everywhere.
Math Workspace anchor: h-50958f6d8d41e5dd -/
theorem rindler_chart_jacobian {c R ρ : ℝ} (hc : 0 < c) (hR : 0 < R) (hρ : 0 < ρ) (t : ℝ) :
    let u := rindlerPlaneTangent c R t ρ 1 0
    let w := rindlerPlaneTangent c R t ρ 0 1
    u.1 * w.2 - u.2 * w.1 = ρ * c / R ∧ 0 < u.1 * w.2 - u.2 * w.1 := by
  intro u w
  have hDet : u.1 * w.2 - u.2 * w.1 = ρ * c / R := by
    simp only [u, w, rindlerPlaneTangent, zero_mul, zero_add, mul_one, zero_div, mul_zero, add_zero]
    calc
      _ = (ρ * c / R) * (Real.cosh (c * t / R) ^ 2 - Real.sinh (c * t / R) ^ 2) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
  exact ⟨hDet, hDet ▸ div_pos (mul_pos hρ hc) hR⟩

/-- The chart separates the clock label and the time label on its positive-radius
domain.
Math Workspace anchor: h-50958f6d8d41e5dd -/
theorem rindler_chart_eq_iff {c R ρ₁ ρ₂ t₁ t₂ : ℝ}
    (hc : 0 < c) (hR : 0 < R) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) :
    rindlerPlaneChart c R t₁ ρ₁ = rindlerPlaneChart c R t₂ ρ₂ ↔ t₁ = t₂ ∧ ρ₁ = ρ₂ := by
  constructor
  · intro h
    have hProd (t ρ : ℝ) :
        let P := rindlerPlaneChart c R t ρ
        (P.2 + P.1) * (P.2 - P.1) = ρ ^ 2 := by
      dsimp only
      rw [(rindler_chart_null_coordinates c R t ρ).1, (rindler_chart_null_coordinates c R t ρ).2]
      calc
        _ = ρ ^ 2 * (Real.exp (c * t / R) * Real.exp (-(c * t / R))) := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hSq : ρ₁ ^ 2 = ρ₂ ^ 2 := by rw [← hProd t₁ ρ₁, h, hProd t₂ ρ₂]
    have hρ : ρ₁ = ρ₂ := (sq_eq_sq₀ h₁.le h₂.le).1 hSq
    have hs := congrArg (fun P : ℝ × ℝ => P.2 + P.1) h
    change (rindlerPlaneChart c R t₁ ρ₁).2 + (rindlerPlaneChart c R t₁ ρ₁).1 =
        (rindlerPlaneChart c R t₂ ρ₂).2 + (rindlerPlaneChart c R t₂ ρ₂).1 at hs
    rw [(rindler_chart_null_coordinates c R t₁ ρ₁).1, (rindler_chart_null_coordinates c R t₂ ρ₂).1,
      ← hρ] at hs
    have ht := Real.exp_injective (mul_left_cancel₀ h₁.ne' hs)
    exact ⟨mul_left_cancel₀ hc.ne' ((div_left_inj' hR.ne').1 ht), hρ⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Radial proper distance in an equal-coordinate-time slice is the difference
of the two radial coordinate labels.
Math Workspace anchor: h-50958f6d8d41e5dd -/
theorem rindler_equal_time_radial_length (c R t ρₑ ρᵣ : ℝ) :
    (∫ s in ρₑ..ρᵣ, Real.sqrt (-spacetimeSquare (rindlerPlaneTangent c R t s 0 1))) = ρᵣ - ρₑ := by
  have hRate (s : ℝ) :
      Real.sqrt (-spacetimeSquare (rindlerPlaneTangent c R t s 0 1)) = 1 := by
    rw [(rindlerPlaneChart_metric c R t s 0 1).2]
    norm_num
  simp only [hRate, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- In the reference orbit the Rindler coordinate time is the actual clock's
proper-time label.
Math Workspace anchor: h-50958f6d8d41e5dd -/
theorem rindler_reference_clock (c R t : ℝ) :
    rindlerProperClock c R t = rindlerPlaneChart c R t R := rfl

private theorem outward_frequency_via_null_coordinate {c R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (t : ℝ) :
    let P := rindlerPlaneChart c R t ρ
    outwardRindlerFrequency c R t ρ = (c / ρ) * (P.2 - P.1) := by
  intro P
  have hInner (x : ℝ) : inner ℝ (1 : ℝ) x = x := mul_one x
  simp only [outwardRindlerFrequency, spacetimePairing, rindlerPlaneTangent,
    zero_mul, zero_add, one_mul, hInner, P, rindlerPlaneChart]
  field_simp

/-- An outward Minkowski null ray connects the selected events.
Taking the same affine tangent at emission and reception yields the exact
frequency ratio for arbitrary increasing positive radii.
Math Workspace anchor: h-50958f6d8d41e5dd -/
theorem rindler_outward_frequency_ratio {c R ρₑ ρᵣ : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hₑ : 0 < ρₑ) (hRad : ρₑ < ρᵣ) (tₑ : ℝ) :
    let tᵣ := tₑ + R / c * Real.log (ρᵣ / ρₑ)
    let Pₑ := rindlerPlaneChart c R tₑ ρₑ
    let Pᵣ := rindlerPlaneChart c R tᵣ ρᵣ
    (∃ s > (0 : ℝ), Pᵣ = Pₑ + (s, s)) ∧
      spacetimeSquare ((1, 1) : ℝ × ℝ) = 0 ∧
      0 < outwardRindlerFrequency c R tₑ ρₑ ∧ 0 < outwardRindlerFrequency c R tᵣ ρᵣ ∧
      outwardRindlerFrequency c R tᵣ ρᵣ / outwardRindlerFrequency c R tₑ ρₑ = ρₑ / ρᵣ := by
  intro tᵣ Pₑ Pᵣ
  have hᵣ := hₑ.trans hRad
  have hPhase : c * tᵣ / R = c * tₑ / R + Real.log (ρᵣ / ρₑ) := by
    dsimp only [tᵣ]
    field_simp [hc.ne', hR.ne']
  have hPlusₑ : Pₑ.2 + Pₑ.1 = ρₑ * Real.exp (c * tₑ / R) :=
    (rindler_chart_null_coordinates c R tₑ ρₑ).1
  have hPlusᵣ : Pᵣ.2 + Pᵣ.1 = ρᵣ * Real.exp (c * tₑ / R) * (ρᵣ / ρₑ) := by
    rw [(rindler_chart_null_coordinates c R tᵣ ρᵣ).1, hPhase, Real.exp_add, Real.exp_log (div_pos hᵣ hₑ),
      mul_assoc]
  have hMinusₑ : Pₑ.2 - Pₑ.1 = ρₑ * Real.exp (-(c * tₑ / R)) :=
    (rindler_chart_null_coordinates c R tₑ ρₑ).2
  have hSame : Pᵣ.2 - Pᵣ.1 = Pₑ.2 - Pₑ.1 := by
    rw [(rindler_chart_null_coordinates c R tᵣ ρᵣ).2, hPhase, neg_add, Real.exp_add,
      Real.exp_neg (Real.log _), Real.exp_log (div_pos hᵣ hₑ), inv_div, hMinusₑ]
    field_simp
  have hFuture : Pₑ.2 + Pₑ.1 < Pᵣ.2 + Pᵣ.1 := by
    rw [hPlusₑ, hPlusᵣ]
    calc
      _ < ρᵣ * Real.exp (c * tₑ / R) := mul_lt_mul_of_pos_right hRad (Real.exp_pos _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ((one_le_div hₑ).2 hRad.le)
  have hFreqₑ := outward_frequency_via_null_coordinate (c := c) hR hₑ tₑ
  have hFreqᵣ := outward_frequency_via_null_coordinate (c := c) hR hᵣ tᵣ
  change outwardRindlerFrequency c R tₑ ρₑ = (c / ρₑ) * (Pₑ.2 - Pₑ.1) at hFreqₑ
  change outwardRindlerFrequency c R tᵣ ρᵣ = (c / ρᵣ) * (Pᵣ.2 - Pᵣ.1) at hFreqᵣ
  have hPositive : 0 < Pₑ.2 - Pₑ.1 := by rw [hMinusₑ]; positivity
  refine ⟨⟨Pᵣ.1 - Pₑ.1, by linarith, ?_⟩, by norm_num [spacetimeSquare_eq], ?_, ?_, ?_⟩
  · apply Prod.ext
    · change Pᵣ.1 = Pₑ.1 + (Pᵣ.1 - Pₑ.1)
      ring
    · change Pᵣ.2 = Pₑ.2 + (Pᵣ.1 - Pₑ.1)
      linarith only [hSame]
  · rw [hFreqₑ]
    positivity
  · rw [hFreqᵣ, hSame]
    positivity
  · rw [hFreqᵣ, hFreqₑ, hSame]
    field_simp [hPositive.ne', hc.ne', hₑ.ne', hᵣ.ne']

end

end MathLibrary.MathematicalRelativity
