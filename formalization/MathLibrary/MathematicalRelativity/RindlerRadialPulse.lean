import MathLibrary.MathematicalRelativity.ShiftedRindlerClock

/-! # An actual outward null ray between two fixed Rindler clocks -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- Coordinate time at radius `ρ` on the outward ray from radius `R` at zero time.
Math Workspace anchor: h-b71fcf097ca10c6d -/
def outwardRindlerTime (c R ρ : ℝ) : ℝ := R / c * Real.log (ρ / R)

private theorem outwardRindler_phase {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (ρ : ℝ) :
    c * outwardRindlerTime c R ρ / R = Real.log (ρ / R) := by
  unfold outwardRindlerTime
  field_simp

/-- The path really is the future affine null ray in the Minkowski coordinates,
and its coordinate time has the derivative given by the radial null condition.
Math Workspace anchor: h-b71fcf097ca10c6d -/
theorem outwardRindler_ray {c R ρ : ℝ} (hc : 0 < c) (hR : 0 < R) (hρ : R ≤ ρ) :
    let t := outwardRindlerTime c R ρ
    let P := rindlerPlaneChart c R t ρ
    spacetimeSquare ((1, 1) : ℝ × ℝ) = 0 ∧ 0 ≤ P.1 ∧ P.2 = R + P.1 ∧
      HasDerivAt (outwardRindlerTime c R) ((R / c) / ρ) ρ := by
  intro t P
  have hρpos := lt_of_lt_of_le hR hρ
  have hPhase : c * t / R = Real.log (ρ / R) := outwardRindler_phase hc hR ρ
  have hExp : Real.exp (-(c * t / R)) = R / ρ := by
    rw [hPhase, Real.exp_neg, Real.exp_log (div_pos hρpos hR), inv_div]
  have hRay : P.2 - P.1 = R := by
    change ρ * Real.cosh (c * t / R) - ρ * Real.sinh (c * t / R) = R
    rw [← mul_sub, Real.cosh_sub_sinh, hExp, mul_div_cancel₀ _ hρpos.ne']
  refine ⟨by norm_num [spacetimeSquare_eq], ?_, by linarith, ?_⟩
  · change 0 ≤ ρ * Real.sinh (c * t / R)
    rw [hPhase]
    exact mul_nonneg hρpos.le
      (Real.sinh_nonneg_iff.mpr (Real.log_nonneg ((le_div_iff₀ hR).2 (by simpa using hρ))))
  · have hArg : HasDerivAt (fun s : ℝ => s / R) (1 / R) ρ := (hasDerivAt_id ρ).div_const R
    have hLog := ((Real.hasDerivAt_log (div_ne_zero hρpos.ne' hR.ne')).comp ρ hArg).const_mul (R / c)
    change HasDerivAt (fun s => R / c * Real.log (s / R)) _ ρ
    convert hLog using 1
    rw [inv_div]
    field_simp [hc.ne', hR.ne', hρpos.ne']

/-- Frequency measured by the future normalized constant-radius clock, with
the actual outgoing null tangent of the ray in the Minkowski plane.
Math Workspace anchor: h-b71fcf097ca10c6d -/
def outwardRindlerFrequency (c R t ρ : ℝ) : ℝ :=
  spacetimePairing (1, 1) (rindlerPlaneTangent c R t ρ (R / ρ) 0)

private theorem outwardRindlerFrequency_eq {c R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (t : ℝ) :
    outwardRindlerFrequency c R t ρ = c * Real.exp (-(c * t / R)) := by
  have hCoef : ρ * (c * (R / ρ) / R) = c := by field_simp
  have hInner (x : ℝ) : inner ℝ (1 : ℝ) x = x := by
    exact mul_one x
  simp only [outwardRindlerFrequency, spacetimePairing, rindlerPlaneTangent,
    zero_mul, zero_add, one_mul, hInner]
  calc
    _ = (ρ * (c * (R / ρ) / R)) * (Real.cosh (c * t / R) - Real.sinh (c * t / R)) := by ring
    _ = c * (Real.cosh (c * t / R) - Real.sinh (c * t / R)) := by rw [hCoef]
    _ = _ := by rw [Real.cosh_sub_sinh]

/-- The exact travel time, acceleration magnitudes, frequency ratio, and clock
elapsed times for the inner and outer fixed-radius clocks of Exercise 12.2.
Math Workspace anchor: h-b71fcf097ca10c6d -/
theorem rindler_two_radius_pulse {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    let T := outwardRindlerTime c R (2 * R)
    T = R / c * Real.log 2 ∧
      (rindlerPlaneChart c R T (2 * R)).2 = R + (rindlerPlaneChart c R T (2 * R)).1 ∧
      outwardRindlerFrequency c R T (2 * R) / outwardRindlerFrequency c R 0 R = 1 / 2 ∧
      (∀ τ, Real.sqrt (-spacetimeSquare (deriv (fun s => deriv (rindlerProperClock c R) s) τ)) =
        c ^ 2 / R) ∧
      (∀ τ, Real.sqrt (-spacetimeSquare (deriv (fun s => deriv (rindlerProperClock c (2 * R)) s) τ)) =
        c ^ 2 / (2 * R)) ∧
      rindlerProperClock c R T = rindlerPlaneChart c R T R ∧
      rindlerProperClock c (2 * R) (2 * T) = rindlerPlaneChart c R T (2 * R) := by
  intro T
  have h2R : 0 < 2 * R := by positivity
  have hDiv : 2 * R / R = 2 := by field_simp
  have hT : T = R / c * Real.log 2 := by simp only [T, outwardRindlerTime, hDiv]
  have hPhase : c * T / R = Real.log 2 := by
    rw [show T = outwardRindlerTime c R (2 * R) from rfl, outwardRindler_phase hc hR, hDiv]
  have hFlight := outwardRindler_ray (ρ := 2 * R) hc hR (by linarith)
  refine ⟨hT, hFlight.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outwardRindlerFrequency_eq hR h2R, outwardRindlerFrequency_eq hR hR, hPhase, mul_zero,
      zero_div, neg_zero, Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    field_simp
  · intro τ
    have h := rindlerClock_acceleration hc hR hR τ
    rw [h.2.2.2.1.deriv, h.2.2.2.2]
  · intro τ
    have h := rindlerClock_acceleration hc hR h2R τ
    rw [h.2.2.2.1.deriv, h.2.2.2.2]
  · rfl
  · have hSame : c * (2 * T) / (2 * R) = c * T / R := by field_simp
    simp only [rindlerProperClock, rindlerPlaneChart, hSame]

end

end MathLibrary.MathematicalRelativity
