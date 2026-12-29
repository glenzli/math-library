import MathLibrary.MathematicalRelativity.RotatingSynchronization

/-! # Local lengths and signed light speed on the rotating circular chart -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open scoped Interval

private theorem rotating_frame_parameters {c R Ω : ℝ} (hc : 0 < c) (hβ : |R * Ω / c| < 1) :
    let v := R * Ω
    let σ := Real.sqrt (1 - (v / c) ^ 2)
    0 < c - v ∧ 0 < c + v ∧ 0 < σ ∧ c ^ 2 - v ^ 2 = c ^ 2 * σ ^ 2 := by
  intro v σ
  obtain ⟨hl, hu⟩ := abs_lt.mp hβ
  have hvl := (lt_div_iff₀ hc).1 hl
  have hvu := (div_lt_iff₀ hc).1 hu
  have hq : 0 < 1 - (v / c) ^ 2 := by
    have hSq : (v / c) ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
    linarith
  refine ⟨by dsimp [v]; linarith, by dsimp [v]; linarith, Real.sqrt_pos.mpr hq, ?_⟩
  rw [show σ ^ 2 = 1 - (v / c) ^ 2 from Real.sq_sqrt hq.le]
  field_simp

private theorem rotatingCylinder_tangent_square (c R Ω t θ dt dθ : ℝ) :
    spacetimeSquare (rotatingCylinderTangent c R Ω t θ dt dθ) =
      c ^ 2 * dt ^ 2 - R ^ 2 * (Ω * dt + dθ) ^ 2 := by
  have hT : rotatingCylinderTangent c R Ω t θ dt dθ =
      rotatingCylinderTangent (c * dt) R (Ω * dt + dθ) 0 (θ + Ω * t) 1 0 := by
    simp [rotatingCylinderTangent]
  rw [hT, spacetimeSquare, rotatingCylinder_observer_pairing]
  ring

/-- The completed square (11.4) computed from the actual Minkowski tangent.
Math Workspace anchor: h-e237ee277498977c -/
theorem rotatingCylinder_completed_square {c R Ω : ℝ} (hc : 0 < c) (hβ : |R * Ω / c| < 1)
    (t θ dt dθ : ℝ) :
    let v := R * Ω
    let σ := Real.sqrt (1 - (v / c) ^ 2)
    let k := R * v / (c ^ 2 - v ^ 2)
    spacetimeSquare (rotatingCylinderTangent c R Ω t θ dt dθ) =
      c ^ 2 * σ ^ 2 * (dt - k * dθ) ^ 2 - (R / σ) ^ 2 * dθ ^ 2 := by
  intro v σ k
  obtain ⟨_, _, hσ, hA⟩ := rotating_frame_parameters hc hβ
  have hApos : 0 < c ^ 2 - v ^ 2 := by rw [hA]; positivity
  have hσSq : σ ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hc.ne')).2 (by rw [hA]; ring)
  have hLengthSq : (R / σ) ^ 2 = (R ^ 2 * c ^ 2) / (c ^ 2 - v ^ 2) := by
    rw [div_pow, hσSq, div_div_eq_mul_div]
  rw [rotatingCylinder_tangent_square, ← hA, hLengthSq]
  change c ^ 2 * dt ^ 2 - R ^ 2 * (Ω * dt + dθ) ^ 2 =
    (c ^ 2 - v ^ 2) * (dt - R * v / (c ^ 2 - v ^ 2) * dθ) ^ 2 -
      (R ^ 2 * c ^ 2 / (c ^ 2 - v ^ 2)) * dθ ^ 2
  field_simp [hApos.ne']
  dsimp only [v]
  ring

/-- The actual spacelike arc length on the Minkowski cylinder for an affine
laboratory-time lift of the circular angle. The constant-time and locally
simultaneous lifts are obtained by using their respective slopes.
Math Workspace anchor: h-e237ee277498977c -/
def rotatingCircleSliceLength (c R Ω t₀ slope : ℝ) : ℝ :=
  ∫ θ in 0..(2 * Real.pi),
    Real.sqrt (-spacetimeSquare (rotatingCylinderTangent c R Ω (t₀ + slope * θ) θ slope 1))

/-- The local rest-frame circumference and the laboratory equal-time circumference
come from the two stated slices, with the required relation to the actual clock gap.
Math Workspace anchor: h-e237ee277498977c -/
theorem rotatingCircumference_lengths {c R Ω : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hβ : |R * Ω / c| < 1) (t₀ : ℝ) :
    let v := R * Ω
    let σ := Real.sqrt (1 - (v / c) ^ 2)
    let k := R * v / (c ^ 2 - v ^ 2)
    let Llocal := rotatingCircleSliceLength c R Ω t₀ k
    let Llab := rotatingCircleSliceLength c R Ω t₀ 0
    let tPlus := 2 * Real.pi / (c / R - Ω)
    let tMinus := 2 * Real.pi / (c / R + Ω)
    IsRotatingSynchronizationLift c R Ω (fun θ => t₀ + k * θ) ∧
      Llocal = 2 * Real.pi * (R / σ) ∧ Llab = 2 * Real.pi * R ∧
      rotatingClockProperTime c R Ω tPlus - rotatingClockProperTime c R Ω tMinus =
        2 * Llocal * v / c ^ 2 ∧
      (Ω ≠ 0 → Llab < Llocal ∧
        ∀ lab, IsRotatingSynchronizationLift c R Ω lab → lab (2 * Real.pi) ≠ lab 0) := by
  intro v σ k Llocal Llab tPlus tMinus
  obtain ⟨_, _, hσ, _⟩ := rotating_frame_parameters hc hβ
  have hLocSquare (θ : ℝ) :
      spacetimeSquare (rotatingCylinderTangent c R Ω (t₀ + k * θ) θ k 1) = -(R / σ) ^ 2 := by
    have h := rotatingCylinder_completed_square hc hβ (t₀ + k * θ) θ k 1
    change spacetimeSquare (rotatingCylinderTangent c R Ω (t₀ + k * θ) θ k 1) =
      c ^ 2 * σ ^ 2 * (k - k * 1) ^ 2 - (R / σ) ^ 2 * 1 ^ 2 at h
    simpa using h
  have hLabSquare (θ : ℝ) :
      spacetimeSquare (rotatingCylinderTangent c R Ω (t₀ + 0 * θ) θ 0 1) = -R ^ 2 := by
    simp [rotatingCylinder_tangent_square]
  have hLocLen : Llocal = 2 * Real.pi * (R / σ) := by
    simp only [Llocal, rotatingCircleSliceLength, hLocSquare, neg_neg,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [Real.sqrt_sq (show 0 ≤ R / σ from div_nonneg hR.le hσ.le)]
  have hLabLen : Llab = 2 * Real.pi * R := by
    simp only [Llab, rotatingCircleSliceLength, hLabSquare, neg_neg, Real.sqrt_sq hR.le,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hK : k = R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2) := by
    dsimp only [k, v]
    ring
  have hLift : IsRotatingSynchronizationLift c R Ω (fun θ => t₀ + k * θ) := by
    rw [hK]
    exact rotating_affine_synchronization_lift hc hβ t₀
  refine ⟨hLift, hLocLen, hLabLen, ?_, ?_⟩
  · have hArrival : rotatingClockProperTime c R Ω tPlus - rotatingClockProperTime c R Ω tMinus =
        4 * Real.pi * R ^ 2 * Ω / (c ^ 2 * σ) := (rotating_clock_first_arrivals hc hR hβ).2.2.2
    rw [hArrival, hLocLen]
    dsimp only [v]
    field_simp [hc.ne', hσ.ne']
    ring
  · intro hΩ
    have hβSq : (v / c) ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
    have hσSq : σ ^ 2 = 1 - (v / c) ^ 2 := Real.sq_sqrt (by linarith)
    have hσLt : σ < 1 := by
      by_contra! h
      have hTwo : 1 ≤ σ ^ 2 := one_le_pow₀ h
      have hV : v / c ≠ 0 := div_ne_zero (mul_ne_zero hR.ne' hΩ) hc.ne'
      nlinarith only [hTwo, hσSq, sq_pos_of_ne_zero hV]
    have hRstrict : R < R / σ := (lt_div_iff₀ hσ).2 (by nlinarith [mul_pos hR (sub_pos.mpr hσLt)])
    refine ⟨?_, ?_⟩
    · rw [hLabLen, hLocLen]
      exact mul_lt_mul_of_pos_left hRstrict (by positivity)
    · intro lab hLabLift hSame
      have hLabTime := (rotating_synchronization_holonomy hc hR hβ hLabLift).2.2.2.1
      have hNumer : 2 * Real.pi * R ^ 2 * Ω ≠ 0 := mul_ne_zero (by positivity) hΩ
      obtain ⟨_, _, _, hA⟩ := rotating_frame_parameters hc hβ
      have hD : c ^ 2 - (R * Ω) ^ 2 ≠ 0 := by rw [hA]; positivity
      exact div_ne_zero hNumer hD (by rw [← hLabTime, hSame, sub_self])

/-- Substituting the two coordinate angular rates in the signed local readouts
gives positive local time increments and speeds `+c` and `-c`.
Math Workspace anchor: h-882203d3e990ade7 -/
theorem rotatingCylinder_signed_local_light_speed {c R Ω : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hβ : |R * Ω / c| < 1) :
    let v := R * Ω
    let σ := Real.sqrt (1 - (v / c) ^ 2)
    let k := R * v / (c ^ 2 - v ^ 2)
    let uPlus := c / R - Ω
    let uMinus := -(c / R) - Ω
    1 - k * uPlus = c / (c + v) ∧ 1 - k * uMinus = c / (c - v) ∧
      0 < σ * (1 - k * uPlus) ∧ 0 < σ * (1 - k * uMinus) ∧
      (R / σ * uPlus) / (σ * (1 - k * uPlus)) = c ∧
      (R / σ * uMinus) / (σ * (1 - k * uMinus)) = -c := by
  intro v σ k uPlus uMinus
  obtain ⟨hM, hP, hσ, hA⟩ := rotating_frame_parameters hc hβ
  have hFact : c ^ 2 - v ^ 2 = (c - v) * (c + v) := by ring
  have hProdσ : (c - v) * (c + v) = c ^ 2 * σ ^ 2 := hFact.symm.trans hA
  have hMn : c - v ≠ 0 := hM.ne'
  have hPn : c + v ≠ 0 := hP.ne'
  have hσn : σ ≠ 0 := hσ.ne'
  have hAnglePlus : R * uPlus = c - v := by
    dsimp only [uPlus, v]
    field_simp [hR.ne']
  have hAngleMinus : R * uMinus = -(c + v) := by
    dsimp only [uMinus, v]
    field_simp [hR.ne']
    ring
  have hPlus : 1 - k * uPlus = c / (c + v) := by
    have hCoeff : k * uPlus = (R * uPlus) * v / (c ^ 2 - v ^ 2) := by dsimp only [k]; ring
    rw [hCoeff, hAnglePlus, hFact, mul_div_mul_left _ _ hMn]
    calc
      1 - v / (c + v) = ((c + v) - v) / (c + v) := by rw [sub_div, div_self hPn]
      _ = _ := by rw [add_sub_cancel_right]
  have hMinus : 1 - k * uMinus = c / (c - v) := by
    have hCoeff : k * uMinus = (R * uMinus) * v / (c ^ 2 - v ^ 2) := by dsimp only [k]; ring
    have hNum : -(c + v) * v = (c + v) * (-v) := by ring
    rw [hCoeff, hAngleMinus, hFact, hNum, mul_comm (c - v) (c + v), mul_div_mul_left _ _ hPn]
    calc
      1 - (-v) / (c - v) = ((c - v) - (-v)) / (c - v) := by rw [sub_div, div_self hMn]
      _ = _ := by rw [sub_neg_eq_add, sub_add_cancel]
  have hRatePlus : 0 < σ * (c / (c + v)) := mul_pos hσ (div_pos hc hP)
  have hRateMinus : 0 < σ * (c / (c - v)) := mul_pos hσ (div_pos hc hM)
  refine ⟨hPlus, hMinus, hPlus ▸ hRatePlus, hMinus ▸ hRateMinus, ?_, ?_⟩
  · rw [hPlus]
    apply (div_eq_iff hRatePlus.ne').2
    calc
      R / σ * uPlus = (R * uPlus) / σ := by ring
      _ = (c - v) / σ := by rw [hAnglePlus]
      _ = _ := by
        rw [show c * (σ * (c / (c + v))) = σ * c ^ 2 / (c + v) by ring]
        apply (div_eq_div_iff hσn hPn).2
        linear_combination hProdσ
  · rw [hMinus]
    apply (div_eq_iff hRateMinus.ne').2
    calc
      R / σ * uMinus = (R * uMinus) / σ := by ring
      _ = -(c + v) / σ := by rw [hAngleMinus]
      _ = _ := by
        rw [show -c * (σ * (c / (c - v))) = -(σ * c ^ 2) / (c - v) by ring]
        apply (div_eq_div_iff hσn hMn).2
        linear_combination -hProdσ

end

end MathLibrary.MathematicalRelativity
