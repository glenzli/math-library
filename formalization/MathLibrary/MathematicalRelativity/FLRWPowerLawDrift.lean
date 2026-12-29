import MathLibrary.MathematicalRelativity.FLRWCosmographicDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Power-law Hubble evolution and fixed-epoch redshift drift. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- An unnormalized power-law scale with positive multiplicative scale and exponent.
Math Workspace anchor: h-7a83b404ccafb5b8 -/
noncomputable def flrwGeneralPowerScale (A p t : ℝ) : ℝ := A * t^p

private theorem general_power_derivative (A p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (flrwGeneralPowerScale A p) (A*p*t^(p-1)) t := by
  simpa only [mul_assoc] using (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).const_mul A

private theorem general_power_second (A p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (flrwGeneralPowerScale A p)) (A*p*(p-1)*t^(p-1-1)) t := by
  have hNear : ∀ᶠ q in 𝓝 t, 0 < q := Ioi_mem_nhds ht
  have hEq : deriv (flrwGeneralPowerScale A p) =ᶠ[𝓝 t] fun q => A*p*q^(p-1) :=
    hNear.mono (fun _ hq => (general_power_derivative A p hq).deriv)
  have h := (Real.hasDerivAt_rpow_const (p := p-1) (Or.inl ht.ne')).const_mul (A*p)
  simpa only [mul_assoc] using h.congr_of_eventuallyEq hEq

/-- Cosmic Hubble and deceleration rates computed from the actual power-law derivatives.
Math Workspace anchor: h-7a83b404ccafb5b8 -/
theorem flrw_general_power_rates {A p t : ℝ} (hA : 0 < A) (hp : 0 < p) (ht : 0 < t) :
    flrwCosmicHubble (flrwGeneralPowerScale A p) t = p/t ∧
      flrwDeceleration (flrwGeneralPowerScale A p) t = (1-p)/p := by
  have hN := (Real.rpow_pos_of_pos ht p).ne'
  constructor
  · rw [flrwCosmicHubble, (general_power_derivative A p ht).deriv, flrwGeneralPowerScale,
      Real.rpow_sub_one ht.ne']
    field_simp [hA.ne', ht.ne', hN]
  · rw [flrwDeceleration, (general_power_second A p ht).deriv, (general_power_derivative A p ht).deriv,
      flrwGeneralPowerScale, Real.rpow_sub_one ht.ne' (p-1), Real.rpow_sub_one ht.ne' p]
    field_simp [hA.ne', hp.ne', ht.ne', hN]
    ring

/-- The drift divided by the receiving Hubble rate at a fixed observation epoch.
Math Workspace anchor: h-7a83b404ccafb5b8 -/
noncomputable def flrwPowerDriftRatio (p z : ℝ) : ℝ := (1+z)-(1+z)^(1/p : ℝ)

/-- The power-law model gives the stated drift and emission-time ratio for the actual
redshift of its cosmic emission and receiving times.
Math Workspace anchor: h-7a83b404ccafb5b8 -/
theorem flrw_general_power_drift {A p em obs : ℝ} (hA : 0 < A) (hp : 0 < p)
    (he : 0 < em) (heo : em < obs) :
    let a := flrwGeneralPowerScale A p
    let z := flrwTemporalRedshift a obs em
    let H₀ := flrwCosmicHubble a obs
    0 < z ∧ em/obs = (1+z)^(-(1/p) : ℝ) ∧
      ((1+z)*H₀-flrwCosmicHubble a em)/H₀ = flrwPowerDriftRatio p z := by
  let a := flrwGeneralPowerScale A p
  let z := flrwTemporalRedshift a obs em
  let H₀ := flrwCosmicHubble a obs
  have ho := he.trans heo
  have hRat : 1 < obs/em := (one_lt_div he).mpr heo
  have hRat0 := zero_lt_one.trans hRat
  have hPos : 0 < em^p := Real.rpow_pos_of_pos he p
  have hEta : 1+z = (obs/em)^p := by
    rw [show 1+z = a obs/a em by simp [z, flrwTemporalRedshift], Real.div_rpow ho.le he.le]
    change (A*obs^p)/(A*em^p) = _
    field_simp [hA.ne', hPos.ne']
  have hLarge : 1 < (obs/em)^p := by
    simpa only [Real.rpow_zero] using (Real.rpow_lt_rpow_left_iff hRat).mpr hp
  have hz : 0 < z := by rw [← hEta] at hLarge; linarith
  have hPow : (1+z)^(1/p : ℝ) = obs/em := by
    rw [hEta, ← Real.rpow_mul hRat0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
  refine ⟨hz, ?_, ?_⟩
  · rw [Real.rpow_neg (by linarith : 0 ≤ 1+z), hPow, inv_div]
  · change ((1+z)*H₀-flrwCosmicHubble a em)/H₀ = flrwPowerDriftRatio p z
    have hHo : H₀ = p/obs := (flrw_general_power_rates hA hp ho).1
    have hHe : flrwCosmicHubble a em = p/em := (flrw_general_power_rates hA hp he).1
    rw [hHo, hHe, flrwPowerDriftRatio, hPow]
    field_simp [hp.ne', ho.ne', he.ne']

/-- The positive-redshift drift reverses sign precisely at exponent one.
Math Workspace anchor: h-7a83b404ccafb5b8 -/
theorem flrw_power_drift_sign {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    let G := flrwPowerDriftRatio p z
    (G < 0 ↔ p < 1) ∧ (0 < G ↔ 1 < p) ∧ (G = 0 ↔ p = 1) := by
  let X := 1+z
  let G := flrwPowerDriftRatio p z
  have hX : 1 < X := by dsimp [X]; linarith
  have hNeg : G < 0 ↔ p < 1 := calc
    G < 0 ↔ X < X^(1/p : ℝ) := sub_neg
    _ ↔ X^(1 : ℝ) < X^(1/p : ℝ) := by rw [Real.rpow_one]
    _ ↔ 1 < 1/p := Real.rpow_lt_rpow_left_iff hX
    _ ↔ p < 1 := by rw [lt_div_iff₀ hp, one_mul]
  have hPos : 0 < G ↔ 1 < p := calc
    0 < G ↔ X^(1/p : ℝ) < X := sub_pos
    _ ↔ X^(1/p : ℝ) < X^(1 : ℝ) := by rw [Real.rpow_one]
    _ ↔ 1/p < 1 := Real.rpow_lt_rpow_left_iff hX
    _ ↔ 1 < p := by rw [div_lt_iff₀ hp, one_mul]
  refine ⟨hNeg, hPos, ?_⟩
  constructor
  · intro h
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact ((hNeg.mpr hlt).ne) h
    · exact ((hPos.mpr hgt).ne') h
  · intro h
    simp [h, flrwPowerDriftRatio]

private theorem power_drift_example_exact_forms {r : ℝ} (hr : 0 < r) :
    let x := Real.sqrt (1+r)
    flrwPowerDriftRatio (2/3) r + r/2 = -((2*x+1)/(2*(x+1)^2))*r^2 ∧
      flrwPowerDriftRatio 2 r - r/2 = (1/(2*(x+1)^2))*r^2 := by
  let x := Real.sqrt (1+r)
  have hpos : 0 < 1+r := by linarith
  have hs : x^2 = 1+r := Real.sq_sqrt hpos.le
  have hx : 0 < x := Real.sqrt_pos.mpr hpos
  have hn : x+1 ≠ 0 := (by linarith : 0 < x+1).ne'
  have hR : r = (x-1)*(x+1) := by nlinarith
  have h₁ : flrwPowerDriftRatio (2/3) r = (1+r)-x^3 := by
    unfold flrwPowerDriftRatio
    rw [show (1/(2/3 : ℝ)) = 3/2 by norm_num, Real.rpow_div_two_eq_sqrt _ hpos.le]
    exact congrArg (fun v : ℝ => 1+r-v) (Real.rpow_natCast x 3)
  have h₂ : flrwPowerDriftRatio 2 r = (1+r)-x := by
    unfold flrwPowerDriftRatio
    rw [← Real.sqrt_eq_rpow]
  constructor
  · change flrwPowerDriftRatio (2/3) r + r/2 = -((2*x+1)/(2*(x+1)^2))*r^2
    rw [h₁, hR]
    field_simp [hn]
    ring
  · change flrwPowerDriftRatio 2 r - r/2 = (1/(2*(x+1)^2))*r^2
    rw [h₂, hR]
    field_simp [hn]
    ring

/-- Both power-law examples have strict opposite signs and the claimed first-order terms
with a rigorous quadratic error bound on the positive-redshift side.
Math Workspace anchor: h-e94cd8493c9d1341 -/
theorem flrw_power_drift_exercise {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    flrwDeceleration (flrwGeneralPowerScale A (2/3)) t = 1/2 ∧
      flrwDeceleration (flrwGeneralPowerScale A 2) t = -(1/2) ∧
      (∀ z > 0, flrwPowerDriftRatio (2/3) z < 0 ∧ 0 < flrwPowerDriftRatio 2 z) ∧
      ((fun z => flrwPowerDriftRatio (2/3) z + z/2) =O[𝓝[Ioi (0 : ℝ)] 0] fun z => z^2) ∧
      ((fun z => flrwPowerDriftRatio 2 z - z/2) =O[𝓝[Ioi (0 : ℝ)] 0] fun z => z^2) := by
  have h₂₃ := (flrw_general_power_rates hA (p := 2/3) (by norm_num) ht).2
  have h₂ := (flrw_general_power_rates hA (p := 2) (by norm_num) ht).2
  norm_num at h₂₃ h₂
  refine ⟨h₂₃, h₂, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨((flrw_power_drift_sign (p := 2/3) (by norm_num) hz).1).mpr (by norm_num),
      ((flrw_power_drift_sign (p := 2) (by norm_num) hz).2.1).mpr (by norm_num)⟩
  · apply Asymptotics.IsBigO.of_bound (1/2)
    have hNear : ∀ᶠ z in 𝓝[Ioi (0 : ℝ)] 0, 0 < z := self_mem_nhdsWithin
    filter_upwards [hNear] with z hz
    let x := Real.sqrt (1+z)
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hd : 0 < 2*(x+1)^2 := by positivity
    have hC : 0 ≤ (2*x+1)/(2*(x+1)^2) := div_nonneg (by linarith) hd.le
    have hMax : (2*x+1)/(2*(x+1)^2) ≤ 1/2 :=
      (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg x])
    rw [(power_drift_example_exact_forms hz).1, norm_mul]
    change abs (-((2*x+1)/(2*(x+1)^2))) * ‖z^2‖ ≤ _
    rw [abs_neg, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hMax (norm_nonneg _)
  · apply Asymptotics.IsBigO.of_bound (1/2)
    have hNear : ∀ᶠ z in 𝓝[Ioi (0 : ℝ)] 0, 0 < z := self_mem_nhdsWithin
    filter_upwards [hNear] with z hz
    let x := Real.sqrt (1+z)
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hd : 0 < 2*(x+1)^2 := by positivity
    have hC : 0 ≤ 1/(2*(x+1)^2) := one_div_nonneg.mpr hd.le
    have hMax : 1/(2*(x+1)^2) ≤ 1/2 :=
      (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg x])
    rw [(power_drift_example_exact_forms hz).2, norm_mul]
    change abs (1/(2*(x+1)^2)) * ‖z^2‖ ≤ _
    rw [abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hMax (norm_nonneg _)

end MathLibrary.MathematicalRelativity
