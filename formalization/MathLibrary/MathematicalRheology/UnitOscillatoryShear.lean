import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unit-amplitude, unit-frequency oscillatory shear -/

namespace MathLibrary.MathematicalRheology

open Function Set

/-- The shear component in Exercise 18.2 at unit amplitude and frequency.

Math Workspace anchor: h-07ff8e583669410d
-/
noncomputable def unitOscillatoryShear (u : ℝ) : ℝ := (Real.cos u + Real.sin u) / 2

/-- The normal component in Exercise 18.2, including its second harmonic.

Math Workspace anchor: h-07ff8e583669410d
-/
noncomputable def unitOscillatoryNormal (u : ℝ) : ℝ :=
  1 / 2 - (1 / 10) * Real.cos (2 * u) + (3 / 10) * Real.sin (2 * u)

private theorem forced_decay_periodic_unique {P : ℝ} (hP : 0 < P)
    {f g q : ℝ → ℝ} (hfP : Periodic f P) (hgP : Periodic g P)
    (hf : ∀ u, HasDerivAt f (q u - f u) u) (hg : ∀ u, HasDerivAt g (q u - g u) u) : f = g := by
  let d := fun u => f u - g u
  let F := fun u : ℝ => Real.exp u * d u
  have hD (u : ℝ) : HasDerivAt d (-d u) u := by
    convert (hf u).sub (hg u) using 1
    dsimp [d]
    ring
  have hF (u : ℝ) : HasDerivAt F 0 u := by
    convert (Real.hasDerivAt_exp u).mul (hD u) using 1
    ring
  have hConst (u : ℝ) : F u = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) u 0
  have hPeriodic : d P = d 0 := by
    have hf₀ : f P = f 0 := by simpa only [zero_add] using hfP 0
    have hg₀ : g P = g 0 := by simpa only [zero_add] using hgP 0
    simp only [d, hf₀, hg₀]
  have hEq : Real.exp P * d 0 = d 0 := by
    simpa only [F, hPeriodic, Real.exp_zero, one_mul] using hConst P
  have hProd : (Real.exp P - 1) * d 0 = 0 := by linarith
  have hFactor : 0 < Real.exp P - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hP)
  have hZero : d 0 = 0 := (mul_eq_zero.mp hProd).resolve_left hFactor.ne'
  funext u
  have hu : Real.exp u * d u = 0 := by
    simpa only [F, hZero, mul_zero] using hConst u
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (Real.exp_ne_zero _))

/-- The displayed components are periodic and satisfy both equations (18.1)
with `w u = cos u`.

Math Workspace anchor: h-07ff8e583669410d
-/
theorem unit_oscillatory_shear_equations :
    Periodic unitOscillatoryShear (2 * Real.pi) ∧
    Periodic unitOscillatoryNormal (2 * Real.pi) ∧
    (∀ u, HasDerivAt unitOscillatoryShear (Real.cos u - unitOscillatoryShear u) u) ∧
    ∀ u, HasDerivAt unitOscillatoryNormal
      (2 * Real.cos u * unitOscillatoryShear u - unitOscillatoryNormal u) u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    simp only [unitOscillatoryShear, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro u
    have hArg : 2 * (u + 2 * Real.pi) = (2 * u + 2 * Real.pi) + 2 * Real.pi := by ring
    simp only [unitOscillatoryNormal, hArg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro u
    convert ((Real.hasDerivAt_cos u).add (Real.hasDerivAt_sin u)).div_const 2 using 1
    unfold unitOscillatoryShear
    ring
  · intro u
    have hScale : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
      simpa only [mul_one] using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hCos := hScale.cos.const_mul (1 / 10 : ℝ)
    have hSin := hScale.sin.const_mul (3 / 10 : ℝ)
    convert ((hasDerivAt_const u (1 / 2 : ℝ)).sub hCos).add hSin using 1
    dsimp only [unitOscillatoryShear, unitOscillatoryNormal]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    ring

/-- No other pair of periodic components satisfies (18.1) with this input.

Math Workspace anchor: h-07ff8e583669410d
-/
theorem unit_oscillatory_shear_unique {B N : ℝ → ℝ}
    (hBP : Periodic B (2 * Real.pi)) (hNP : Periodic N (2 * Real.pi))
    (hB : ∀ u, HasDerivAt B (Real.cos u - B u) u)
    (hN : ∀ u, HasDerivAt N (2 * Real.cos u * B u - N u) u) :
    B = unitOscillatoryShear ∧ N = unitOscillatoryNormal := by
  obtain ⟨hShearP, hNormalP, hShear, hNormal⟩ := unit_oscillatory_shear_equations
  have hPeriod : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hEqual := forced_decay_periodic_unique hPeriod hBP hShearP hB hShear
  rw [hEqual] at hN
  exact ⟨hEqual, forced_decay_periodic_unique hPeriod hNP hNormalP hN hNormal⟩

private theorem unit_normal_phase (u : ℝ) :
    unitOscillatoryNormal u = 1 / 2 - Real.sqrt 10 / 10 * Real.cos (2 * u + Real.arctan 3) := by
  let A := Real.sqrt 10 / 10
  have hSqrt : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hSq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hNorm : Real.sqrt (1 + (3 : ℝ) ^ 2) = Real.sqrt 10 := by norm_num
  have hInv : 1 / Real.sqrt 10 = A := by
    apply (div_eq_iff hSqrt.ne').mpr
    dsimp [A]
    calc
      1 = (Real.sqrt 10) ^ 2 / 10 := by rw [hSq]; norm_num
      _ = _ := by ring
  have hCos : Real.cos (Real.arctan 3) = A := by rw [Real.cos_arctan, hNorm, hInv]
  have hSin : Real.sin (Real.arctan 3) = 3 * A := by
    rw [Real.sin_arctan, hNorm, ← hInv]
    ring
  have hAmpSq : A ^ 2 = 1 / 10 := by
    dsimp [A]
    rw [div_pow, hSq]
    norm_num
  change _ = 1 / 2 - A * Real.cos (2 * u + Real.arctan 3)
  calc
    unitOscillatoryNormal u = 1 / 2 - A ^ 2 * (Real.cos (2 * u) - 3 * Real.sin (2 * u)) := by
      rw [unitOscillatoryNormal, hAmpSq]
      ring
    _ = _ := by rw [Real.cos_add, hCos, hSin]; ring

/-- The claimed maximum and minimum are both attained by the normal component.

Math Workspace anchor: h-07ff8e583669410d
-/
theorem unit_oscillatory_normal_extrema :
    IsGreatest (range unitOscillatoryNormal) (1 / 2 + Real.sqrt 10 / 10) ∧
      IsLeast (range unitOscillatoryNormal) (1 / 2 - Real.sqrt 10 / 10) := by
  have hAmplitude : 0 ≤ Real.sqrt 10 / 10 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨(Real.pi - Real.arctan 3) / 2, ?_⟩
    rw [unit_normal_phase, show 2 * ((Real.pi - Real.arctan 3) / 2) + Real.arctan 3 = Real.pi by ring,
      Real.cos_pi]
    ring
  · rintro _ ⟨u, rfl⟩
    rw [unit_normal_phase]
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * u + Real.arctan 3)) hAmplitude]
  · refine ⟨-Real.arctan 3 / 2, ?_⟩
    rw [unit_normal_phase, show 2 * (-Real.arctan 3 / 2) + Real.arctan 3 = 0 by ring,
      Real.cos_zero, mul_one]
  · rintro _ ⟨u, rfl⟩
    rw [unit_normal_phase]
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * u + Real.arctan 3)) hAmplitude]

/-- Shear zeros occur exactly at `-π/4` modulo `π`, and at each the normal
component equals `1/5`.

Math Workspace anchor: h-07ff8e583669410d
-/
theorem unit_oscillatory_shear_zeros (u : ℝ) :
    (unitOscillatoryShear u = 0 ↔ ∃ k : ℤ, u = -Real.pi / 4 + k * Real.pi) ∧
      (unitOscillatoryShear u = 0 → unitOscillatoryNormal u = 1 / 5) := by
  have hTrig : Real.sin (u + Real.pi / 4) = Real.sqrt 2 * unitOscillatoryShear u := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, unitOscillatoryShear]
    ring
  have hSqrt : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hSin : unitOscillatoryShear u = 0 ↔ Real.sin (u + Real.pi / 4) = 0 := by
    rw [hTrig, mul_eq_zero]
    simp only [hSqrt, false_or]
  constructor
  · rw [hSin, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  · intro h
    have hRelation : Real.sin u = -Real.cos u := by unfold unitOscillatoryShear at h; linarith
    have hPythagoras := Real.sin_sq_add_cos_sq u
    have hCosTwo : Real.cos (2 * u) = 0 := by rw [Real.cos_two_mul', hRelation]; ring
    have hSinTwo : Real.sin (2 * u) = -1 := by
      rw [Real.sin_two_mul, hRelation]
      rw [hRelation] at hPythagoras
      nlinarith
    norm_num [unitOscillatoryNormal, hCosTwo, hSinTwo]

end MathLibrary.MathematicalRheology
