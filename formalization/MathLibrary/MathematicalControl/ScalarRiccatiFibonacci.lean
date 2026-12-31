import MathLibrary.MathematicalControl.OneStepQuadraticControl
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp

/-!
# The unit scalar Riccati recurrence

Zero terminal weight produces consecutive Fibonacci ratios at even indices.
The exact error recurrence gives both convergence and the limiting error ratio.
-/

namespace MathLibrary.MathematicalControl

open Filter
open scoped goldenRatio Topology

noncomputable section

/-- The scalar Riccati update at unit transition, input, and weights.
Math Workspace anchor: h-fdc44a00145f57db. -/
def unitScalarRiccati (p : ℝ) : ℝ := 1 + p / (1 + p)

/-- The update is the value coefficient of the scalar one-step problem.
Math Workspace anchor: h-fdc44a00145f57db. -/
theorem unitScalarRiccati_eq_valueCoefficient (p : ℝ) :
    unitScalarRiccati p = scalarOneStepValueCoefficient 1 1 1 1 p := by
  simp [unitScalarRiccati, scalarOneStepValueCoefficient]

/-- The value coefficient obtained after a given number of steps with zero terminal weight.
Math Workspace anchor: h-fdc44a00145f57db. -/
def zeroTerminalScalarRiccati : ℕ → ℝ
  | 0 => 0
  | n + 1 => unitScalarRiccati (zeroTerminalScalarRiccati n)

/-- The first three nonzero values are 1, 3/2, and 8/5.
Math Workspace anchor: h-fdc44a00145f57db. -/
theorem zeroTerminalScalarRiccati_initial :
    zeroTerminalScalarRiccati 1 = 1 ∧ zeroTerminalScalarRiccati 2 = 3 / 2 ∧
      zeroTerminalScalarRiccati 3 = 8 / 5 := by
  norm_num [zeroTerminalScalarRiccati, unitScalarRiccati]

private theorem zeroTerminalScalarRiccati_nonneg (n : ℕ) : 0 ≤ zeroTerminalScalarRiccati n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg zero_le_one (div_nonneg ih (by linarith))

private theorem scalarRiccatiGolden_fixed : unitScalarRiccati φ = φ := by
  let g : ℝ := φ
  have hp : 0 < g := Real.goldenRatio_pos
  have hsq : g ^ 2 = g + 1 := Real.goldenRatio_sq
  have hd : 1 + g ≠ 0 := (by linarith : 0 < 1 + g).ne'
  change 1 + g / (1 + g) = g
  field_simp [hd]
  nlinarith

private theorem zeroTerminalScalarRiccati_fib_succ (n : ℕ) :
    zeroTerminalScalarRiccati (n + 1) = (Nat.fib (2 * n + 2) : ℝ) / Nat.fib (2 * n + 1) := by
  induction n with
  | zero => norm_num [zeroTerminalScalarRiccati, unitScalarRiccati]
  | succ n ih =>
    let a : ℝ := Nat.fib (2 * n + 1)
    let b : ℝ := Nat.fib (2 * n + 2)
    have ha : 0 < a := by
      change 0 < (Nat.fib (2 * n + 1) : ℝ)
      exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * n + 1)
    have hb : 0 < b := by
      change 0 < (Nat.fib (2 * n + 2) : ℝ)
      exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * n + 2)
    have hab : 0 < a + b := add_pos ha hb
    have hc : (Nat.fib (2 * n + 3) : ℝ) = a + b := by
      rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
    have hd : (Nat.fib (2 * n + 4) : ℝ) = b + (a + b) := by
      rw [show 2 * n + 4 = (2 * n + 2) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
      exact congrArg (fun c => b + c) hc
    rw [zeroTerminalScalarRiccati, ih, show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega, hc, hd]
    change 1 + (b / a) / (1 + b / a) = (b + (a + b)) / (a + b)
    have hden : 0 < 1 + b / a := by linarith [div_pos hb ha]
    field_simp [ha.ne', hab.ne', hden.ne']
    ring

/-- Every positive horizon has exactly the Fibonacci ratio in the question.
Math Workspace anchor: h-fdc44a00145f57db. -/
theorem zeroTerminalScalarRiccati_fib (n : ℕ) (hn : 1 ≤ n) :
    zeroTerminalScalarRiccati n = (Nat.fib (2 * n) : ℝ) / Nat.fib (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
  exact zeroTerminalScalarRiccati_fib_succ m

/-- The exact one-step error recurrence for the positive fixed point.
Math Workspace anchor: h-fdc44a00145f57db. -/
theorem zeroTerminalScalarRiccati_error (n : ℕ) :
    φ - zeroTerminalScalarRiccati (n + 1) =
      (φ - zeroTerminalScalarRiccati n) / ((1 + φ) * (1 + zeroTerminalScalarRiccati n)) := by
  let p := zeroTerminalScalarRiccati n
  have hφ : 1 + φ ≠ 0 := (by linarith [Real.goldenRatio_pos] : 0 < 1 + φ).ne'
  have hp : 1 + p ≠ 0 := (by linarith [zeroTerminalScalarRiccati_nonneg n] : 0 < 1 + p).ne'
  change φ - unitScalarRiccati p = (φ - p) / ((1 + φ) * (1 + p))
  calc
    _ = unitScalarRiccati φ - unitScalarRiccati p := congrArg (· - unitScalarRiccati p) scalarRiccatiGolden_fixed.symm
    _ = _ := by
      unfold unitScalarRiccati
      field_simp [hφ, hp]
      ring

private theorem zeroTerminalScalarRiccati_error_pos (n : ℕ) : 0 < φ - zeroTerminalScalarRiccati n := by
  induction n with
  | zero => simpa only [zeroTerminalScalarRiccati, sub_zero] using Real.goldenRatio_pos
  | succ n ih =>
    rw [zeroTerminalScalarRiccati_error]
    exact div_pos ih (mul_pos (by linarith [Real.goldenRatio_pos])
      (by linarith [zeroTerminalScalarRiccati_nonneg n]))

/-- Each step reduces the positive remaining error by at least the stated geometric factor.
Math Workspace anchor: h-fdc44a00145f57db. -/
theorem zeroTerminalScalarRiccati_error_bound (n : ℕ) :
    φ - zeroTerminalScalarRiccati (n + 1) ≤ (1 + φ)⁻¹ * (φ - zeroTerminalScalarRiccati n) := by
  rw [zeroTerminalScalarRiccati_error, mul_comm ((1 + φ)⁻¹), ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (zeroTerminalScalarRiccati_error_pos n).le
    (by linarith [Real.goldenRatio_pos])
  exact le_mul_of_one_le_right (by linarith [Real.goldenRatio_pos])
    (by linarith [zeroTerminalScalarRiccati_nonneg n])

/-- The finite-horizon value coefficients converge to the golden ratio.
Math Workspace anchor: h-fdc44a00145f57db. -/
theorem zeroTerminalScalarRiccati_tendsto : Tendsto zeroTerminalScalarRiccati atTop (𝓝 φ) := by
  let r : ℝ := (1 + φ)⁻¹
  have hr₀ : 0 < r := inv_pos.mpr (by linarith [Real.goldenRatio_pos])
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.goldenRatio_pos])
  have hb (n : ℕ) : φ - zeroTerminalScalarRiccati n ≤ φ * r ^ n := by
    induction n with
    | zero => simp [zeroTerminalScalarRiccati]
    | succ n ih =>
      calc
        _ ≤ r * (φ - zeroTerminalScalarRiccati n) := zeroTerminalScalarRiccati_error_bound n
        _ ≤ r * (φ * r ^ n) := mul_le_mul_of_nonneg_left ih hr₀.le
        _ = φ * r ^ (n + 1) := by rw [pow_succ]; ring
  have hlim : Tendsto (fun n : ℕ => φ * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul φ
  have hz : Tendsto (fun n => φ - zeroTerminalScalarRiccati n) atTop (𝓝 0) :=
    squeeze_zero (fun n => (zeroTerminalScalarRiccati_error_pos n).le) hb hlim
  simpa only [sub_sub_cancel, sub_zero] using hz.const_sub φ

/-- The ratio of successive positive errors tends to the exact asymptotic factor.
Math Workspace anchor: h-fdc44a00145f57db. -/
theorem zeroTerminalScalarRiccati_error_ratio_tendsto :
    Tendsto (fun n => (φ - zeroTerminalScalarRiccati (n + 1)) / (φ - zeroTerminalScalarRiccati n))
      atTop (𝓝 ((1 + φ)⁻¹ ^ 2)) := by
  have he (n : ℕ) : (φ - zeroTerminalScalarRiccati (n + 1)) / (φ - zeroTerminalScalarRiccati n) =
      1 / ((1 + φ) * (1 + zeroTerminalScalarRiccati n)) := by
    rw [zeroTerminalScalarRiccati_error]
    have hn := (zeroTerminalScalarRiccati_error_pos n).ne'
    rw [div_right_comm, div_self hn]
  simp only [he]
  have hd : Tendsto (fun n => (1 + φ) * (1 + zeroTerminalScalarRiccati n)) atTop (𝓝 ((1 + φ) * (1 + φ))) :=
    (zeroTerminalScalarRiccati_tendsto.const_add 1).const_mul (1 + φ)
  have hne : (1 + φ) * (1 + φ) ≠ 0 := (mul_pos (by linarith [Real.goldenRatio_pos])
    (by linarith [Real.goldenRatio_pos])).ne'
  rw [show ((1 + φ)⁻¹) ^ 2 = 1 / ((1 + φ) * (1 + φ)) by rw [one_div, mul_inv_rev, pow_two]]
  exact (tendsto_const_nhds (x := (1 : ℝ))).div hd hne

end

end MathLibrary.MathematicalControl
