import MathLibrary.MathematicalHomogenization.TwoLayerConduction
import Mathlib.Order.Interval.Set.Defs

/-! # The finite rod that starts halfway through the first material -/

set_option autoImplicit false

open Set

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- The conductivity at phase `1/6` on the rod `[0, 7/6]`.
The shifted argument lies in two adjacent cells on this rod. -/
def offsetRodConductivity (x : ℝ) : ℝ :=
  let shifted := x + 1 / 6
  let phase := if shifted < 1 then shifted else shifted - 1
  if phase < 1 / 3 then 2 else 6

/-- The temperature with boundary values zero and one on the offset rod. -/
def offsetRodTemperature (x : ℝ) : ℝ :=
  if x ≤ 1 / 6 then (18 / 13) * x
  else if x ≤ 5 / 6 then 3 / 13 + (6 / 13) * (x - 1 / 6)
  else 7 / 13 + (18 / 13) * (x - 5 / 6)

/-- Exercise 1.1. The shifted phases, complete temperature profile, constant
flux, and effective conductance of the finite interval.
Math Workspace anchor: h-15802d3a820cd91f -/
theorem offset_rod_readouts :
    let R : ℝ := (1 / 6) / 2 + (2 / 3) / 6 + (1 / 3) / 2
    let q : ℝ := -1 / R
    let K : ℝ := (7 / 6) / R
    let H := layerHarmonic 2 6 (1 / 3)
    (∀ x ∈ Ioo (0 : ℝ) (1 / 6), offsetRodConductivity x = 2 ∧
      -(offsetRodConductivity x * (18 / 13)) = q) ∧
    (∀ x ∈ Ioo (1 / 6 : ℝ) (5 / 6), offsetRodConductivity x = 6 ∧
      -(offsetRodConductivity x * (6 / 13)) = q) ∧
    (∀ x ∈ Ioo (5 / 6 : ℝ) (7 / 6), offsetRodConductivity x = 2 ∧
      -(offsetRodConductivity x * (18 / 13)) = q) ∧
    (∀ x ∈ Icc (0 : ℝ) (1 / 6), offsetRodTemperature x = (18 / 13) * x) ∧
    (∀ x ∈ Icc (1 / 6 : ℝ) (5 / 6),
      offsetRodTemperature x = 3 / 13 + (6 / 13) * (x - 1 / 6)) ∧
    (∀ x ∈ Icc (5 / 6 : ℝ) (7 / 6),
      offsetRodTemperature x = 7 / 13 + (18 / 13) * (x - 5 / 6)) ∧
    offsetRodTemperature 0 = 0 ∧ offsetRodTemperature (1 / 6) = 3 / 13 ∧
    offsetRodTemperature (5 / 6) = 7 / 13 ∧ offsetRodTemperature (7 / 6) = 1 ∧
    R = 13 / 36 ∧ q = -36 / 13 ∧ K = 42 / 13 ∧ H = 18 / 5 ∧ K < H := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hcell : x + 1 / 6 < 1 := by linarith [hx.2]
    have hphase : x + 1 / 6 < 1 / 3 := by linarith [hx.2]
    norm_num [offsetRodConductivity, hcell, hphase]
  · intro x hx
    have hcell : x + 1 / 6 < 1 := by linarith [hx.2]
    have hphase : ¬ x + 1 / 6 < 1 / 3 := by linarith [hx.1]
    norm_num [offsetRodConductivity, hcell, hphase]
  · intro x hx
    have hcell : ¬ x + 1 / 6 < 1 := by linarith [hx.1]
    have hphase : x + 1 / 6 - 1 < 1 / 3 := by linarith [hx.2]
    norm_num [offsetRodConductivity, hcell, hphase]
  · intro x hx
    rw [offsetRodTemperature, if_pos hx.2]
  · intro x hx
    rcases hx.1.eq_or_lt with heq | hlt
    · subst x
      norm_num [offsetRodTemperature]
    · rw [offsetRodTemperature, if_neg (not_le.mpr hlt), if_pos hx.2]
  · intro x hx
    have hfirst : ¬ x ≤ 1 / 6 := by linarith [hx.1]
    rcases hx.1.eq_or_lt with heq | hlt
    · subst x
      norm_num [offsetRodTemperature]
    · rw [offsetRodTemperature, if_neg hfirst, if_neg (not_le.mpr hlt)]
  · norm_num [offsetRodTemperature, layerHarmonic]

end

end MathLibrary.MathematicalHomogenization
