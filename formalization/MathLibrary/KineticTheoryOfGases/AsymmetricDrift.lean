import MathLibrary.KineticTheoryOfGases.TwoStateDiffusion

namespace MathLibrary.KineticTheoryOfGases.AsymmetricDrift

open TwoStateDiffusion

noncomputable section

/-- Math Workspace anchor: h-ed2105bf3678cfcd
The balance of the two probability currents uniquely determines the stationary weights. -/
theorem detailed_balance_iff_weights {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ × ℝ) :
    (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1 ∧ p.1 * a = p.2 * b) ↔ p = stationaryWeights a b := by
  rw [← stationary_iff ha hb p]
  constructor
  · rintro ⟨h₁, h₂, hsum, hbal⟩
    refine ⟨h₁, h₂, hsum, fun f => ?_⟩
    simp only [weightedInner, generator, mul_one]
    linear_combination (f.2 - f.1) * hbal
  · rintro ⟨h₁, h₂, hsum, hstat⟩
    refine ⟨h₁, h₂, hsum, ?_⟩
    have h := hstat (1, 0)
    norm_num [weightedInner, generator] at h
    linear_combination -h

/-- Stationary mean of the two velocities `c` and `-c`. -/
def meanVelocity (a b c : ℝ) : ℝ := weightedInner (stationaryWeights a b) (1, 1) (c, -c)

/-- The centered velocity in each state. -/
def centeredVelocity (a b c : ℝ) : ℝ × ℝ :=
  (c - meanVelocity a b c, -c - meanVelocity a b c)

/-- The cell coefficient for the velocities `c` and `-c`. The centered velocities decay
at the unique nonzero rate `a + b`. -/
def diffusionCoefficient (a b c : ℝ) : ℝ :=
  let w := centeredVelocity a b c
  weightedInner (stationaryWeights a b) w (w.1 / (a + b), w.2 / (a + b))

/-- Math Workspace anchor: h-ed2105bf3678cfcd
The mean velocity is the speed times the imbalance of stationary occupation weights. -/
theorem meanVelocity_formula (a b c : ℝ) : meanVelocity a b c = c * (b - a) / (a + b) := by
  simp only [meanVelocity, weightedInner, stationaryWeights, mul_one]
  ring

private theorem centeredVelocity_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    centeredVelocity a b c = (2 * c / (a + b) * a, 2 * c / (a + b) * (-b)) := by
  have hs := (add_pos ha hb).ne'
  apply Prod.ext
  · simp only [centeredVelocity, meanVelocity_formula]
    field_simp [hs]
    ring
  · simp only [centeredVelocity, meanVelocity_formula]
    field_simp [hs]
    ring

/-- Math Workspace anchor: h-ed2105bf3678cfcd
The centered velocity rescales the two-state eigendirection of Exercise 8.1, so the
cell diffusion coefficient rescales quadratically. -/
theorem diffusionCoefficient_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    diffusionCoefficient a b c = 4 * c ^ 2 * a * b / (a + b) ^ 3 := by
  have hs := (add_pos ha hb).ne'
  calc
    diffusionCoefficient a b c = (2 * c / (a + b)) ^ 2 *
        weightedInner (stationaryWeights a b) (a, -b) (cellSolution a b) := by
      rw [diffusionCoefficient, centeredVelocity_eq ha hb]
      simp only [weightedInner, cellSolution]
      ring
    _ = _ := by
      rw [(velocity_moments ha hb).2.2.2]
      field_simp [hs]
      ring

/-- Math Workspace anchor: h-ed2105bf3678cfcd
The drift is negative exactly when the positive state has the larger departure rate. -/
theorem meanVelocity_neg_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    meanVelocity a b c < 0 ↔ b < a := by
  rw [meanVelocity_formula, div_lt_iff₀ (add_pos ha hb), zero_mul]
  simpa only [mul_zero, sub_neg] using
    (mul_lt_mul_iff_of_pos_left hc : c * (b - a) < c * 0 ↔ b - a < 0)

/-- Math Workspace anchor: h-ed2105bf3678cfcd
The specified rates give the exact weights, drift, diffusion coefficient, and variance `2D`. -/
theorem exercise_16_1 :
    stationaryWeights 4 1 = (1 / 5, 4 / 5) ∧
    meanVelocity 4 1 3 = -9 / 5 ∧
    diffusionCoefficient 4 1 3 = 144 / 125 ∧
    2 * diffusionCoefficient 4 1 3 = 288 / 125 := by
  have hD := diffusionCoefficient_formula (a := 4) (b := 1) (by norm_num) (by norm_num) 3
  norm_num [stationaryWeights, meanVelocity_formula, hD]

end

end MathLibrary.KineticTheoryOfGases.AsymmetricDrift
