import MathLibrary.KineticTheoryOfGases.DoobHalfSpeed

namespace MathLibrary.KineticTheoryOfGases.DoobZeroDrift

open AsymmetricDrift DoobHalfSpeed

noncomputable section

/-- The real-valued branch of the speed rate function for `|w| ≤ c` in (16.3). -/
def supportedRate (a b c w : ℝ) : ℝ :=
  (a + b) / 2 + (a - b) * w / (2 * c) - Real.sqrt (a * b) * Real.sqrt (1 - (w / c) ^ 2)

/-- Math Workspace anchor: h-3845c01722b4ea09
The transformed stationary drift vanishes at exactly one tilt. -/
theorem zeroDriftTilt_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℝ) :
    let q := c * k - (a - b) / 2
    meanVelocity (rates a b q).1 (rates a b q).2 c = 0 ↔ k = (a - b) / (2 * c) := by
  let q := c * k - (a - b) / 2
  change meanVelocity (rates a b q).1 (rates a b q).2 c = 0 ↔ _
  have hr : radial a b q ≠ 0 :=
    (Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg q) (mul_pos ha hb))).ne'
  rw [meanVelocity_rates ha hb, div_eq_iff hr, zero_mul, mul_eq_zero, or_iff_right hc.ne']
  change c * k - (a - b) / 2 = 0 ↔ _
  rw [sub_eq_zero, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
    eq_div_iff (mul_ne_zero (by norm_num) hc.ne')]
  rw [show c * k * 2 = k * (2 * c) by ring]

/-- Math Workspace anchor: h-3845c01722b4ea09
The unique zero-drift tilt gives the identical departure rates `√(a*b)`. -/
theorem exercise_17_2_rates {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let q := c * ((a - b) / (2 * c)) - (a - b) / 2
    rates a b q = (Real.sqrt (a * b), Real.sqrt (a * b)) ∧
      meanVelocity (rates a b q).1 (rates a b q).2 c = 0 := by
  have hq : c * ((a - b) / (2 * c)) - (a - b) / 2 = 0 := by
    field_simp [hc.ne']
    simp
  dsimp only
  refine ⟨?_, (zeroDriftTilt_iff ha hb hc _).mpr rfl⟩
  simp [hq, rates, radial]

/-- Math Workspace anchor: h-3845c01722b4ea09
The rate function at zero is half the squared difference of the square roots of the rates. -/
theorem zeroSpeedCost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    supportedRate a b c 0 = (a + b) / 2 - Real.sqrt (a * b) ∧
    supportedRate a b c 0 = (Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by
  have hcost : supportedRate a b c 0 = (a + b) / 2 - Real.sqrt (a * b) := by
    simp [supportedRate]
  refine ⟨hcost, ?_⟩
  rw [hcost, Real.sqrt_mul ha.le]
  nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

/-- Math Workspace anchor: h-3845c01722b4ea09
Unequal positive jump rates give a strictly positive zero-speed cost. -/
theorem zeroSpeedCost_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (c : ℝ) :
    0 < supportedRate a b c 0 := by
  have hroots : Real.sqrt a ≠ Real.sqrt b := fun h => hne ((Real.sqrt_inj ha.le hb.le).mp h)
  rw [(zeroSpeedCost ha hb c).2]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hroots)) (by norm_num)

end

end MathLibrary.KineticTheoryOfGases.DoobZeroDrift
