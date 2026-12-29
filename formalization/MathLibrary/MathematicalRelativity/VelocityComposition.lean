import MathLibrary.MathematicalRelativity.Rapidity
import Mathlib.Tactic.FieldSimp

/-! # Composition and relative reading for collinear velocity matrices -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

private theorem velocity_fraction_denominator_pos {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    0 < 1 + x * y := by
  have hproduct : |x * y| < 1 := by
    rw [abs_mul]
    calc
      |x| * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hy
  linarith [(abs_lt.mp hproduct).1]

private theorem tanh_add_fraction (x y : ℝ) :
    Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  have hd := velocity_fraction_denominator_pos (Real.abs_tanh_lt_one x) (Real.abs_tanh_lt_one y)
  apply (eq_div_iff hd.ne').2
  rw [Real.tanh_eq_sinh_div_cosh (x + y), Real.tanh_eq_sinh_div_cosh x, Real.tanh_eq_sinh_div_cosh y]
  have hc (t : ℝ) : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hc]
  rw [Real.cosh_add, Real.sinh_add]
  ring

/-- Within the admissible open interval the velocity parameter is determined by the matrix.
Math Workspace anchor: h-529553ccf52fc0f3 -/
theorem velocityMatrix_injOn : InjOn velocityMatrix (Ioo (-1) 1) := by
  intro β₁ h₁ β₂ h₂ h
  rw [velocityMatrix_eq_boost_neg_artanh (abs_lt.mpr h₁),
    velocityMatrix_eq_boost_neg_artanh (abs_lt.mpr h₂)] at h
  have hrap : Real.artanh β₁ = Real.artanh β₂ := neg_inj.mp (boostMatrix_injective h)
  simpa only [Real.tanh_artanh h₁, Real.tanh_artanh h₂] using congrArg Real.tanh hrap

/-- In order of application, the two velocity matrices compose by the fractional formula.
Math Workspace anchor: h-529553ccf52fc0f3 -/
theorem collinear_velocity_composition {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    let β := (β₁ + β₂) / (1 + β₁ * β₂)
    0 < 1 + β₁ * β₂ ∧ |β| < 1 ∧
    velocityMatrix β₂ * velocityMatrix β₁ = velocityMatrix β ∧
    Real.artanh β = Real.artanh β₁ + Real.artanh β₂ := by
  intro β
  have hEq : β = Real.tanh (Real.artanh β₁ + Real.artanh β₂) := by
    rw [tanh_add_fraction, Real.tanh_artanh (abs_lt.mp h₁), Real.tanh_artanh (abs_lt.mp h₂)]
  have hβ : |β| < 1 := hEq.symm ▸ Real.abs_tanh_lt_one _
  have hη : Real.artanh β = Real.artanh β₁ + Real.artanh β₂ := by
    rw [hEq, Real.artanh_tanh]
  refine ⟨velocity_fraction_denominator_pos h₁ h₂, hβ, ?_, hη⟩
  rw [velocityMatrix_eq_boost_neg_artanh h₂, velocityMatrix_eq_boost_neg_artanh h₁,
    velocityMatrix_eq_boost_neg_artanh hβ, boostMatrix_mul, hη]
  congr 1
  ring

/-- Restoring units in the fractional velocity formula gives the stated law for speeds.
Math Workspace anchor: h-529553ccf52fc0f3 -/
theorem collinear_speed_composition {c : ℝ} (hc : 0 < c) (β₁ β₂ : ℝ) :
    let v₁ := c * β₁
    let v₂ := c * β₂
    c * ((β₁ + β₂) / (1 + β₁ * β₂)) = (v₁ + v₂) / (1 + v₁ * v₂ / c ^ 2) := by
  intro v₁ v₂
  have hprod : v₁ * v₂ / c ^ 2 = β₁ * β₂ := by
    apply (div_eq_iff (pow_ne_zero 2 hc.ne')).2
    dsimp [v₁, v₂]
    ring
  rw [hprod]
  change c * ((β₁ + β₂) / (1 + β₁ * β₂)) = (c * β₁ + c * β₂) / (1 + β₁ * β₂)
  rw [← mul_div_assoc, mul_add]

/-- The relative speed comes from subtracting rapidities, with the matrix order checked.
Math Workspace anchor: h-26b1c4cfdda88f53 -/
theorem intermediate_frame_reading {c : ℝ} (hc : 0 < c) :
    let η := Real.artanh (5 / 13) - Real.artanh (3 / 5)
    let β := Real.tanh η
    Real.artanh (3 / 5) = Real.log 2 ∧
    Real.artanh (5 / 13) = Real.log (3 / 2) ∧
    η = Real.log (3 / 4) ∧ β = -(7 / 25) ∧
    velocityMatrix β * velocityMatrix (3 / 5) = velocityMatrix (5 / 13) ∧
    c * β = -(7 / 25) * c ∧
    (5 / 13 : ℝ) * c - (3 / 5 : ℝ) * c = -(14 / 65) * c ∧
    c * β < (5 / 13 : ℝ) * c - (3 / 5 : ℝ) * c ∧
    (5 / 13 : ℝ) * c - (3 / 5 : ℝ) * c < 0 := by
  intro η β
  have h₁ : Real.artanh (3 / 5) = Real.log 2 := by
    rw [Real.artanh, show (1 + (3 / 5 : ℝ)) / (1 - (3 / 5 : ℝ)) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h₂ : Real.artanh (5 / 13) = Real.log (3 / 2) := by
    rw [Real.artanh, show (1 + (5 / 13 : ℝ)) / (1 - (5 / 13 : ℝ)) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hη : η = Real.log (3 / 4) := by
    change Real.artanh (5 / 13) - Real.artanh (3 / 5) = _
    rw [h₂, h₁, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hb : β = -(7 / 25) := by
    change Real.tanh η = _
    rw [hη, Real.tanh_eq, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hβ : |β| < 1 := Real.abs_tanh_lt_one _
  have hrel : Real.artanh β = η := Real.artanh_tanh η
  refine ⟨h₁, h₂, hη, hb, ?_, ?_, by ring, ?_, ?_⟩
  · rw [velocityMatrix_eq_boost_neg_artanh hβ, velocityMatrix_eq_boost_neg_artanh (by norm_num),
      velocityMatrix_eq_boost_neg_artanh (by norm_num), boostMatrix_mul, hrel]
    congr 1
    dsimp [η]
    ring
  · rw [hb, mul_comm]
  · rw [hb]
    linarith
  · linarith

end

end MathLibrary.MathematicalRelativity
