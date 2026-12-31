import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pure normal and tangential responses of two cubic layers -/

set_option autoImplicit false

namespace MathLibrary.MathematicalHomogenization

/-- Energy of equal-volume layers of coefficients one and four, given the
length of the gradient in each layer. -/
noncomputable def cubicLayerEnergy (r₁ r₂ : ℝ) : ℝ := (r₁ ^ 3 + 4 * r₂ ^ 3) / 6

private theorem cubic_strict_support {u : ℝ} (v : ℝ) (hu : 0 < u) :
    3 * u ^ 2 * (v - u) ≤ |v| ^ 3 - u ^ 3 ∧
    (3 * u ^ 2 * (v - u) = |v| ^ 3 - u ^ 3 ↔ v = u) := by
  have hFactor : |v| ^ 3 - u ^ 3 - 3 * u ^ 2 * (v - u) =
      (|v| - u) ^ 2 * (|v| + 2 * u) + 3 * u ^ 2 * (|v| - v) := by ring
  have hPositive : 0 < |v| + 2 * u := by positivity
  have hCoeff : 0 < 3 * u ^ 2 := by positivity
  have hFirst : 0 ≤ (|v| - u) ^ 2 * (|v| + 2 * u) :=
    mul_nonneg (sq_nonneg _) hPositive.le
  have hSecond : 0 ≤ 3 * u ^ 2 * (|v| - v) :=
    mul_nonneg hCoeff.le (sub_nonneg.mpr (le_abs_self v))
  refine ⟨?_, ?_⟩
  · apply sub_nonneg.mp
    rw [hFactor]
    exact add_nonneg hFirst hSecond
  · constructor
    · intro hEq
      have hSum : (|v| - u) ^ 2 * (|v| + 2 * u) + 3 * u ^ 2 * (|v| - v) = 0 := by
        rw [← hFactor, hEq, sub_self]
      have hZeroFirst : (|v| - u) ^ 2 * (|v| + 2 * u) = 0 := by linarith
      have hZeroSecond : 3 * u ^ 2 * (|v| - v) = 0 := by linarith
      have hAbs : |v| = u := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp hZeroFirst).resolve_right hPositive.ne'))
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hZeroSecond).resolve_left hCoeff.ne')).symm.trans hAbs
    · rintro rfl
      simp [abs_of_pos hu]

/-- Exercise 20.1. The parallel coefficient is `5/2`. For unit mean
normal gradient the unique minimizer is `(4/3, 2/3)`, with normal coefficient
and common flux `16/9`. The tangential assertion uses the actual squared
length of each candidate gradient.
Math Workspace anchor: h-a2a13416e830c0b2 -/
theorem cubic_layer_pure_direction_response :
    (∀ s : ℝ, 0 ≤ s → 3 * cubicLayerEnergy s s = (5 / 2) * s ^ 3 ∧
      ∀ x y r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ^ 2 = x ^ 2 + s ^ 2 →
        r₂ ^ 2 = y ^ 2 + s ^ 2 → cubicLayerEnergy s s ≤ cubicLayerEnergy r₁ r₂) ∧
    ((4 / 3 : ℝ) + 2 / 3) / 2 = 1 ∧
    cubicLayerEnergy (4 / 3) (2 / 3) = 16 / 27 ∧
    3 * cubicLayerEnergy (4 / 3) (2 / 3) = 16 / 9 ∧
    |(4 / 3 : ℝ)| * (4 / 3) = 16 / 9 ∧ 4 * |(2 / 3 : ℝ)| * (2 / 3) = 16 / 9 ∧
    (∀ x y : ℝ, (x + y) / 2 = 1 →
      cubicLayerEnergy (4 / 3) (2 / 3) ≤ cubicLayerEnergy |x| |y| ∧
      (cubicLayerEnergy |x| |y| = cubicLayerEnergy (4 / 3) (2 / 3) ↔ x = 4 / 3 ∧ y = 2 / 3)) := by
  refine ⟨?_, by norm_num, by norm_num [cubicLayerEnergy], by norm_num [cubicLayerEnergy],
    by norm_num, by norm_num, ?_⟩
  · intro s hs
    refine ⟨by unfold cubicLayerEnergy; ring, ?_⟩
    intro x y r₁ r₂ hr₁ hr₂ hlen₁ hlen₂
    have hs₁ : s ≤ r₁ := (sq_le_sq₀ hs hr₁).mp (by linarith [sq_nonneg x])
    have hs₂ : s ≤ r₂ := (sq_le_sq₀ hs hr₂).mp (by linarith [sq_nonneg y])
    unfold cubicLayerEnergy
    exact (div_le_div_iff_of_pos_right (by norm_num)).mpr
      (add_le_add (pow_le_pow_left₀ hs hs₁ 3)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs₂ 3) (by norm_num)))
  · intro x y hmean
    obtain ⟨hFirst, hFirstEq⟩ := cubic_strict_support (u := 4 / 3) x (by norm_num)
    obtain ⟨hSecond, hSecondEq⟩ := cubic_strict_support (u := 2 / 3) y (by norm_num)
    refine ⟨?_, ?_⟩
    · norm_num [cubicLayerEnergy] at hFirst hSecond ⊢
      linarith
    · constructor
      · intro hEnergy
        have hExact₁ : 3 * (4 / 3 : ℝ) ^ 2 * (x - 4 / 3) = |x| ^ 3 - (4 / 3) ^ 3 := by
          norm_num [cubicLayerEnergy] at hEnergy hSecond ⊢
          linarith
        have hExact₂ : 3 * (2 / 3 : ℝ) ^ 2 * (y - 2 / 3) = |y| ^ 3 - (2 / 3) ^ 3 := by
          norm_num [cubicLayerEnergy] at hEnergy hFirst ⊢
          linarith
        exact ⟨hFirstEq.mp hExact₁, hSecondEq.mp hExact₂⟩
      · rintro ⟨rfl, rfl⟩
        norm_num

end MathLibrary.MathematicalHomogenization
