import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases

namespace MathLibrary.ClassicalNumberTheory

/-- The actual Gaussian integer norm is the sum of its integer-coordinate squares.
Math Workspace anchor: h-44227c3cad9b29bd -/
theorem gaussian_coordinate_norm (z : GaussianInt) : z.norm=z.re^2+z.im^2 := by
  rw [Zsqrtd.norm_def]
  ring

/-- The defining square root of minus one and the actual Gaussian ring's
zero-divisor property, using the fixed Mathlib structure.
Math Workspace anchor: h-44227c3cad9b29bd -/
theorem gaussian_ring_properties :
    (⟨0,1⟩:GaussianInt)^2= -1 ∧
    ∀ a b : GaussianInt, a*b=0 → a=0 ∨ b=0 := by
  constructor
  · apply Zsqrtd.ext <;> norm_num [pow_two]
  · exact fun a b h => mul_eq_zero.mp h

/-- Exactly the four possible coordinate pairs have norm one.
Math Workspace anchor: h-44227c3cad9b29bd -/
theorem gaussian_norm_one_four (z : GaussianInt) :
    z.norm=1 ↔ z=⟨1,0⟩ ∨ z=⟨-1,0⟩ ∨ z=⟨0,1⟩ ∨ z=⟨0,-1⟩ := by
  rcases z with ⟨a,b⟩
  constructor
  · intro h
    rw [gaussian_coordinate_norm] at h
    change a^2+b^2=1 at h
    have ha : |a|≤1 := (sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ)≤1)).mp (by rw [sq_abs]; nlinarith [sq_nonneg b])
    have hb : |b|≤1 := (sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ)≤1)).mp (by rw [sq_abs]; nlinarith [sq_nonneg a])
    obtain ⟨ha1,ha2⟩ := abs_le.mp ha
    obtain ⟨hb1,hb2⟩ := abs_le.mp hb
    interval_cases a <;> interval_cases b <;> norm_num at h <;> decide
  · rintro (h | h | h | h) <;> rw [h,gaussian_coordinate_norm] <;> norm_num

/-- Actual unit status is exactly the four elements, and each has the
complex-conjugate inverse, by the standard norm-conjugation identity.
Math Workspace anchor: h-44227c3cad9b29bd -/
theorem gaussian_unit_four (z : GaussianInt) :
    (IsUnit z ↔ z=(⟨1,0⟩:GaussianInt) ∨ z=⟨-1,0⟩ ∨ z=⟨0,1⟩ ∨ z=⟨0,-1⟩) ∧
    (IsUnit z → z*star z=1) := by
  have hu := Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) z
  refine ⟨hu.symm.trans (gaussian_norm_one_four z),?_⟩
  intro hz
  have hn := hu.mpr hz
  have hc := Zsqrtd.norm_eq_mul_conj z
  rw [hn] at hc
  simpa using hc.symm

end MathLibrary.ClassicalNumberTheory
