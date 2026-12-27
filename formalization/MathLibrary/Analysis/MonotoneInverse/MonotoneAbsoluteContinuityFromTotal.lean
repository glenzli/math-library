import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped Interval

/-- A monotone function is absolutely continuous when the integral of its
actual derivative accounts for the total increment. -/
theorem absolutelyContinuousOnInterval_iff_integral_deriv_eq_sub_of_monotoneOn
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b ↔ (∫ x in a..b, deriv f x) = f b - f a := by
  constructor
  · exact AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
  · intro hTotal
    have hInt : IntervalIntegrable (deriv f) volume a b :=
      (show MonotoneOn f (uIcc a b) from uIcc_of_le hab ▸ hf).intervalIntegrable_deriv
    let F : ℝ → ℝ := fun x => ∫ t in a..x, deriv f t
    have hF : AbsolutelyContinuousOnInterval F a b :=
      hInt.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hPrimitive : ∀ x ∈ Icc a b, F x = f x - f a := by
      intro x hx
      have hAx : MonotoneOn f (uIcc a x) := by
        rw [uIcc_of_le hx.1]
        exact hf.mono fun _ hy => ⟨hy.1, hy.2.trans hx.2⟩
      have hXb : MonotoneOn f (uIcc x b) := by
        rw [uIcc_of_le hx.2]
        exact hf.mono fun _ hy => ⟨hx.1.trans hy.1, hy.2⟩
      have hFAx : 0 ≤ f x - f a := sub_nonneg.mpr (hf ⟨le_rfl, hab⟩ hx hx.1)
      have hFXb : 0 ≤ f b - f x := sub_nonneg.mpr (hf hx ⟨hab, le_rfl⟩ hx.2)
      have hUpperAx := hAx.intervalIntegral_deriv_mem_uIcc
      have hUpperXb := hXb.intervalIntegral_deriv_mem_uIcc
      rw [uIcc_of_le hFAx] at hUpperAx
      rw [uIcc_of_le hFXb] at hUpperXb
      have hSum := intervalIntegral.integral_add_adjacent_intervals
        hAx.intervalIntegrable_deriv hXb.intervalIntegrable_deriv
      change (∫ t in a..x, deriv f t) = f x - f a
      linarith [hUpperAx.2, hUpperXb.2]
    rw [absolutelyContinuousOnInterval_iff] at hF ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδF⟩ := hF ε hε
    refine ⟨δ, hδ, fun S hS hShort => ?_⟩
    have hLengths :
        (∑ i ∈ Finset.range S.1, dist (F (S.2 i).1) (F (S.2 i).2)) =
          ∑ i ∈ Finset.range S.1, dist (f (S.2 i).1) (f (S.2 i).2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hx := (hS.1 i hi).1
      have hy := (hS.1 i hi).2
      rw [uIcc_of_le hab] at hx hy
      rw [hPrimitive _ hx, hPrimitive _ hy, dist_sub_right]
    rw [← hLengths]
    exact hδF S hS hShort

end MathLibrary.Analysis
