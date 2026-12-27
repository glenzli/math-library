import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.Analysis

open Filter Set MeasureTheory
open scoped Topology

/-- The flat then quadratic substitution in Exercise 39.1. -/
noncomputable def flatThenSquare (x : ℝ) : ℝ := if x ≤ 1 then 0 else (x - 1) ^ 2

/-- Math Workspace anchor: h-8aadf4cef86ad8d5
-/
theorem sqrt_flatThenSquare (x : ℝ) : Real.sqrt (flatThenSquare x) = max 0 (x - 1) := by
  by_cases hx : x ≤ 1
  · rw [flatThenSquare, if_pos hx, Real.sqrt_zero, max_eq_left (sub_nonpos.mpr hx)]
  · have hp : 0 ≤ x - 1 := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hx))
    rw [flatThenSquare, if_neg hx, Real.sqrt_sq_eq_abs, abs_of_nonneg hp, max_eq_right hp]

private theorem hasDerivAt_flatThenSquare_left {x : ℝ} (hx : x < 1) :
    HasDerivAt flatThenSquare 0 x := by
  have hEq : flatThenSquare =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact if_pos (le_of_lt hy)
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq

private theorem hasDerivAt_flatThenSquare_right {x : ℝ} (hx : 1 < x) :
    HasDerivAt flatThenSquare (2 * (x - 1)) x := by
  have hEq : flatThenSquare =ᶠ[𝓝 x] fun y : ℝ => (y - 1) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact if_neg (not_le_of_gt hy)
  have hLin : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hSquare := hLin.pow 2
  have hD := hSquare.congr_of_eventuallyEq hEq
  convert hD using 1
  simp

/-- The square-root composition has derivative zero on the flat part and
derivative one on the strictly increasing part. -/
theorem hasDerivAt_sqrt_flatThenSquare {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (Real.sqrt ∘ flatThenSquare) (if x < 1 then 0 else 1) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos h]
    have hEq : Real.sqrt ∘ flatThenSquare =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy
      change Real.sqrt (flatThenSquare y) = 0
      rw [sqrt_flatThenSquare, max_eq_left (sub_nonpos.mpr (le_of_lt hy))]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [if_neg (not_lt_of_ge h.le)]
    have hEq : Real.sqrt ∘ flatThenSquare =ᶠ[𝓝 x] fun y : ℝ => y - 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
      change Real.sqrt (flatThenSquare y) = y - 1
      rw [sqrt_flatThenSquare, max_eq_right (sub_nonneg.mpr (le_of_lt hy))]
    have hLin : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    exact hLin.congr_of_eventuallyEq hEq

/-- The chain rule product vanishes on the flat part and agrees with the
actual derivative off the breakpoint.

Math Workspace anchor: h-8aadf4cef86ad8d5
-/
theorem deriv_sqrt_flatThenSquare_chain {x : ℝ} (hx : x ≠ 1) :
    deriv (Real.sqrt ∘ flatThenSquare) x = deriv Real.sqrt (flatThenSquare x) * deriv flatThenSquare x := by
  rw [(hasDerivAt_sqrt_flatThenSquare hx).deriv]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos h, (hasDerivAt_flatThenSquare_left h).deriv, mul_zero]
  · rw [if_neg (not_lt_of_ge h.le), (hasDerivAt_flatThenSquare_right h).deriv]
    have hp : 0 < x - 1 := sub_pos.mpr h
    have hPos : 0 < flatThenSquare x := by
      rw [flatThenSquare, if_neg (not_le_of_gt h)]
      exact pow_pos hp _
    rw [(Real.hasDerivAt_sqrt hPos.ne').deriv, sqrt_flatThenSquare, max_eq_right hp.le]
    field_simp [hp.ne']

/-- Math Workspace anchor: h-8aadf4cef86ad8d5
-/
theorem ae_hasDerivAt_sqrt_flatThenSquare :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 2),
      HasDerivAt (Real.sqrt ∘ flatThenSquare) (if x < 1 then 0 else 1) x := by
  have hPoint : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff]
  exact (ae_restrict_of_ae hPoint).mono fun _ hx => hasDerivAt_sqrt_flatThenSquare hx

end MathLibrary.Analysis
