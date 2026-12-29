import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Tactic.Ring

/-! # A single trapezoid and its signed error -/

open MeasureTheory Set intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

noncomputable section

/-- Math Workspace anchor: h-fc1a9e50517002e8
The secant is the affine line through the two sampled heights, in normalized coordinates. -/
def secant (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  AffineMap.lineMap (f a) (f b) ((x - a) / (b - a))

theorem secant_eq_weights (f : ℝ → ℝ) {a b : ℝ} (distinct : a ≠ b) (x : ℝ) :
    secant f a b x = (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := by
  rw [secant, AffineMap.lineMap_apply_ring]
  have width : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm distinct)
  field_simp
  ring

theorem secant_left (f : ℝ → ℝ) (a b : ℝ) : secant f a b a = f a := by
  simp [secant, AffineMap.lineMap_apply_ring]

theorem secant_right (f : ℝ → ℝ) {a b : ℝ} (distinct : a ≠ b) : secant f a b b = f b := by
  simp [secant, AffineMap.lineMap_apply_ring, sub_ne_zero.mpr (Ne.symm distinct)]

/-- Math Workspace anchor: h-fc1a9e50517002e8
The two endpoint samples determine an affine interpolant uniquely. -/
theorem secant_eq_affine_of_endpoints (f : ℝ → ℝ) {a b m q : ℝ} (distinct : a ≠ b)
    (left : m * a + q = f a) (right : m * b + q = f b) (x : ℝ) :
    secant f a b x = m * x + q := by
  rw [secant_eq_weights f distinct, ← left, ← right]
  have width : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm distinct)
  field_simp
  ring

private theorem integral_affine (m q a b : ℝ) :
    (∫ x in a..b, m * x + q) = (b - a) / 2 * ((m * a + q) + (m * b + q)) := by
  have linear : IntervalIntegrable (fun x : ℝ => m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have constant : IntervalIntegrable (fun _ : ℝ => q) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add linear constant, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Math Workspace anchor: h-fc1a9e50517002e8
The trapezoidal approximation integrates the secant exactly. -/
theorem integral_secant (f : ℝ → ℝ) {a b : ℝ} (distinct : a ≠ b) :
    (∫ x in a..b, secant f a b x) = trapezoidal_integral f 1 a b := by
  let m := (f b - f a) / (b - a)
  let q := f a - m * a
  have left : m * a + q = f a := by dsimp [q]; ring
  have right : m * b + q = f b := by
    have width : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm distinct)
    dsimp [m, q]
    field_simp
    ring
  simp_rw [secant_eq_affine_of_endpoints f distinct left right]
  rw [integral_affine, left, right, trapezoidal_integral_one]

theorem trapezoidal_affine_exact (m q a b : ℝ) :
    trapezoidal_integral (fun x => m * x + q) 1 a b = ∫ x in a..b, m * x + q := by
  rw [trapezoidal_integral_one, integral_affine]

/-- Math Workspace anchor: h-f5940e15f3c37678
The two interior derivatives are supplied with their continuous endpoint extensions. -/
structure C2OnInterval (f first second : ℝ → ℝ) (a b : ℝ) : Prop where
  continuous_f : ContinuousOn f (Icc a b)
  continuous_first : ContinuousOn first (Icc a b)
  continuous_second : ContinuousOn second (Icc a b)
  deriv_f : ∀ x ∈ Ioo a b, HasDerivAt f (first x) x
  deriv_first : ∀ x ∈ Ioo a b, HasDerivAt first (second x) x

/-- The nonnegative weight in the signed, single-panel error formula. -/
def trapezoidalKernel (a b x : ℝ) : ℝ := (x - a) * (b - x)

private def kernelSlope (a b x : ℝ) : ℝ := a + b - 2 * x

private theorem hasDerivAt_kernel (a b x : ℝ) :
    HasDerivAt (trapezoidalKernel a b) (kernelSlope a b x) x := by
  convert ((hasDerivAt_id x).sub_const a).mul
    ((hasDerivAt_const x b).sub (hasDerivAt_id x)) using 1
  simp only [kernelSlope, Pi.sub_apply, id_eq]
  ring

private theorem hasDerivAt_kernelSlope (a b x : ℝ) :
    HasDerivAt (kernelSlope a b) (-2) x := by
  convert (hasDerivAt_const x (a + b)).sub ((hasDerivAt_id x).const_mul 2) using 1
  norm_num

private theorem continuous_kernel (a b : ℝ) : Continuous (trapezoidalKernel a b) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_kernel a b x).continuousAt

private theorem continuous_kernelSlope (a b : ℝ) : Continuous (kernelSlope a b) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_kernelSlope a b x).continuousAt

/-- Math Workspace anchor: h-f5940e15f3c37678
The integral of the quadratic weight determines the error constant. -/
theorem integral_trapezoidalKernel (a b : ℝ) :
    (∫ x in a..b, trapezoidalKernel a b x) = (b - a) ^ 3 / 6 := by
  let primitive := fun x : ℝ => (b - a) * (x - a) ^ 2 / 2 - (x - a) ^ 3 / 3
  have derivative (x : ℝ) : HasDerivAt primitive (trapezoidalKernel a b x) x := by
    have shift := (hasDerivAt_id x).sub_const a
    convert (((shift.pow 2).const_mul (b - a)).div_const 2).sub ((shift.pow 3).div_const 3) using 1
    simp only [trapezoidalKernel, id_eq]
    norm_num
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => derivative x)
    ((continuous_kernel a b).intervalIntegrable _ _)]
  dsimp [primitive]
  ring

/-- Math Workspace anchor: h-f5940e15f3c37678
Two integrations by parts give the signed error, with the endpoint terms kept explicitly. -/
theorem single_panel_signed_error {f first second : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (smooth : C2OnInterval f first second a b) :
    trapezoidal_error f 1 a b = (1 / 2) * ∫ x in a..b, trapezoidalKernel a b x * second x := by
  have fContinuous : ContinuousOn f (uIcc a b) := by
    simpa [uIcc_of_le ordered.le] using smooth.continuous_f
  have firstContinuous : ContinuousOn first (uIcc a b) := by
    simpa [uIcc_of_le ordered.le] using smooth.continuous_first
  have secondContinuous : ContinuousOn second (uIcc a b) := by
    simpa [uIcc_of_le ordered.le] using smooth.continuous_second
  have firstParts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := trapezoidalKernel a b) (u' := kernelSlope a b) (v := first) (v' := second)
    (continuous_kernel a b).continuousOn firstContinuous (fun x _ => hasDerivAt_kernel a b x)
    (by simpa [min_eq_left ordered.le, max_eq_right ordered.le] using smooth.deriv_first)
    ((continuous_kernelSlope a b).intervalIntegrable a b) secondContinuous.intervalIntegrable
  have secondParts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := kernelSlope a b) (u' := fun _ => -2) (v := f) (v' := first)
    (continuous_kernelSlope a b).continuousOn fContinuous (fun x _ => hasDerivAt_kernelSlope a b x)
    (by simpa [min_eq_left ordered.le, max_eq_right ordered.le] using smooth.deriv_f)
    (continuous_const.intervalIntegrable a b) firstContinuous.intervalIntegrable
  rw [trapezoidal_error, trapezoidal_integral_one, firstParts, secondParts, intervalIntegral.integral_const_mul]
  simp only [trapezoidalKernel, kernelSlope, sub_self, mul_zero, zero_mul, zero_sub]
  ring

/-- When the extended second derivative is constant, there is no loss in the kernel computation. -/
theorem single_panel_constant_second_error {f first : ℝ → ℝ} {a b κ : ℝ} (ordered : a < b)
    (smooth : C2OnInterval f first (fun _ => κ) a b) :
    trapezoidal_error f 1 a b = κ * (b - a) ^ 3 / 12 := by
  rw [single_panel_signed_error ordered smooth, intervalIntegral.integral_mul_const, integral_trapezoidalKernel]
  ring

theorem single_panel_error_nonneg {f first second : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (smooth : C2OnInterval f first second a b) (curvature : ∀ x ∈ Icc a b, 0 ≤ second x) :
    0 ≤ trapezoidal_error f 1 a b := by
  rw [single_panel_signed_error ordered smooth]
  apply mul_nonneg (by norm_num)
  exact integral_nonneg ordered.le fun x hx =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) (curvature x hx)

theorem single_panel_error_nonpos {f first second : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (smooth : C2OnInterval f first second a b) (curvature : ∀ x ∈ Icc a b, second x ≤ 0) :
    trapezoidal_error f 1 a b ≤ 0 := by
  rw [single_panel_signed_error ordered smooth]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  have nonneg : 0 ≤ ∫ x in a..b, -(trapezoidalKernel a b x * second x) :=
    integral_nonneg ordered.le fun x hx => neg_nonneg.mpr <|
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) (curvature x hx)
  rw [intervalIntegral.integral_neg] at nonneg
  exact neg_nonneg.mp nonneg

end

end MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
