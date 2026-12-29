import MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal.Composite
import Mathlib.MeasureTheory.Integral.Prod

/-! # Dyadic trapezoidal differences and the initial two-dimensional Smolyak levels -/

open Finset MeasureTheory Set intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The unit-interval composite trapezoid at dyadic level ℓ. -/
def dyadicTrapezoid (ℓ : ℕ) (f : ℝ → ℝ) : ℝ :=
  trapezoidal_integral f (2 ^ ℓ) 0 1

/-- Level zero is the two-endpoint rule, and every positive level is a difference. -/
def dyadicDifference (ℓ : ℕ) (f : ℝ → ℝ) : ℝ :=
  match ℓ with
  | 0 => dyadicTrapezoid 0 f
  | n + 1 => dyadicTrapezoid (n + 1) f - dyadicTrapezoid n f

private theorem dyadicTrapezoid_scale (ℓ : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    dyadicTrapezoid ℓ (fun x => c * f x) = c * dyadicTrapezoid ℓ f := by
  simp only [dyadicTrapezoid, trapezoidal_integral, ← Finset.mul_sum]
  ring

private theorem dyadicDifference_scale (ℓ : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    dyadicDifference ℓ (fun x => c * f x) = c * dyadicDifference ℓ f := by
  cases ℓ with
  | zero => exact dyadicTrapezoid_scale 0 c f
  | succ n =>
    simp only [dyadicDifference, dyadicTrapezoid_scale, mul_sub]

/-- The source's two directional differences, applied to actual univariate slices. -/
def tensorDifference (i j : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  dyadicDifference i (fun x => dyadicDifference j (f x))

/-- The two-dimensional Smolyak rule sums exactly the levels with i+j≤L. -/
def twoDimensionalRule (L : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ range (L + 1), ∑ j ∈ range (L + 1 - i), tensorDifference i j f

/-- Math Workspace anchor: h-c3a9b974ee8a0080
A product of one-dimensional inputs factors after both directional differences. -/
theorem tensorDifference_separable (i j : ℕ) (f g : ℝ → ℝ) :
    tensorDifference i j (fun x y => f x * g y) = dyadicDifference i f * dyadicDifference j g := by
  unfold tensorDifference
  simp_rw [dyadicDifference_scale j]
  have commute : (fun x => f x * dyadicDifference j g) = fun x => dyadicDifference j g * f x :=
    funext (fun x => mul_comm _ _)
  rw [commute, dyadicDifference_scale, mul_comm (dyadicDifference j g)]

private theorem square_integral : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
  rw [integral_pow]
  norm_num

private theorem square_jet : Trapezoidal.C2OnInterval (fun x => x ^ 2)
    (fun x => 2 * x) (fun _ => 2) 0 1 where
  continuous_f := (continuous_id.pow 2).continuousOn
  continuous_first := (continuous_const.mul continuous_id).continuousOn
  continuous_second := continuousOn_const
  deriv_f := fun x _ => by simpa using (hasDerivAt_id x).pow 2
  deriv_first := fun x _ => by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)

/-- Math Workspace anchor: h-41da4d771c4660b1
Exercise 17.1 evaluates the actual dyadic trapezoid on x² at every level. -/
theorem dyadic_square_value (ℓ : ℕ) :
    dyadicTrapezoid ℓ (fun x => x ^ 2) = 1 / 3 + 1 / (6 * (4 : ℝ) ^ ℓ) := by
  have positive : 0 < (2 : ℕ) ^ ℓ := pow_pos (by decide) _
  have power : ((↑((2 : ℕ) ^ ℓ) : ℝ)) ^ 2 = (4 : ℝ) ^ ℓ := by
    push_cast
    rw [← pow_mul, mul_comm ℓ 2, pow_mul]
    norm_num
  have exact_error := Trapezoidal.composite_constant_second_error (by norm_num) positive square_jet
  rw [trapezoidal_error, square_integral, power] at exact_error
  unfold dyadicTrapezoid
  calc
    _ = 1 / 3 + 2 * ((1 : ℝ) - 0) ^ 3 / (12 * (4 : ℝ) ^ ℓ) := by linarith only [exact_error]
    _ = _ := by ring

/-- Math Workspace anchor: h-57f8cc5e50948cac
The initial difference is one half, and the signed positive-level value has the sharp constant. -/
theorem dyadic_square_differences :
    dyadicDifference 0 (fun x => x ^ 2) = 1 / 2 ∧
      ∀ ℓ : ℕ, dyadicDifference (ℓ + 1) (fun x => x ^ 2) = -1 / (2 * (4 : ℝ) ^ (ℓ + 1)) := by
  constructor
  · change dyadicTrapezoid 0 _ = _
    rw [dyadic_square_value]
    norm_num
  · intro ℓ
    rw [dyadicDifference, dyadic_square_value, dyadic_square_value, pow_succ]
    ring

/-- Math Workspace anchor: h-57f8cc5e50948cac
The second-derivative sup norm is attained, and the source bound is an equality on x². -/
theorem dyadic_square_sharp (ℓ : ℕ) :
    let M := sSup ((fun _ : ℝ => |(2 : ℝ)|) '' Icc (0 : ℝ) 1)
    M = 2 ∧ |dyadicDifference (ℓ + 1) (fun x => x ^ 2)| =
      M / (4 * (4 : ℝ) ^ (ℓ + 1)) := by
  dsimp only
  have hM : sSup ((fun _ : ℝ => |(2 : ℝ)|) '' Icc (0 : ℝ) 1) = 2 := by
    have elements : (fun _ : ℝ => |(2 : ℝ)|) '' Icc (0 : ℝ) 1 = {(2 : ℝ)} := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        norm_num
      · intro ht
        rw [mem_singleton_iff] at ht
        subst t
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩
    rw [elements, csSup_singleton]
  have signed : (-1 : ℝ) / (2 * (4 : ℝ) ^ (ℓ + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  rw [hM, dyadic_square_differences.2, abs_of_nonpos signed]
  constructor
  · rfl
  · ring

private theorem square_product_true_integral :
    (∫ z in Icc ((0, 0) : ℝ × ℝ) (1, 1), z.1 ^ 2 * z.2 ^ 2 ∂volume) = 1 / 9 := by
  have base : (∫ x in Icc (0 : ℝ) 1, x ^ 2 ∂volume) = 1 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, square_integral]
  rw [← Icc_prod_Icc, Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_prod_mul (fun x : ℝ => x ^ 2) (fun y : ℝ => y ^ 2), base]
  norm_num

/-- Math Workspace anchor: h-462dcebc0d1dfe9a
Exercise 17.2 gives the three actual sparse-rule values and their sides of the box integral. -/
theorem sparse_square_low_levels :
    let f := fun x y : ℝ => x ^ 2 * y ^ 2
    let exactValue := ∫ z in Icc ((0, 0) : ℝ × ℝ) (1, 1), f z.1 z.2 ∂volume
    twoDimensionalRule 0 f = 1 / 4 ∧ twoDimensionalRule 1 f = 1 / 8 ∧
      twoDimensionalRule 2 f = 7 / 64 ∧ exactValue = 1 / 9 ∧
      exactValue < twoDimensionalRule 0 f ∧ exactValue < twoDimensionalRule 1 f ∧
      twoDimensionalRule 2 f < exactValue := by
  have q0 := dyadic_square_differences.1
  have q1 : dyadicDifference 1 (fun x => x ^ 2) = -1 / 8 := by
    have result := dyadic_square_differences.2 0
    norm_num at result
    exact result.trans (by ring)
  have q2 : dyadicDifference 2 (fun x => x ^ 2) = -1 / 32 := by
    have result := dyadic_square_differences.2 1
    norm_num at result
    exact result.trans (by ring)
  dsimp only
  norm_num [twoDimensionalRule, Finset.sum_range_succ, tensorDifference_separable, q0, q1, q2, square_product_true_integral]

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
