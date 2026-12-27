import MathLibrary.Analysis.SharpC11.EndpointC11Optimal

namespace MathLibrary.Analysis

open Set
open scoped NNReal

/-- Under feasible slopes the two envelope integrals agree exactly at saturation. -/
theorem endpointSlopeEnvelope_integrals_eq_iff_saturated {M ℓ u v : ℝ}
    (hM : 0 < M) (hSlope : |v - u| ≤ M * ℓ) :
    (∫ t in 0..ℓ, endpointSlopeLower M ℓ u v t) =
      (∫ t in 0..ℓ, endpointSlopeUpper M ℓ u v t) ↔ |v - u| = M * ℓ := by
  obtain ⟨hLower, hUpper⟩ := endpointSlopeEnvelope_integrals hM hSlope
  have hDen : 4 * M ≠ 0 := by positivity
  have hNonneg : 0 ≤ M * ℓ := (abs_nonneg _).trans hSlope
  rw [hLower, hUpper]
  constructor
  · intro hEqual
    have hWidth : M * ℓ ^ 2 / 4 = (v - u) ^ 2 / (4 * M) := by linarith only [hEqual]
    have hCross := (eq_div_iff hDen).mp hWidth
    have hSquared : |v - u| ^ 2 = (M * ℓ) ^ 2 := by
      rw [sq_abs]
      nlinarith only [hCross]
    exact le_antisymm hSlope ((sq_le_sq₀ hNonneg (abs_nonneg _)).mp hSquared.ge)
  · intro hEqual
    have hCross : |v - u| ^ 2 = (M * ℓ) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hEqual
    rw [sq_abs] at hCross
    have hWidth : M * ℓ ^ 2 / 4 = (v - u) ^ 2 / (4 * M) :=
      (eq_div_iff hDen).mpr (by nlinarith only [hCross])
    linarith only [hWidth]

/-- For the slopes `-1` and `1`, both saturated envelopes are the same line. -/
theorem endpointExercise02_saturated_envelopes :
    EqOn (endpointSlopeLower 2 1 (-1) 1) (fun t => -1 + 2 * t) (Icc 0 1) ∧
      EqOn (endpointSlopeUpper 2 1 (-1) 1) (fun t => -1 + 2 * t) (Icc 0 1) := by
  constructor
  · intro t ht
    rw [endpointSlopeLower, max_eq_right (by linarith only [ht.1])]
    ring
  · intro t ht
    rw [endpointSlopeUpper, min_eq_left (by linarith only [ht.2])]

/-- The two envelopes of Exercise 35.2 coincide on the interval exactly at bound two.

Math Workspace anchor: h-d3e300c041984052
-/
theorem endpointExercise02_envelopes_coincide_iff (M : ℝ) :
    EqOn (endpointSlopeLower M 1 (-1) 1) (endpointSlopeUpper M 1 (-1) 1) (Icc 0 1) ↔ M = 2 := by
  constructor
  · intro h
    have hHalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
    have hValue := h hHalf
    rw [endpointSlopeLower, endpointSlopeUpper, max_eq_right (by linarith), min_eq_left (by linarith)]
      at hValue
    linarith only [hValue]
  · rintro rfl t ht
    exact (endpointExercise02_saturated_envelopes.1 ht).trans
      (endpointExercise02_saturated_envelopes.2 ht).symm

/-- The quadratic interpolant in Exercise 35.2. -/
def endpointExercise02_function (t : ℝ) : ℝ := t ^ 2 - t

/-- Math Workspace anchor: h-d3e300c041984052
-/
theorem endpointExercise02_function_data :
    (∀ t : ℝ, HasDerivAt endpointExercise02_function (-1 + 2 * t) t) ∧
      ContDiff ℝ 1 endpointExercise02_function ∧
      LipschitzWith (2 : ℝ≥0) (deriv endpointExercise02_function) ∧
      endpointExercise02_function 0 = 0 ∧ endpointExercise02_function 1 = 0 := by
  have hD (t : ℝ) : HasDerivAt endpointExercise02_function (-1 + 2 * t) t := by
    have h := (hasDerivAt_pow 2 t).sub (hasDerivAt_id t)
    norm_num at h
    convert h using 1
    ring
  have hEq := deriv_eq hD
  refine ⟨hD, contDiff_one_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, ?_⟩, ?_, ?_, ?_⟩
  · rw [hEq]
    fun_prop
  · rw [hEq]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq x y,
      show -1 + 2 * x - (-1 + 2 * y) = 2 * (x - y) by ring, abs_mul]
    norm_num
  · norm_num [endpointExercise02_function]
  · norm_num [endpointExercise02_function]

/-- Exercise 35.2 is feasible at a bound exactly when that bound is at least two.

Math Workspace anchor: h-d3e300c041984052
-/
theorem endpointExercise02_feasible_iff {M : ℝ≥0} :
    (∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc 0 1) ∧
      LipschitzOnWith M (derivWithin F (Icc 0 1)) (Icc 0 1) ∧
      F 0 = 0 ∧ F 1 = 0 ∧ derivWithin F (Icc 0 1) 0 = -1 ∧ derivWithin F (Icc 0 1) 1 = 1) ↔
    (2 : ℝ) ≤ (M : ℝ) := by
  rw [endpoint_c11_iff_optimal_le (by norm_num : (0 : ℝ) < 1)]
  have hSqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [endpointOptimalSlopeConstant, hSqrt]

end MathLibrary.Analysis
