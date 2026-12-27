import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Group.MinMax

namespace MathLibrary.Analysis

open Set intervalIntegral

/-- The lower envelope of slopes compatible with the two endpoint slopes. -/
def endpointSlopeLower (M ℓ u v t : ℝ) : ℝ :=
  max (u - M * t) (v - M * (ℓ - t))

/-- The upper envelope of slopes compatible with the two endpoint slopes. -/
def endpointSlopeUpper (M ℓ u v t : ℝ) : ℝ :=
  min (u + M * t) (v + M * (ℓ - t))

private theorem integral_affine_slope (a b u M : ℝ) :
    (∫ t in a..b, u + M * t) = (b - a) * u + M * ((b ^ 2 - a ^ 2) / 2) := by
  have hLinear : Continuous (fun t : ℝ => M * t) := continuous_const.mul continuous_id
  rw [integral_add intervalIntegral.intervalIntegrable_const (hLinear.intervalIntegrable _ _),
    integral_const, integral_const_mul, integral_id, smul_eq_mul]

private theorem integral_endpointSlopeUpper {M ℓ u v : ℝ} (hM : 0 < M)
    (hSlope : |v - u| ≤ M * ℓ) :
    (∫ t in 0..ℓ, endpointSlopeUpper M ℓ u v t) =
      ℓ * (u + v) / 2 + M * ℓ ^ 2 / 4 - (v - u) ^ 2 / (4 * M) := by
  let c := (ℓ + (v - u) / M) / 2
  obtain ⟨hLo, hHi⟩ := abs_le.mp hSlope
  have hLoDiv : -ℓ ≤ (v - u) / M := (le_div_iff₀ hM).mpr (by linarith only [hLo])
  have hHiDiv : (v - u) / M ≤ ℓ := (div_le_iff₀ hM).mpr (by linarith only [hHi])
  have hLeft : 0 ≤ c := by dsimp [c]; linarith only [hLoDiv]
  have hRight : c ≤ ℓ := by dsimp [c]; linarith only [hHiDiv]
  have hSwitch : (2 * M) * c = M * ℓ + (v - u) := by
    dsimp [c]
    field_simp [hM.ne']
  have hContinuous : Continuous (endpointSlopeUpper M ℓ u v) := by
    unfold endpointSlopeUpper
    fun_prop
  have hLeftIntegral : (∫ t in 0..c, endpointSlopeUpper M ℓ u v t) =
      ∫ t in 0..c, u + M * t := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hLeft] at ht
    have hScaled := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * M)
    rw [endpointSlopeUpper, min_eq_left (by linarith only [hScaled, hSwitch])]
  have hRightIntegral : (∫ t in c..ℓ, endpointSlopeUpper M ℓ u v t) =
      ∫ t in c..ℓ, (v + M * ℓ) + (-M) * t := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hRight] at ht
    have hScaled := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0 ≤ 2 * M)
    rw [endpointSlopeUpper, min_eq_right (by linarith only [hScaled, hSwitch])]
    ring
  rw [← integral_add_adjacent_intervals (hContinuous.intervalIntegrable _ c)
    (hContinuous.intervalIntegrable c _), hLeftIntegral, hRightIntegral,
    integral_affine_slope, integral_affine_slope]
  dsimp [c]
  field_simp [hM.ne']
  ring

/-- The exact integrals of the two endpoint slope envelopes. Non-strict slope
compatibility includes a switching point at either endpoint.

Math Workspace anchor: h-aa930d0f1e399f12
-/
theorem endpointSlopeEnvelope_integrals {M ℓ u v : ℝ} (hM : 0 < M)
    (hSlope : |v - u| ≤ M * ℓ) :
    (∫ t in 0..ℓ, endpointSlopeLower M ℓ u v t) =
      ℓ * (u + v) / 2 - M * ℓ ^ 2 / 4 + (v - u) ^ 2 / (4 * M) ∧
    (∫ t in 0..ℓ, endpointSlopeUpper M ℓ u v t) =
      ℓ * (u + v) / 2 + M * ℓ ^ 2 / 4 - (v - u) ^ 2 / (4 * M) := by
  refine ⟨?_, integral_endpointSlopeUpper hM hSlope⟩
  have hReflect : endpointSlopeLower M ℓ u v = fun t => -endpointSlopeUpper M ℓ (-u) (-v) t := by
    funext t
    rw [endpointSlopeLower, endpointSlopeUpper, ← max_neg_neg]
    congr 1 <;> ring
  have hSlopeNeg : |(-v) - (-u)| ≤ M * ℓ := by
    rw [show (-v) - (-u) = -(v - u) by ring, abs_neg]
    exact hSlope
  rw [hReflect, integral_neg, integral_endpointSlopeUpper hM hSlopeNeg]
  ring

end MathLibrary.Analysis
