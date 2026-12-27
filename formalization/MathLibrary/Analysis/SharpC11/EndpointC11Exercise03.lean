import MathLibrary.Analysis.SharpC11.EndpointC11Optimal

namespace MathLibrary.Analysis

open Set
open scoped NNReal

/-- For slopes zero and one and bound two, the sharp height interval is `[1/8, 7/8]`.

Math Workspace anchor: h-cc1d9f29ee5b5363
-/
theorem endpointExercise03_height_range (a b : ℝ) :
    (∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc 0 1) ∧
      LipschitzOnWith (2 : ℝ≥0) (derivWithin F (Icc 0 1)) (Icc 0 1) ∧
      F 0 = a ∧ F 1 = b ∧ derivWithin F (Icc 0 1) 0 = 0 ∧ derivWithin F (Icc 0 1) 1 = 1) ↔
    b - a ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  rw [endpoint_c11_iff (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ≥0) < 2), mem_Icc]
  constructor
  · intro h
    have hR := h.2
    norm_num at hR
    obtain ⟨hLeft, hRight⟩ := abs_le.mp hR
    constructor <;> linarith only [hLeft, hRight]
  · rintro ⟨hLeft, hRight⟩
    refine ⟨by norm_num, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num <;>
      linarith only [hLeft, hRight]

/-- The slope line `g(t) = t` integrates to height one half above `a`. -/
noncomputable def endpointExercise03_function (a t : ℝ) : ℝ := a + t ^ 2 / 2

/-- Math Workspace anchor: h-cc1d9f29ee5b5363
-/
theorem endpointExercise03_middle_height (a : ℝ) :
    (∀ t : ℝ, HasDerivAt (endpointExercise03_function a) t t) ∧
      ContDiff ℝ 1 (endpointExercise03_function a) ∧
      LipschitzWith (1 : ℝ≥0) (deriv (endpointExercise03_function a)) ∧
      endpointExercise03_function a 0 = a ∧ endpointExercise03_function a 1 = a + 1 / 2 ∧
      (∫ t in 0..1, t) = 1 / 2 := by
  have hD (t : ℝ) : HasDerivAt (endpointExercise03_function a) t t := by
    have h := ((hasDerivAt_pow 2 t).div_const 2).const_add a
    change HasDerivAt (endpointExercise03_function a) (2 * t ^ (2 - 1 : ℕ) / 2) t at h
    rwa [show 2 * t ^ (2 - 1 : ℕ) / 2 = t by norm_num] at h
  have hEq : deriv (endpointExercise03_function a) = id := deriv_eq hD
  refine ⟨hD, contDiff_one_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hEq]
    exact continuous_id
  · rw [hEq]
    exact LipschitzWith.id
  · norm_num [endpointExercise03_function]
  · norm_num [endpointExercise03_function]
  · norm_num [integral_id]

/-- The chosen slope line has Lipschitz constant exactly one.

Math Workspace anchor: h-cc1d9f29ee5b5363
-/
theorem endpointExercise03_middle_height_slope_bound_iff (a : ℝ) {M : ℝ≥0} :
    LipschitzWith M (deriv (endpointExercise03_function a)) ↔ (1 : ℝ) ≤ (M : ℝ) := by
  rw [deriv_eq (endpointExercise03_middle_height a).1]
  constructor
  · intro h
    simpa [Real.dist_eq] using h.dist_le_mul (1 : ℝ) 0
  · intro h
    exact LipschitzWith.id.weaken (by exact_mod_cast h)

end MathLibrary.Analysis
