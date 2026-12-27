import MathLibrary.Analysis.SharpC11.EndpointC11Optimal

namespace MathLibrary.Analysis

open MeasureTheory Set intervalIntegral
open scoped NNReal Topology

/-- The tent-shaped upper slope envelope in Exercise 35.1. -/
def endpointExercise01_slope : ℝ → ℝ := endpointSlopeUpper 3 2 0 0

/-- The integral of the tent slope, starting at zero. -/
noncomputable def endpointExercise01_function (t : ℝ) : ℝ :=
  ∫ x in 0..t, endpointExercise01_slope x

theorem endpointExercise01_slope_pieces :
    EqOn endpointExercise01_slope (fun t => 3 * t) (Icc 0 1) ∧
      EqOn endpointExercise01_slope (fun t => 6 - 3 * t) (Icc 1 2) := by
  constructor
  · intro t ht
    simp only [endpointExercise01_slope, endpointSlopeUpper, zero_add]
    exact min_eq_left (by linarith only [ht.2])
  · intro t ht
    simp only [endpointExercise01_slope, endpointSlopeUpper, zero_add]
    rw [min_eq_right (by linarith only [ht.1])]
    ring

private theorem endpointExercise01_slope_lipschitz : LipschitzWith (3 : ℝ≥0) endpointExercise01_slope :=
  (endpointSlopeEnvelope_lipschitz 3 2 0 0).2

private theorem endpointExercise01_area : (∫ t in 0..2, endpointExercise01_slope t) = 3 := by
  have h := (endpointSlopeEnvelope_integrals (M := 3) (ℓ := 2) (u := 0) (v := 0)
    (by norm_num) (by norm_num)).2
  norm_num at h
  exact h

/-- The explicit integral has the textbook quadratic expressions on both halves.

Math Workspace anchor: h-2783c972762621f7
-/
theorem endpointExercise01_function_pieces :
    EqOn endpointExercise01_function (fun t => 3 / 2 * t ^ 2) (Icc 0 1) ∧
      EqOn endpointExercise01_function (fun t => 3 - 3 / 2 * (2 - t) ^ 2) (Icc 1 2) := by
  constructor
  · intro t ht
    have hEq : EqOn endpointExercise01_slope (fun x : ℝ => 3 * x) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      intro x hx
      exact endpointExercise01_slope_pieces.1 (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1, hx.2.trans ht.2⟩)
    rw [endpointExercise01_function, integral_congr hEq, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  · intro t ht
    have hEq : EqOn endpointExercise01_slope (fun x : ℝ => 6 - 3 * x) (uIcc t 2) := by
      rw [uIcc_of_le ht.2]
      intro x hx
      exact endpointExercise01_slope_pieces.2 (show x ∈ Icc (1 : ℝ) 2 from ⟨ht.1.trans hx.1, hx.2⟩)
    have hTail : (∫ x in t..2, endpointExercise01_slope x) = 3 / 2 * (2 - t) ^ 2 := by
      have hLinear : Continuous (fun x : ℝ => 3 * x) := continuous_const.mul continuous_id
      rw [integral_congr hEq, integral_sub intervalIntegral.intervalIntegrable_const
        (hLinear.intervalIntegrable t 2), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id, smul_eq_mul]
      ring
    have hContinuous := endpointExercise01_slope_lipschitz.continuous
    have hSplit := integral_add_adjacent_intervals (μ := volume) (hContinuous.intervalIntegrable 0 t)
      (hContinuous.intervalIntegrable t 2)
    rw [hTail, endpointExercise01_area] at hSplit
    exact eq_sub_of_add_eq hSplit

/-- The two quadratic pieces join with the actual tent derivative and the
specified data, attaining a derivative Lipschitz bound of three.

Math Workspace anchor: h-2783c972762621f7
-/
theorem endpointExercise01_function_data :
    (∀ t : ℝ, HasDerivAt endpointExercise01_function (endpointExercise01_slope t) t) ∧
      ContDiff ℝ 1 endpointExercise01_function ∧
      LipschitzWith (3 : ℝ≥0) (deriv endpointExercise01_function) ∧
      endpointExercise01_function 0 = 0 ∧ endpointExercise01_function 2 = 3 ∧
      deriv endpointExercise01_function 0 = 0 ∧ deriv endpointExercise01_function 2 = 0 := by
  have hCont := endpointExercise01_slope_lipschitz.continuous
  have hD (t : ℝ) : HasDerivAt endpointExercise01_function (endpointExercise01_slope t) t := by
    exact integral_hasDerivAt_right (hCont.intervalIntegrable 0 t)
      (hCont.stronglyMeasurableAtFilter volume (𝓝 t)) hCont.continuousAt
  have hEq := deriv_eq hD
  refine ⟨hD, contDiff_one_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, ?_⟩, ?_,
    by simp [endpointExercise01_function], endpointExercise01_area, ?_, ?_⟩
  · rw [hEq]
    exact hCont
  · rw [hEq]
    exact endpointExercise01_slope_lipschitz
  · rw [hEq, endpointExercise01_slope_pieces.1 (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
    norm_num
  · rw [hEq, endpointExercise01_slope_pieces.2 (by norm_num : (2 : ℝ) ∈ Icc 1 2)]
    norm_num

/-- The sharp bound in Exercise 35.1 is three.

Math Workspace anchor: h-2783c972762621f7
-/
theorem endpointExercise01_feasible_iff {M : ℝ≥0} :
    (∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc 0 2) ∧
      LipschitzOnWith M (derivWithin F (Icc 0 2)) (Icc 0 2) ∧
      F 0 = 0 ∧ F 2 = 3 ∧ derivWithin F (Icc 0 2) 0 = 0 ∧ derivWithin F (Icc 0 2) 2 = 0) ↔
    (3 : ℝ) ≤ (M : ℝ) := by
  rw [endpoint_c11_iff_optimal_le (by norm_num : (0 : ℝ) < 2)]
  have hSqrt : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [endpointOptimalSlopeConstant, hSqrt]

/-- At the sharp bound every feasible derivative is the tent slope, since any
strict loss below the upper envelope decreases its integral. -/
theorem endpointExercise01_derivative_unique {F : ℝ → ℝ}
    (hSmooth : ContDiffOn ℝ 1 F (Icc 0 2))
    (hLip : LipschitzOnWith (3 : ℝ≥0) (derivWithin F (Icc 0 2)) (Icc 0 2))
    (hF0 : F 0 = 0) (hF2 : F 2 = 3)
    (hD0 : derivWithin F (Icc 0 2) 0 = 0) (hD2 : derivWithin F (Icc 0 2) 2 = 0) :
    EqOn (derivWithin F (Icc 0 2)) endpointExercise01_slope (Icc 0 2) := by
  let g := derivWithin F (Icc 0 2)
  have hCont : ContinuousOn g (Icc 0 2) := hLip.continuousOn
  have hInt : IntervalIntegrable g volume 0 2 := hCont.intervalIntegrable_of_Icc (by norm_num)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo 0 2) : HasDerivAt F (g t) t :=
    ((hSmooth.differentiableOn_one t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 2)
    hSmooth.continuousOn hDeriv hInt
  have hBounds (t : ℝ) (ht : t ∈ Icc 0 2) : g t ≤ endpointExercise01_slope t :=
    (endpointSlope_bounds_of_lipschitzOn hLip hD0 hD2 ht).2
  intro t ht
  refine le_antisymm (hBounds t ht) ?_
  by_contra! hlt
  have hStrict := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num : (0 : ℝ) < 2)
    hCont endpointExercise01_slope_lipschitz.continuous.continuousOn
    (fun t ht => hBounds t (Ioc_subset_Icc_self ht)) ⟨t, ht, hlt⟩
  rw [hFTC, hF0, hF2, sub_zero, endpointExercise01_area] at hStrict
  exact (lt_irrefl _ hStrict)

end MathLibrary.Analysis
