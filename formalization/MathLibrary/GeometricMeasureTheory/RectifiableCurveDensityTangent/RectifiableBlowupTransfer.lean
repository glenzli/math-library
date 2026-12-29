import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiableOnePieceBlowup
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A measure whose mass in small balls is sublinear does not change the
limit of any rescaled continuous compactly supported test. -/
theorem tendsto_rescaled_test_add {n : ℕ} (η ν : Measure 𝔼[n])
    [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ν] (x : 𝔼[n])
    (hSmall : Tendsto (fun r : ℝ => ν.real (ball x r) / r) (𝓝[>] 0) (𝓝 0))
    {φ : 𝔼[n] → ℝ} (hφ : Continuous φ) (hComp : HasCompactSupport φ) {limit : ℝ}
    (hLimit : Tendsto (fun r : ℝ => (∫ y, φ (r⁻¹ • (y-x)) ∂η) / r) (𝓝[>] 0) (𝓝 limit)) :
    Tendsto (fun r : ℝ => (∫ y, φ (r⁻¹ • (y-x)) ∂(η + ν)) / r) (𝓝[>] 0) (𝓝 limit) := by
  obtain ⟨R, hR, hSupport⟩ := hComp.isBounded.subset_ball_lt 0 (0 : 𝔼[n])
  obtain ⟨M₀, hM₀⟩ := hφ.bounded_above_of_compact_support hComp
  let M := max M₀ 1
  let f (r : ℝ) (y : 𝔼[n]) := φ (r⁻¹ • (y-x))
  have hBound (r : ℝ) (y : 𝔼[n]) : ‖f r y‖ ≤ M := (hM₀ _).trans (le_max_left _ _)
  have hOutside {r : ℝ} (hr : 0 < r) {y : 𝔼[n]} (hy : y ∉ ball x (R*r)) : f r y = 0 := by
    by_contra hne
    have hs := hSupport (subset_closure hne : r⁻¹ • (y-x) ∈ tsupport φ)
    have hNorm : r⁻¹ * ‖y-x‖ < R := by
      simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] using hs
    have hDist : dist y x < R*r := by
      rw [dist_eq_norm]
      exact (div_lt_iff₀ hr).1 (by simpa only [div_eq_mul_inv, mul_comm] using hNorm)
    exact hy (mem_ball.mpr hDist)
  have hIntegrable (μ : Measure 𝔼[n]) [IsFiniteMeasureOnCompacts μ] {r : ℝ} (hr : 0 < r) :
      Integrable (f r) μ := by
    have hCont : Continuous (f r) := hφ.comp (continuous_const.smul (continuous_id.sub continuous_const))
    have hCompact : HasCompactSupport (f r) :=
      (isCompact_closedBall x (R*r)).of_isClosed_subset isClosed_closure
        (closure_minimal (fun y hy => ball_subset_closedBall (by by_contra h; exact hy (hOutside hr h)))
          isClosed_closedBall)
    exact hCont.integrable_of_hasCompactSupport hCompact
  have hNormBound {r : ℝ} (hr : 0 < r) : ‖∫ y, f r y ∂ν‖ ≤ M * ν.real (ball x (R*r)) := by
    letI : IsFiniteMeasure (ν.restrict (ball x (R*r))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x (R*r)) (fun _ h => hOutside hr h)]
    simpa only [measureReal_restrict_apply_univ] using
      (norm_integral_le_of_norm_le_const (μ := ν.restrict (ball x (R*r))) (ae_of_all _ (hBound r)))
  have hScale : Tendsto (fun r : ℝ => R*r) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [div_eq_mul_inv, inv_inv, mul_comm] using tendsto_positiveRadius_div (inv_pos.mpr hR)
  have hUpper : Tendsto (fun r : ℝ => M * R * (ν.real (ball x (R*r)) / (R*r))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hSmall.comp hScale).const_mul (M * R)
  have hVanishing : Tendsto (fun r : ℝ => (∫ y, f r y ∂ν) / r) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
      have hr' : 0 < r := hr
      rw [norm_div, Real.norm_of_nonneg hr'.le]
      calc
        _ ≤ M * ν.real (ball x (R*r)) / r := div_le_div_of_nonneg_right (hNormBound hr') hr'.le
        _ = _ := by field_simp [hR.ne', hr'.ne']
  refine (show Tendsto (fun r : ℝ => (∫ y, f r y ∂η) / r + (∫ y, f r y ∂ν) / r)
      (𝓝[>] 0) (𝓝 limit) by simpa only [add_zero] using hLimit.add hVanishing).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  rw [integral_add_measure (hIntegrable η hr) (hIntegrable ν hr), add_div]

end MathLibrary.GeometricMeasureTheory
