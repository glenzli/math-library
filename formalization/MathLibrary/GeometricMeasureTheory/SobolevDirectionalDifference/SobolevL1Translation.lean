import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

/-! # Strong continuity of real-valued Lebesgue translations -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem continuousAt_integral_norm_sub_translate_compact {n : ℕ}
    {f : 𝔼[n] → ℝ} (hf : Continuous f) (hCompact : HasCompactSupport f) :
    ContinuousAt (fun h : 𝔼[n] => ∫ x, ‖f (x + h) - f x‖) 0 := by
  obtain ⟨R, hRadius⟩ := hCompact.isBounded.subset_closedBall (0 : 𝔼[n])
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hf.continuousOn
  let S := closedBall (0 : 𝔼[n]) (R + 1)
  let bound := S.indicator (fun _ : 𝔼[n] => 2 * max C 0)
  have hNorm (x : 𝔼[n]) : ‖f x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport f
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hSet : IsCompact S := isCompact_closedBall _ _
  have hInt : Integrable bound volume :=
    (integrableOn_const hSet.measure_lt_top.ne).integrable_indicator measurableSet_closedBall
  apply continuousAt_of_dominated (bound := bound) ?_ ?_ hInt ?_
  · exact Eventually.of_forall fun h =>
      (((hf.comp (continuous_id.add continuous_const)).sub hf).norm).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds (0 : 𝔼[n]) zero_lt_one] with h hh
    refine Eventually.of_forall fun x => ?_
    have hShift : ‖h‖ < 1 := by simpa using hh
    by_cases hx : x ∈ S
    · rw [show bound x = 2 * max C 0 from indicator_of_mem hx _, Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hNorm (x + h), hNorm x])
    · have hX : R + 1 < ‖x‖ := by
        simpa only [S, mem_closedBall, dist_zero_right, not_le] using hx
      have hNormSupport (y : 𝔼[n]) (hy : y ∈ tsupport f) : ‖y‖ ≤ R := by simpa using hRadius hy
      have hx0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => by linarith [hNormSupport x h])
      have hUpper : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
        simpa only [add_sub_cancel_right, norm_neg] using norm_sub_le (x + h) h
      have hShift0 : f (x + h) = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
        linarith [hNormSupport _ h])
      simp [bound, hx, hx0, hShift0]
  · exact Eventually.of_forall fun x =>
      (((hf.comp (continuous_const.add continuous_id)).sub continuous_const).norm).continuousAt

/-- The actual Lebesgue L¹ distance from an integrable function to its
translate tends to zero as the displacement tends to zero. -/
theorem tendsto_integral_norm_sub_translate {n : ℕ} {f : 𝔼[n] → ℝ} (hf : Integrable f volume) :
    Tendsto (fun h : 𝔼[n] => ∫ x, ‖f (x + h) - f x‖) (𝓝 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, hCompact, hError, hContinuous, hg⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  have hLimit : Tendsto (fun h : 𝔼[n] => ∫ x, ‖g (x + h) - g x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_integral_norm_sub_translate_compact hContinuous hCompact).tendsto
  filter_upwards [(Metric.tendsto_nhds.mp hLimit) (ε / 4) (by positivity)] with h hSmall
  let translate (x : 𝔼[n]) := x + h
  have hPreserving := measurePreserving_add_right (volume : Measure 𝔼[n]) h
  have hEmbed : MeasurableEmbedding translate :=
    (MeasurableEquiv.addRight h).measurableEmbedding
  have hLeft : Integrable (fun x => ‖f (translate x) - g (translate x)‖) volume :=
    hPreserving.integrable_comp_of_integrable (hf.sub hg).norm
  have hMid : Integrable (fun x => ‖g (translate x) - g x‖) volume :=
    ((hPreserving.integrable_comp_of_integrable hg).sub hg).norm
  have hIntAdd := (hLeft.add hMid).add (hf.sub hg).norm
  have hBound : (∫ x, ‖f (x + h) - f x‖) ≤
      (∫ x : 𝔼[n], ‖f x - g x‖) + (∫ x : 𝔼[n], ‖g (x + h) - g x‖) +
        (∫ x : 𝔼[n], ‖f x - g x‖) := by
    calc
      _ ≤ ∫ x : 𝔼[n], ‖f (translate x) - g (translate x)‖ +
          ‖g (translate x) - g x‖ + ‖f x - g x‖ := by
        refine integral_mono ((hPreserving.integrable_comp_of_integrable hf).sub hf).norm hIntAdd fun x => ?_
        have hFirst := norm_sub_le_norm_sub_add_norm_sub (f (translate x)) (g (translate x)) (f x)
        have hSecond := norm_sub_le_norm_sub_add_norm_sub (g (translate x)) (g x) (f x)
        rw [norm_sub_rev (g x) (f x)] at hSecond
        linarith only [hFirst, hSecond]
      _ = _ := by
        have hAdd := integral_add (hLeft.add hMid) (hf.sub hg).norm
        simp only [Pi.add_apply, Pi.sub_apply] at hAdd
        rw [hAdd, integral_add hLeft hMid]
        exact congrArg (fun r : ℝ => r + (∫ x : 𝔼[n], ‖g (x + h) - g x‖) +
          (∫ x : 𝔼[n], ‖f x - g x‖))
          (hPreserving.integral_comp hEmbed (fun x : 𝔼[n] => ‖f x - g x‖))
  have hGNonneg : 0 ≤ ∫ x : 𝔼[n], ‖g (x + h) - g x‖ := integral_nonneg fun _ => norm_nonneg _
  have hSmall' : (∫ x : 𝔼[n], ‖g (x + h) - g x‖) < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hGNonneg] using hSmall
  have hFNonneg : 0 ≤ ∫ x : 𝔼[n], ‖f (x + h) - f x‖ := integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hFNonneg]
  linarith only [hBound, hError, hSmall', hε]

end MathLibrary.GeometricMeasureTheory
