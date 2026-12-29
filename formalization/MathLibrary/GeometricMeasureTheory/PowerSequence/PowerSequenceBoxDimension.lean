import MathLibrary.GeometricMeasureTheory.PowerSequence.PowerSequenceCoverNumbers
import MathLibrary.GeometricMeasureTheory.GeometricScales.BoxGeometricScales

namespace MathLibrary.GeometricMeasureTheory

open Set Filter
open scoped Topology

/-- At all sufficiently small positive scales the true diameter counts
satisfy the lower and upper power bounds with the constants from the exercise.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerSequence_eventually_coveringNumber_bounds {α : ℝ} (hα : 0 < α) :
    ∀ᶠ r in boxScaleFilter,
      (1 / 2 : ℝ) * (α / 2) ^ inversePowerBoxExponent α * r ^ (-inversePowerBoxExponent α) ≤
        (diameterCoveringNumber r (inversePowerSequenceSet α) : ℝ) ∧
      (diameterCoveringNumber r (inversePowerSequenceSet α) : ℝ) ≤
        4 * r ^ (-inversePowerBoxExponent α) := by
  have hδ : 0 < α / (2 * (2 : ℝ) ^ (1 + α)) := by positivity
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hSmall : ∀ᶠ r in boxScaleFilter, r < α / (2 * (2 : ℝ) ^ (1 + α)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [hScales, hSmall] with r hr hs
  exact ⟨inversePowerSequence_coveringNumber_lower hα hr.1 hs.le,
    inversePowerSequence_coveringNumber_upper hα hr⟩

/-- The actual dyadic samples obey the growth criterion and converge to the
exponent in the exercise.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerSequence_dyadic_sample_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (sampledCoveringExponent 2 (fun r => diameterCoveringNumber r (inversePowerSequenceSet α)))
      atTop (𝓝 (inversePowerBoxExponent α)) := by
  let p := inversePowerBoxExponent α
  let c := (1 / 2 : ℝ) * (α / 2)^p
  have hc : 0 < c := by dsimp only [c]; positivity
  have ha : (1 : ℝ) < 2 := by norm_num
  have hBounds := (geometricBoxScale_tendsto ha).eventually
    (inversePowerSequence_eventually_coveringNumber_bounds hα)
  obtain ⟨n, hLo, hHi⟩ := hBounds.exists
  have hP : 0 < (geometricBoxScale 2 n) ^ (-p) := by
    apply Real.rpow_pos_of_pos
    unfold geometricBoxScale
    positivity
  have hcFour : c ≤ 4 := le_of_mul_le_mul_right (hLo.trans hHi) hP
  apply sampledCoveringExponent_tendsto_of_geometric_power_bounds ha hc hcFour
  filter_upwards [hBounds] with n h
  have hPow : (geometricBoxScale 2 n) ^ (-p) = (2 : ℝ) ^ ((n : ℝ) * p) := by
    rw [geometricBoxScale_eq_rpow ha, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      neg_mul, mul_neg, neg_neg]
  change c * (2 : ℝ)^((n : ℝ) * p) ≤ _ ∧ _ ≤ 4 * (2 : ℝ)^((n : ℝ) * p)
  rw [← hPow]
  exact h

/-- The logarithmic ratio converges on the full positive-scale filter for
the set on the real line.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerSequence_boxCoveringExponent_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (boxCoveringExponent (inversePowerSequenceSet α)) boxScaleFilter
      (𝓝 (inversePowerBoxExponent α)) := by
  let p := inversePowerBoxExponent α
  let c := (1 / 2 : ℝ) * (α / 2)^p
  have hc : 0 < c := by dsimp only [c]; positivity
  have hFilter : boxScaleFilter = 𝓝[>] (0 : ℝ) := nhdsWithin_Ioo_eq_nhdsGT zero_lt_one
  have hLogT : Tendsto (fun r : ℝ => Real.log (1 / r)) boxScaleFilter atTop := by
    rw [hFilter]
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hLimit (k : ℝ) : Tendsto (fun r : ℝ => p + Real.log k / Real.log (1 / r)) boxScaleFilter (𝓝 p) := by
    have hZero : Tendsto (fun r : ℝ => Real.log k / Real.log (1 / r)) boxScaleFilter (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hLogT.inv_tendsto_atTop.const_mul (Real.log k)
    simpa only [add_zero] using tendsto_const_nhds.add hZero
  have hBounds : ∀ᶠ r in boxScaleFilter,
      p + Real.log c / Real.log (1 / r) ≤ boxCoveringExponent (inversePowerSequenceSet α) r ∧
      boxCoveringExponent (inversePowerSequenceSet α) r ≤ p + Real.log 4 / Real.log (1 / r) := by
    have hI : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
    filter_upwards [inversePowerSequence_eventually_coveringNumber_bounds hα, hI] with r h hr
    have hLog : 0 < Real.log (1 / r) :=
      Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))
    have hPower := Real.rpow_pos_of_pos hr.1 (-p)
    have hFour : (0 : ℝ) < 4 := by norm_num
    have hLeft : 0 < c * r ^ (-p) := mul_pos hc hPower
    have hN : 0 < (diameterCoveringNumber r (inversePowerSequenceSet α) : ℝ) := hLeft.trans_le h.1
    have hLogPow : Real.log (r ^ (-p)) = p * Real.log (1 / r) := by
      rw [Real.log_rpow hr.1, one_div, Real.log_inv, neg_mul, mul_neg]
    have hLo := Real.log_le_log hLeft h.1
    have hHi := Real.log_le_log hN h.2
    rw [Real.log_mul hc.ne' hPower.ne', hLogPow] at hLo
    rw [Real.log_mul hFour.ne' hPower.ne', hLogPow] at hHi
    unfold boxCoveringExponent
    constructor
    · apply (le_div_iff₀ hLog).2
      rw [add_mul, div_mul_cancel₀ _ hLog.ne']
      linarith only [hLo]
    · apply (div_le_iff₀ hLog).2
      rw [add_mul, div_mul_cancel₀ _ hLog.ne']
      linarith only [hHi]
  exact (hLimit c).squeeze' (hLimit 4) (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)

/-- The lower and upper box dimensions both equal the reciprocal of one
plus the decay exponent.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem hasBoxDimension_inversePowerSequence {α : ℝ} (hα : 0 < α) :
    HasBoxDimension (inversePowerSequenceSet α) (1 / (1 + α)) := by
  letI : NeBot boxScaleFilter := by
    change NeBot (𝓝[Ioo (0 : ℝ) 1] 0)
    rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    infer_instance
  have hT := inversePowerSequence_boxCoveringExponent_tendsto hα
  exact ⟨hT.liminf_eq, hT.limsup_eq⟩

end MathLibrary.GeometricMeasureTheory
