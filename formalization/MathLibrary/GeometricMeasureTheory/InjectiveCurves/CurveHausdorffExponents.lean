import MathLibrary.GeometricMeasureTheory.InjectiveCurves.CurveEndpointDistance

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The image of a nonconstant continuous curve has infinite Hausdorff measure
in every exponent strictly between zero and one.

Math Workspace anchor: h-854c19d7bcd367c1
-/
theorem hausdorffMeasure_image_Icc_eq_top_of_nonconstant {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → X) {a b s : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hnon : ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, f u ≠ f v)
    (hs₀ : 0 < s) (hs₁ : s < 1) : μH[s] (f '' Icc a b) = ∞ := by
  obtain ⟨u, hu, v, hv, hne⟩ := hnon
  obtain ⟨u, hu, v, hv, huv, hne⟩ : ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, u ≤ v ∧ f v ≠ f u := by
    rcases le_total u v with h | h
    · exact ⟨u, hu, v, hv, h, hne.symm⟩
    · exact ⟨v, hv, u, hu, h, hne⟩
  let D := dist (f v) (f u)
  have hD : 0 < D := dist_pos.mpr hne
  have hpositive : 0 < μH[1] (Icc (0 : ℝ) D) := by
    rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_pos.mpr hD
  have hinterval : μH[s] (Icc (0 : ℝ) D) = ∞ :=
    (Measure.hausdorffMeasure_zero_or_top hs₁ (Icc 0 D)).resolve_left hpositive.ne'
  have hsub := Icc_subset_Icc hu.1 hv.2
  have hdistImage : Icc 0 D ⊆ (fun x => dist x (f u)) '' (f '' Icc a b) :=
    (Icc_zero_endpoint_distance_subset_dist_image f huv (hf.mono hsub)).trans
      (image_mono (image_mono hsub))
  apply top_unique
  calc
    ∞ = μH[s] (Icc (0 : ℝ) D) := hinterval.symm
    _ ≤ μH[s] ((fun x => dist x (f u)) '' (f '' Icc a b)) := measure_mono hdistImage
    _ ≤ μH[s] (f '' Icc a b) := by
      simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
        (LipschitzWith.dist_left (f u)).hausdorffMeasure_image_le hs₀.le (f '' Icc a b)

/-- Finite parameter variation forces the Hausdorff measures above exponent
one to vanish, for continuous curves without injectivity assumptions.

Math Workspace anchor: h-854c19d7bcd367c1
-/
theorem hausdorffMeasure_image_Icc_eq_zero_of_finite_variation {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → X) {a b s : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfinite : eVariationOn f (Icc a b) < ∞)
    (hs : 1 < s) : μH[s] (f '' Icc a b) = 0 := by
  have h1 : μH[1] (f '' Icc a b) ≠ ∞ :=
    ((hausdorffMeasure_image_Icc_le_eVariationOn f hab hf).trans_lt hfinite).ne
  exact (Measure.hausdorffMeasure_zero_or_top hs (f '' Icc a b)).resolve_right h1

end MathLibrary.GeometricMeasureTheory
