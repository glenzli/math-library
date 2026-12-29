import MathLibrary.Analysis.CantorMixture.CantorStaircaseMeasure
import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCoverBounds
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Germ

namespace MathLibrary.GeometricMeasureTheory

open Filter MathLibrary.Analysis MathLibrary.Analysis.Whitney MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal Topology

/-- The true ternary retention stage is the union of its binary-word
intervals, whose total Lebesgue lengths are `(2 / 3)^n`.

Math Workspace anchor: h-cb4da33fe40fd5da
-/
theorem cantorStaircase_stageCover (n : ℕ) :
    preCantorSet n = ⋃ w : Fin n → Bool, cantorRetainedInterval (List.ofFn w) ∧
      (∑ w : Fin n → Bool, volume (cantorRetainedInterval (List.ofFn w))) =
        ENNReal.ofReal (((2 : ℝ) / 3) ^ n) := by
  constructor
  · rw [preCantorSet_eq_word_intervals]
    ext x
    constructor
    · rintro ⟨p, hp, hx⟩
      subst n
      exact mem_iUnion.2 ⟨p.get, by simpa only [List.ofFn_get] using hx⟩
    · intro hx
      obtain ⟨w, hw⟩ := mem_iUnion.1 hx
      exact ⟨List.ofFn w, List.length_ofFn, hw⟩
  · calc
      _ = ∑ w : Fin n → Bool, Metric.ediam (cantorWordCylinder w) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [cantor_retained_interval_eq_Icc_digit_sum]
        simp only [Real.volume_Icc, add_sub_cancel_left, cantorWordCylinder, ediam_cantor_cylinder]
      _ = _ := by
        simpa only [ENNReal.rpow_one, Real.rpow_one, div_eq_mul_inv] using cantor_level_cover_total_cost 1 n

private theorem cantorStaircase_cantorSet_volume_zero : (volume : Measure ℝ) cantorSet = 0 := by
  rw [← hausdorffMeasure_real]
  apply cantor_hausdorff_measure_eq_zero_of_exponent_lt
  rw [cantorCriticalExponent, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3)), one_mul]
  exact Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num)

/-- The exercise's conclusion uses the stated local constancy, continuity,
range, and endpoint data. In particular the derivative exists and is zero
almost everywhere, the actual image has length one, and there is no finite
Lipschitz bound on the parameter interval.

Math Workspace anchor: h-cb4da33fe40fd5da
-/
theorem cantorStaircase_curve_of_local_constancy {f : ℝ → ℝ}
    (hContinuous : ContinuousOn f (Icc 0 1)) (hRange : MapsTo f (Icc 0 1) (Icc 0 1))
    (hZero : f 0 = 0) (hOne : f 1 = 1)
    (hLocal : ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ cantorSet → f =ᶠ[𝓝 x] fun _ => f x) :
    (∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1), HasDerivAt f 0 x) ∧
      f '' Icc 0 1 = Icc 0 1 ∧ normalizedHausdorffMeasure 1 (f '' Icc 0 1) = 1 ∧
      ∀ K : ℝ≥0, ¬ LipschitzOnWith K f (Icc 0 1) := by
  have hInner : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1), x ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1))]
      with x hx hEq
    exact hEq.mpr hx
  have hOutside := ae_restrict_of_ae (s := Icc (0 : ℝ) 1)
    (measure_eq_zero_iff_ae_notMem.1 cantorStaircase_cantorSet_volume_zero)
  have hDerivative : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1), HasDerivAt f 0 x := by
    filter_upwards [hInner, hOutside] with x hx hNotMem
    exact (hasDerivAt_const x (f x)).congr_of_eventuallyEq (hLocal x hx hNotMem)
  have hImage : f '' Icc 0 1 = Icc 0 1 := by
    apply subset_antisymm (image_subset_iff.2 hRange)
    simpa only [hZero, hOne] using intermediate_value_Icc zero_le_one hContinuous
  have hArea : normalizedHausdorffMeasure 1 (f '' Icc 0 1) = 1 := by
    rw [hImage, normalizedHausdorffMeasure_one_eq_hausdorffMeasure, hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  refine ⟨hDerivative, hImage, hArea, ?_⟩
  intro K hLip
  have hLip' : LipschitzOnWith K f (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hFTC := hLip'.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hDerivativeZero :
      deriv f =ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)] (fun _ => 0) :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hDerivative.mono fun _ hx => hx.deriv)
  have hIntegral : (∫ x in (0 : ℝ)..1, deriv f x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hDerivativeZero, integral_zero]
  rw [hZero, hOne, sub_zero, hIntegral] at hFTC
  exact zero_ne_one hFTC

/-- The standard fair ternary Cantor distribution function is constant
throughout any open gap in its actual support.

Math Workspace anchor: h-cb4da33fe40fd5da
-/
theorem ternaryCantorStaircase_const_on_gap {a b x y : ℝ}
    (hGap : Ioo a b ⊆ cantorSetᶜ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    ternaryCantorStaircase x = ternaryCantorStaircase y := by
  exact eq_of_germ_isConstant_on
    (f := (ternaryCantorStaircase : ℝ → ℝ))
    (fun z hz => ⟨ternaryCantorStaircase z, eventuallyEq_ternaryCantorStaircase_of_not_mem (hGap hz)⟩)
    isPreconnected_Ioo hx hy

/-- The concrete Cantor staircase of the standard fair ternary measure,
with its true domain and codomain, has all the properties in the exercise.

Math Workspace anchor: h-5a9e86c5f6f38889
-/
theorem ternaryCantorStaircase_curve_conclusions :
    (∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      HasDerivAt (ternaryCantorStaircase : ℝ → ℝ) 0 x) ∧
      (ternaryCantorStaircase : ℝ → ℝ) '' Icc 0 1 = Icc 0 1 ∧
      normalizedHausdorffMeasure 1 ((ternaryCantorStaircase : ℝ → ℝ) '' Icc 0 1) = 1 ∧
      ∀ K : ℝ≥0, ¬ LipschitzOnWith K (ternaryCantorStaircase : ℝ → ℝ) (Icc 0 1) := by
  have hRange : MapsTo (ternaryCantorStaircase : ℝ → ℝ) (Icc 0 1) (Icc 0 1) := by
    intro x hx
    exact ⟨ternaryCantorStaircase_zero ▸ ternaryCantorStaircase.mono hx.1,
      ternaryCantorStaircase_one ▸ ternaryCantorStaircase.mono hx.2⟩
  exact cantorStaircase_curve_of_local_constancy continuous_ternaryCantorStaircase.continuousOn
    hRange ternaryCantorStaircase_zero ternaryCantorStaircase_one
    (fun _ _ hNotMem => eventuallyEq_ternaryCantorStaircase_of_not_mem hNotMem)

/-- The actual speed integral is zero, while the Hausdorff integral of
the true fiber count is at least one. This is the failure of the curve
area identity when the Lipschitz hypothesis is dropped.

Math Workspace anchor: h-5a9e86c5f6f38889
-/
theorem ternaryCantorStaircase_area_formula_counterexample :
    (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv (ternaryCantorStaircase : ℝ → ℝ) x‖) = 0 ∧
      1 ≤ ∫⁻ y, ({x ∈ Icc (0 : ℝ) 1 | ternaryCantorStaircase x = y}).encard.toENNReal
        ∂(normalizedHausdorffMeasure 1 : Measure ℝ) := by
  let C := (ternaryCantorStaircase : ℝ → ℝ)
  have hDeriv := ternaryCantorStaircase_curve_conclusions.1
  have hImage := ternaryCantorStaircase_curve_conclusions.2.1
  have hArea : (normalizedHausdorffMeasure 1 : Measure ℝ) (Icc 0 1) = 1 := by
    rw [← hImage]
    exact ternaryCantorStaircase_curve_conclusions.2.2.1
  constructor
  · have hZero : (fun x => ENNReal.ofReal ‖deriv C x‖) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 1)]
        (fun _ => 0) :=
      hDeriv.mono fun x hx => by
        change ENNReal.ofReal ‖deriv (ternaryCantorStaircase : ℝ → ℝ) x‖ = 0
        rw [hx.deriv, norm_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hZero, lintegral_const, zero_mul]
  · calc
      1 = ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) y
          ∂(normalizedHausdorffMeasure 1 : Measure ℝ) := by
        rw [lintegral_indicator_const measurableSet_Icc, hArea, one_mul]
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ Icc (0 : ℝ) 1
        · rw [indicator_of_mem hy]
          have hY : y ∈ C '' Icc 0 1 := hImage.symm ▸ hy
          obtain ⟨x, hx, hxy⟩ := hY
          have hNonempty : ({x ∈ Icc (0 : ℝ) 1 | C x = y}).Nonempty := ⟨x, hx, hxy⟩
          simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono (one_le_encard_iff_nonempty.2 hNonempty)
        · rw [indicator_of_notMem hy]
          exact zero_le _

end MathLibrary.GeometricMeasureTheory
