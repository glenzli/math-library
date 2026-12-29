import MathLibrary.GeometricMeasureTheory.SemicubicalCusp.CuspBranchMeasure
import MathLibrary.GeometricMeasureTheory.SemicubicalCusp.CuspRadius

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "H₁" => Measure.hausdorffMeasure 1

private theorem cuspBranch_ball_length {σ s : ℝ} (hσ : |σ| = 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((H₁ : Measure Plane).restrict (cuspBranch σ '' Icc 0 1)).real (ball 0 (s * Real.sqrt (1+s))) =
      ∫ u in Ico 0 s, cuspSpeed u := by
  have hSub : Ico 0 s ⊆ Icc 0 1 := fun _ ht => ⟨ht.1, ht.2.le.trans hs.2⟩
  rw [measureReal_restrict_apply measurableSet_ball, inter_comm, cuspBranch_ball_image hσ hs, measureReal_def,
    cuspBranch_parameter_length hσ measurableSet_Ico hSub, ENNReal.toReal_ofReal]
  exact integral_nonneg (fun _ => Real.sqrt_nonneg _)

/-- The exact normalized small-ball length is the integral along one branch
scaled by the radius, since both branches have that length and their overlap is null.

Math Workspace anchor: h-7c188dabda5838e5
-/
theorem cusp_density_radial_formula {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hPos : 0 < s) :
    rectifiableLengthDensity cuspImage 0 (s * Real.sqrt (1+s)) =
      (∫ u in Ico 0 s, cuspSpeed u) / (s * Real.sqrt (1+s)) := by
  let positiveLength := (H₁ : Measure Plane).restrict (cuspBranch 1 '' Icc 0 1)
  let negativeLength := (H₁ : Measure Plane).restrict (cuspBranch (-1) '' Icc 0 1)
  letI : IsFiniteMeasure positiveLength := cuspBranch_length_finite (by norm_num : |(1 : ℝ)| = 1)
  letI : IsFiniteMeasure negativeLength := cuspBranch_length_finite (by norm_num : |(-1 : ℝ)| = 1)
  let r := s * Real.sqrt (1+s)
  change ((H₁ : Measure Plane).restrict cuspImage).real (ball 0 r) / (2*r) = _
  rw [cusp_length_add_branches]
  change (positiveLength + negativeLength).real (ball 0 r) / (2*r) = _
  rw [measureReal_def, Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top positiveLength _) (measure_ne_top negativeLength _)]
  change (positiveLength.real (ball 0 (s * Real.sqrt (1+s))) + negativeLength.real (ball 0 (s * Real.sqrt (1+s)))) /
    (2 * (s * Real.sqrt (1+s))) = _
  rw [show positiveLength.real (ball 0 (s * Real.sqrt (1+s))) = ∫ u in Ico 0 s, cuspSpeed u from
        cuspBranch_ball_length (by norm_num : |(1 : ℝ)| = 1) hs,
      show negativeLength.real (ball 0 (s * Real.sqrt (1+s))) = ∫ u in Ico 0 s, cuspSpeed u from
        cuspBranch_ball_length (by norm_num : |(-1 : ℝ)| = 1) hs]
  field_simp [hPos.ne', (Real.sqrt_pos.2 (by linarith : 0 < 1+s)).ne']
  ring

private theorem cusp_speed_interval_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ≤ (∫ u in Ico 0 s, cuspSpeed u) ∧ (∫ u in Ico 0 s, cuspSpeed u) ≤ s * cuspSpeed s := by
  have hSub : Ico 0 s ⊆ Icc 0 1 := fun _ ht => ⟨ht.1, ht.2.le.trans hs.2⟩
  have hSpeed : IntegrableOn cuspSpeed (Ico 0 s) :=
    (cuspSpeed_continuous.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ))
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set hSub
  have hConst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ico 0 s) :=
    (continuous_const.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ))
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set hSub
  have hIntConst (c : ℝ) : (∫ _ in Ico (0 : ℝ) s, c) = s*c := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hs.1]
  have hlo := setIntegral_mono_on (hConst 1) hSpeed measurableSet_Ico fun u hu => by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (by linarith [hu.1] : (1 : ℝ) ≤ 1 + (9/4)*u))
  have hhi := setIntegral_mono_on hSpeed (hConst (cuspSpeed s)) measurableSet_Ico fun u hu => by
    exact Real.sqrt_le_sqrt (by linarith [hu.2.le])
  rw [hIntConst, mul_one] at hlo
  rw [hIntConst] at hhi
  exact ⟨hlo, hhi⟩

/-- The one-dimensional density of the actual cusp at its singular point is one.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cusp_density_origin : Tendsto (rectifiableLengthDensity cuspImage 0) (𝓝[>] 0) (𝓝 1) := by
  have hLowCont : ContinuousAt (fun r : ℝ => 1 / Real.sqrt (1+r)) 0 :=
    continuous_const.continuousAt.div ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt)
      (by norm_num)
  have hLow : Tendsto (fun r : ℝ => 1 / Real.sqrt (1+r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using hLowCont.tendsto.mono_left nhdsWithin_le_nhds
  have hHigh : Tendsto cuspSpeed (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [cuspSpeed, mul_zero, add_zero, Real.sqrt_one] using
      (cuspSpeed_continuous.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hBounds : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      1 / Real.sqrt (1+r) ≤ rectifiableLengthDensity cuspImage 0 r ∧
      rectifiableLengthDensity cuspImage 0 r ≤ cuspSpeed r := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds] with r hr hSmall
    have hr' : 0 < r := hr
    obtain ⟨s, hs, hEq⟩ := cusp_exists_radial_parameter hr' hSmall
    have hs' : 0 < s := lt_of_le_of_ne hs.1 (fun h => by simp [← h] at hEq; exact hr'.ne' hEq.symm)
    have hRoot : 1 ≤ Real.sqrt (1+s) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [hs.1] : (1 : ℝ) ≤ 1+s)
    have hsr : s ≤ r := by
      rw [← hEq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRoot hs.1
    have hFormula : rectifiableLengthDensity cuspImage 0 r = (∫ u in Ico 0 s, cuspSpeed u) / r := by
      rw [← hEq, cusp_density_radial_formula hs hs']
    rw [hFormula]
    obtain ⟨hIntLow, hIntHigh⟩ := cusp_speed_interval_bounds hs
    have hSpeedLe : cuspSpeed s ≤ cuspSpeed r := Real.sqrt_le_sqrt (by linarith [hsr])
    refine ⟨?_, ?_⟩
    · calc
        _ ≤ 1 / Real.sqrt (1+s) := one_div_le_one_div_of_le
          (Real.sqrt_pos.2 (by linarith [hs.1])) (Real.sqrt_le_sqrt (by linarith [hsr]))
        _ = s / r := by rw [← hEq]; field_simp [hs'.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hIntLow hr'.le
    · calc
        _ ≤ (s * cuspSpeed s) / r := div_le_div_of_nonneg_right hIntHigh hr'.le
        _ ≤ (r * cuspSpeed r) / r := div_le_div_of_nonneg_right
          (mul_le_mul hsr hSpeedLe (Real.sqrt_nonneg _) hr'.le) hr'.le
        _ = cuspSpeed r := by field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
    (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)

/-- The horizontal line is the genuine approximate tangent at the singular point.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cusp_horizontal_approximate_tangent : IsApproximateTangentLine cuspImage 0 cuspHorizontalLine := by
  have hMeas : MeasurableSet cuspImage := by
    rw [cuspImage_eq_union]
    exact (cuspBranch_piece 1 (by norm_num)).image_measurableSet.union
      (cuspBranch_piece (-1) (by norm_num)).image_measurableSet
  refine ⟨cuspHorizontalLine_finrank, ?_, ?_⟩
  · rw [cusp_density_origin.liminf_eq]
    exact zero_lt_one
  · intro α hα _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds (sq_pos_of_pos hα)).filter_mono nhdsWithin_le_nhds] with r hr
    have hSub := cuspImage_ball_subset_horizontal_cone hα hr.le
    have hEmpty : (ball 0 r \ rectifiableTangentCone 0 cuspHorizontalLine α) ∩ cuspImage = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => hy.1.2 (hSub ⟨hy.2,hy.1.1⟩)
    rw [measureReal_restrict_apply' hMeas, hEmpty, measureReal_empty, zero_div]

/-- The approximate tangent at the cusp origin is unique. -/
theorem cusp_unique_tangent_at_origin : ∃! L : Submodule ℝ Plane, IsApproximateTangentLine cuspImage 0 L := by
  letI : IsFiniteMeasure ((H₁ : Measure Plane).restrict (cuspBranch 1 '' Icc 0 1)) :=
    cuspBranch_length_finite (by norm_num : |(1 : ℝ)| = 1)
  letI : IsFiniteMeasure ((H₁ : Measure Plane).restrict (cuspBranch (-1) '' Icc 0 1)) :=
    cuspBranch_length_finite (by norm_num : |(-1 : ℝ)| = 1)
  letI : IsFiniteMeasure ((H₁ : Measure Plane).restrict cuspImage) := by
    rw [cusp_length_add_branches]
    infer_instance
  exact ⟨cuspHorizontalLine, cusp_horizontal_approximate_tangent,
    fun L hL => approximateTangentLine_unique (fun r _ => measure_ne_top _ (ball 0 r)) hL
      cusp_horizontal_approximate_tangent⟩

end MathLibrary.GeometricMeasureTheory
