import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleFibers
import MathLibrary.GeometricMeasureTheory.InjectiveCurves.InjectiveCurveLength
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "γ" => unit_circle_parametrization

private theorem unitCircle_lipschitz : LipschitzWith 1 γ :=
  lipschitzWith_of_nnnorm_deriv_le (fun t => (threeHalfCircle_hasDerivAt t).differentiableAt)
    (fun t => by exact_mod_cast (threeHalfCircle_speed t).le)

private theorem unitCircle_speed_integral (a b : ℝ) :
    (∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖) = ENNReal.ofReal (b - a) := by
  simp only [threeHalfCircle_speed, ENNReal.ofReal_one, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, one_mul]

/-- Variation of the actual unit-speed planar curve on any real interval,
including both endpoints.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem unitCircle_interval_variation {a b : ℝ} (hab : a ≤ b) :
    eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a) := by
  rw [planar_eVariationOn_eq_lintegral_norm_deriv hab
    (hasIntervalIntegralControlOn_const_of_lipschitzOnWith unitCircle_lipschitz.lipschitzOnWith),
    unitCircle_speed_integral]

/-- The parameter variation and the actual speed integral both equal
three times pi on the closed example interval.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_parameter_length :
    eVariationOn γ threeHalfCircleDomain = ENNReal.ofReal (3 * Real.pi) ∧
      (∫⁻ t in threeHalfCircleDomain, ENNReal.ofReal ‖deriv γ t‖) =
        ENNReal.ofReal (3 * Real.pi) := by
  unfold threeHalfCircleDomain
  rw [unitCircle_interval_variation (by positivity), unitCircle_speed_integral, sub_zero]
  exact ⟨rfl, rfl⟩

private theorem measure_union_pair_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NoAtoms μ] (S : Set X) (a b : X) : μ (S ∪ ({a, b} : Set X)) = μ S := by
  have hNull : μ ({a, b} : Set X) = 0 := ((finite_singleton b).insert a).countable.measure_zero μ
  have hUpper := measure_union_le (μ := μ) S ({a, b} : Set X)
  rw [hNull, add_zero] at hUpper
  exact le_antisymm hUpper (measure_mono subset_union_left)

private theorem unitCircle_openArc_area {a b : ℝ} (hab : a ≤ b) (hInj : InjOn γ (Icc a b)) :
    normalizedHausdorffMeasure 1 (γ '' Ioo a b) = ENNReal.ofReal (b - a) := by
  letI : NoAtoms (μH[1] : Measure 𝔼[2]) := noAtoms_hausdorff _ (by norm_num)
  have hClosed := hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn γ hab
    unitCircle_lipschitz.continuous.continuousOn hInj
  rw [← Ioo_union_both hab, image_union, image_pair, measure_union_pair_eq] at hClosed
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure, hClosed,
    Ioo_union_both hab, unitCircle_interval_variation hab]

private theorem unitCircle_injOn_first_semicircle : InjOn γ (Icc 0 Real.pi) := by
  have hSub : Icc (0 : ℝ) Real.pi ⊆ Ico 0 (2 * Real.pi) := by
    intro t ht
    exact ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  exact unit_circle_one_turn_injOn.mono hSub

private theorem unitCircle_injOn_second_semicircle : InjOn γ (Icc Real.pi (2 * Real.pi)) := by
  intro s hs t ht h
  have hs' : s - Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨sub_nonneg.2 hs.1, by linarith [hs.2]⟩
  have ht' : t - Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have hS := unitCircle_add_pi (s - Real.pi)
  have hT := unitCircle_add_pi (t - Real.pi)
  rw [sub_add_cancel] at hS hT
  have hEq := unitCircle_injOn_first_semicircle hs' ht'
    (neg_injective (hS.symm.trans (h.trans hT)))
  linarith only [hEq]

/-- Each open semicircle has one-dimensional Hausdorff length equal to pi
under the textbook normalization.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem unitSemicircles_area :
    normalizedHausdorffMeasure 1 openUpperUnitSemicircle = ENNReal.ofReal Real.pi ∧
      normalizedHausdorffMeasure 1 openLowerUnitSemicircle = ENNReal.ofReal Real.pi := by
  constructor
  · rw [← unitCircle_openUpper_image, unitCircle_openArc_area Real.pi_pos.le unitCircle_injOn_first_semicircle,
      sub_zero]
  · rw [← unitCircle_openLower_image,
      unitCircle_openArc_area (by linarith [Real.pi_pos]) unitCircle_injOn_second_semicircle,
      show 2 * Real.pi - Real.pi = Real.pi by ring]

/-- The two geometric endpoints have zero Hausdorff length.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem unitSemicircleEndpoints_area :
    normalizedHausdorffMeasure 1 unitSemicircleEndpoints = 0 := by
  letI : NoAtoms (μH[1] : Measure 𝔼[2]) := noAtoms_hausdorff _ (by norm_num)
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
  exact ((finite_singleton (γ Real.pi)).insert (γ 0)).countable.measure_zero _

private theorem unitCircle_verticalCoordinate_measurable : Measurable (fun z : 𝔼[2] => z 1) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).continuous.measurable

private theorem openUpperUnitSemicircle_measurable : MeasurableSet openUpperUnitSemicircle :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (measurableSet_Ioi.preimage unitCircle_verticalCoordinate_measurable)

private theorem openLowerUnitSemicircle_measurable : MeasurableSet openLowerUnitSemicircle :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (measurableSet_Iio.preimage unitCircle_verticalCoordinate_measurable)

private theorem unitSemicircles_disjoint : Disjoint openUpperUnitSemicircle openLowerUnitSemicircle :=
  disjoint_left.2 fun _ h₁ h₂ => h₁.2.not_gt h₂.2

/-- The image of the actual once-and-a-half excursion is counted only
once by Hausdorff measure and has circumference two pi.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_image_area :
    normalizedHausdorffMeasure 1 (γ '' threeHalfCircleDomain) = ENNReal.ofReal (2 * Real.pi) := by
  let μ : Measure 𝔼[2] := normalizedHausdorffMeasure 1
  have hUnion : μ ((openUpperUnitSemicircle ∪ openLowerUnitSemicircle) ∪ unitSemicircleEndpoints) =
      μ (openUpperUnitSemicircle ∪ openLowerUnitSemicircle) := by
    have hUpper := measure_union_le (μ := μ) (openUpperUnitSemicircle ∪ openLowerUnitSemicircle)
      unitSemicircleEndpoints
    change μ _ ≤ μ _ + normalizedHausdorffMeasure 1 unitSemicircleEndpoints at hUpper
    rw [unitSemicircleEndpoints_area, add_zero] at hUpper
    exact le_antisymm hUpper (measure_mono subset_union_left)
  rw [threeHalfCircle_image_decomposition, hUnion,
    measure_union unitSemicircles_disjoint openLowerUnitSemicircle_measurable,
    unitSemicircles_area.1, unitSemicircles_area.2, ← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le,
    ← two_mul]

private theorem threeHalfCircleMultiplicity_outside {z : 𝔼[2]} (hz : z ∉ γ '' threeHalfCircleDomain) :
    threeHalfCircleMultiplicity z = 0 := by
  have hFiber : threeHalfCircleFiber z = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro t ⟨ht, he⟩
    exact hz ⟨t, ht, he⟩
  simp [threeHalfCircleMultiplicity, hFiber]

/-- The actual ambient integral of the fiber count is two upper
contributions of length pi and one lower contribution of length pi.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircleMultiplicity_integral :
    (∫⁻ z, threeHalfCircleMultiplicity z ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2])) =
      ENNReal.ofReal (3 * Real.pi) := by
  let μ : Measure 𝔼[2] := normalizedHausdorffMeasure 1
  let u := openUpperUnitSemicircle.indicator (fun _ => (2 : ℝ≥0∞))
  let l := openLowerUnitSemicircle.indicator (fun _ => (1 : ℝ≥0∞))
  have hAE : threeHalfCircleMultiplicity =ᵐ[μ] fun z => u z + l z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 unitSemicircleEndpoints_area] with z hz
    by_cases hu : z ∈ openUpperUnitSemicircle
    · have hl : z ∉ openLowerUnitSemicircle := fun h => disjoint_left.1 unitSemicircles_disjoint hu h
      simp [u, l, hu, hl, threeHalfCircleMultiplicity_upper hu]
    · by_cases hl : z ∈ openLowerUnitSemicircle
      · simp [u, l, hu, hl, threeHalfCircleMultiplicity_lower hl]
      · have hOutside : z ∉ γ '' threeHalfCircleDomain := by
          rw [threeHalfCircle_image_decomposition, mem_union, mem_union]
          exact fun h => h.elim (fun h' => h'.elim hu hl) hz
        simp [u, l, hu, hl, threeHalfCircleMultiplicity_outside hOutside]
  rw [lintegral_congr_ae hAE,
    lintegral_add_left (measurable_const.indicator openUpperUnitSemicircle_measurable)]
  simp only [l, lintegral_indicator_const openUpperUnitSemicircle_measurable,
    lintegral_indicator_const openLowerUnitSemicircle_measurable, one_mul]
  change 2 * normalizedHausdorffMeasure 1 openUpperUnitSemicircle +
    normalizedHausdorffMeasure 1 openLowerUnitSemicircle = _
  rw [unitSemicircles_area.1, unitSemicircles_area.2]
  calc
    _ = ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal Real.pi := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) Real.pi_pos.le, show 2 * Real.pi + Real.pi = 3 * Real.pi by ring]

/-- The two sides of the curve area identity for the actual closed
once-and-a-half excursion.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_area_identity :
    (∫⁻ t in threeHalfCircleDomain, ENNReal.ofReal ‖deriv γ t‖) =
      ∫⁻ z, threeHalfCircleMultiplicity z ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2]) :=
  threeHalfCircle_parameter_length.2.trans threeHalfCircleMultiplicity_integral.symm

end MathLibrary.GeometricMeasureTheory
