import MathLibrary.GeometricMeasureTheory.WeightedThreeHalfCircle.WeightedThreeHalfCircleFibers
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis Filter MeasureTheory Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "γ" => unit_circle_parametrization

private theorem closedThreeHalfCircle_lipschitz : LipschitzWith 1 closedThreeHalfCircle := by
  have hGlobal : LipschitzWith 1 γ :=
    lipschitzWith_of_nnnorm_deriv_le (fun t => (threeHalfCircle_hasDerivAt t).differentiableAt)
      (fun t => by exact_mod_cast (threeHalfCircle_speed t).le)
  have hInclusion : LipschitzWith 1 (Subtype.val : threeHalfCircleDomain → ℝ) :=
    isometry_subtype_coe.lipschitz
  simpa only [mul_one] using hGlobal.comp hInclusion

private theorem closedThreeHalfCircleSpeed_eq
    (hab : (0 : ℝ) ≤ 3 * Real.pi) {t : ℝ} (ht : t ∈ threeHalfCircleDomain) :
    closedCurveSpeed hab closedThreeHalfCircle t = ‖deriv γ t‖ := by
  have hEq : EqOn (IccExtend hab closedThreeHalfCircle) γ (Icc 0 (3 * Real.pi)) :=
    fun x hx => IccExtend_of_mem hab closedThreeHalfCircle hx
  rw [closedCurveSpeed, derivWithin_congr hEq (hEq ht),
    (threeHalfCircle_hasDerivAt t).differentiableAt.derivWithin (uniqueDiffOn_Icc (by positivity) t ht)]

/-- The two sides are the actual weighted area identity of this Lipschitz
curve; the ambient derivative agrees with its derivative within the
closed interval.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircle_area_identity :
    AEMeasurable weightedThreeHalfCircleDensity (normalizedHausdorffMeasure 1 : Measure 𝔼[2]) ∧
      (∫⁻ t in threeHalfCircleDomain, threeHalfCircleWeight t * ENNReal.ofReal ‖deriv γ t‖) =
        ∫⁻ z, weightedThreeHalfCircleDensity z ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2]) := by
  have hab : (0 : ℝ) ≤ 3 * Real.pi := by positivity
  obtain ⟨hMeas, hArea⟩ := lipschitz_curve_area_formula_Icc_weighted hab closedThreeHalfCircle_lipschitz
    (A := threeHalfCircleDomain) measurableSet_Icc subset_rfl threeHalfCircleWeight_measurable
  have hSource :
      (∫⁻ t in threeHalfCircleDomain, threeHalfCircleWeight t *
        ENNReal.ofReal (closedCurveSpeed hab closedThreeHalfCircle t)) =
      ∫⁻ t in threeHalfCircleDomain, threeHalfCircleWeight t * ENNReal.ofReal ‖deriv γ t‖ :=
    setLIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [closedThreeHalfCircleSpeed_eq hab ht])
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
  exact ⟨hMeas, hSource.symm.trans hArea⟩

/-- On the parameter side the first turn contributes four pi and the
last half-turn contributes pi.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircle_parameter_parts :
    (∫⁻ t in Ico 0 (2 * Real.pi), threeHalfCircleWeight t * ENNReal.ofReal ‖deriv γ t‖) =
      ENNReal.ofReal (4 * Real.pi) ∧
    (∫⁻ t in Icc (2 * Real.pi) (3 * Real.pi), threeHalfCircleWeight t * ENNReal.ofReal ‖deriv γ t‖) =
      ENNReal.ofReal Real.pi := by
  constructor
  · have hEq : EqOn (fun t => threeHalfCircleWeight t * ENNReal.ofReal ‖deriv γ t‖)
        (fun _ => (2 : ℝ≥0∞)) (Ico 0 (2 * Real.pi)) := by
      intro t ht
      simp [threeHalfCircleWeight, ht.2, threeHalfCircle_speed]
    rw [setLIntegral_congr_fun measurableSet_Ico hEq, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ico, sub_zero]
    calc
      _ = ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (2 * Real.pi) := by norm_num
      _ = ENNReal.ofReal (2 * (2 * Real.pi)) := (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
      _ = _ := by rw [show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring]
  · have hEq : EqOn (fun t => threeHalfCircleWeight t * ENNReal.ofReal ‖deriv γ t‖)
        (fun _ => (1 : ℝ≥0∞)) (Icc (2 * Real.pi) (3 * Real.pi)) := by
      intro t ht
      simp [threeHalfCircleWeight, ht.1.not_gt, threeHalfCircle_speed]
    rw [setLIntegral_congr_fun measurableSet_Icc hEq, lintegral_const, Measure.restrict_apply_univ,
      one_mul, Real.volume_Icc, show 3 * Real.pi - 2 * Real.pi = Real.pi by ring]

/-- The actual weighted integral of the speed on the whole closed
parameter interval is five pi.

Math Workspace anchor: h-9e2fbd708b9506f4
-/
theorem weightedThreeHalfCircle_parameter_integral :
    (∫⁻ t in threeHalfCircleDomain, threeHalfCircleWeight t * ENNReal.ofReal ‖deriv γ t‖) =
      ENNReal.ofReal (5 * Real.pi) := by
  have hSplit : Ico 0 (2 * Real.pi) ∪ Icc (2 * Real.pi) (3 * Real.pi) = threeHalfCircleDomain :=
    Ico_union_Icc_eq_Icc (by positivity) (by linarith [Real.pi_pos])
  have hDisjoint : Disjoint (Ico 0 (2 * Real.pi)) (Icc (2 * Real.pi) (3 * Real.pi)) :=
    disjoint_left.2 fun _ h₁ h₂ => h₁.2.not_ge h₂.1
  rw [← hSplit, lintegral_union measurableSet_Icc hDisjoint,
    weightedThreeHalfCircle_parameter_parts.1, weightedThreeHalfCircle_parameter_parts.2,
    ← ENNReal.ofReal_add (by positivity) Real.pi_pos.le, show 4 * Real.pi + Real.pi = 5 * Real.pi by ring]

private theorem weightedCircle_verticalCoordinate_measurable :
    Measurable (fun z : 𝔼[2] => z 1) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).continuous.measurable

private theorem weightedCircle_upper_measurable : MeasurableSet openUpperUnitSemicircle :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (measurableSet_Ioi.preimage weightedCircle_verticalCoordinate_measurable)

private theorem weightedCircle_lower_measurable : MeasurableSet openLowerUnitSemicircle :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (measurableSet_Iio.preimage weightedCircle_verticalCoordinate_measurable)

/-- The upper semicircle contributes three pi and the lower semicircle
contributes two pi to the actual image-side integral.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircle_image_parts :
    (∫⁻ z in openUpperUnitSemicircle, weightedThreeHalfCircleDensity z
      ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2])) = ENNReal.ofReal (3 * Real.pi) ∧
    (∫⁻ z in openLowerUnitSemicircle, weightedThreeHalfCircleDensity z
      ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2])) = ENNReal.ofReal (2 * Real.pi) := by
  constructor
  · rw [setLIntegral_congr_fun weightedCircle_upper_measurable (fun _ hz => weightedThreeHalfCircleDensity_upper hz),
      lintegral_const, Measure.restrict_apply_univ, unitSemicircles_area.1,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  · rw [setLIntegral_congr_fun weightedCircle_lower_measurable (fun _ hz => weightedThreeHalfCircleDensity_lower hz),
      lintegral_const, Measure.restrict_apply_univ, unitSemicircles_area.2,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Values assigned at the two geometric endpoints have no effect on the
image-side integral.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircle_image_integral_congr_endpoints {v : 𝔼[2] → ℝ≥0∞}
    (hv : EqOn v weightedThreeHalfCircleDensity unitSemicircleEndpointsᶜ) :
    (∫⁻ z, v z ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2])) =
      ∫⁻ z, weightedThreeHalfCircleDensity z ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2]) := by
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 unitSemicircleEndpoints_area] with z hz
  exact hv hz

/-- The image-side weighted integral is five pi, by its two independently
computed open semicircle contributions.

Math Workspace anchor: h-9e2fbd708b9506f4
-/
theorem weightedThreeHalfCircle_image_integral :
    (∫⁻ z, weightedThreeHalfCircleDensity z ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2])) =
      ENNReal.ofReal (5 * Real.pi) := by
  let μ : Measure 𝔼[2] := normalizedHausdorffMeasure 1
  let u := openUpperUnitSemicircle.indicator weightedThreeHalfCircleDensity
  let l := openLowerUnitSemicircle.indicator weightedThreeHalfCircleDensity
  have hAE : weightedThreeHalfCircleDensity =ᵐ[μ] (fun z => u z + l z) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 unitSemicircleEndpoints_area] with z hz
    by_cases hu : z ∈ openUpperUnitSemicircle
    · have hl : z ∉ openLowerUnitSemicircle := fun h => hu.2.not_gt h.2
      simp [u, l, hu, hl]
    · by_cases hl : z ∈ openLowerUnitSemicircle
      · simp [u, l, hu, hl]
      · have hOutside : z ∉ γ '' threeHalfCircleDomain := by
          rw [threeHalfCircle_image_decomposition, mem_union, mem_union]
          exact fun h => h.elim (fun h' => h'.elim hu hl) hz
        simp [u, l, hu, hl, weightedThreeHalfCircleDensity_offImage hOutside]
  have hU : AEMeasurable u μ :=
    weightedThreeHalfCircle_area_identity.1.indicator weightedCircle_upper_measurable
  calc
    _ = ∫⁻ z, u z + l z ∂μ := lintegral_congr_ae hAE
    _ = (∫⁻ z in openUpperUnitSemicircle, weightedThreeHalfCircleDensity z ∂μ) +
        (∫⁻ z in openLowerUnitSemicircle, weightedThreeHalfCircleDensity z ∂μ) := by
      rw [lintegral_add_left' hU l]
      simp only [u, l, lintegral_indicator weightedCircle_upper_measurable,
        lintegral_indicator weightedCircle_lower_measurable]
    _ = _ := by
      rw [weightedThreeHalfCircle_image_parts.1, weightedThreeHalfCircle_image_parts.2,
        ← ENNReal.ofReal_add (by positivity) (by positivity), show 3 * Real.pi + 2 * Real.pi = 5 * Real.pi by ring]

end MathLibrary.GeometricMeasureTheory
