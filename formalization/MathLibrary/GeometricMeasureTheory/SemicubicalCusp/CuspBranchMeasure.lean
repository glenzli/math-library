import MathLibrary.GeometricMeasureTheory.SemicubicalCusp.CuspGeometry
import MathLibrary.GeometricMeasureTheory.SemicubicalCusp.CuspMeasureTools
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "H₁" => Measure.hausdorffMeasure 1

theorem cuspSpeed_continuous : Continuous cuspSpeed :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id))

private theorem cuspBranch_injective (σ : ℝ) : Injective (cuspBranch σ) :=
  fun _ _ h => congrArg (fun z : Plane => z 0) h

/-- Hausdorff length on either actual branch is the pushforward of the
parameter interval with its true speed as density. -/
theorem cuspBranch_length_measure {σ : ℝ} (hσ : |σ| = 1) :
    Measure.map (cuspBranch σ) (((volume : Measure ℝ).restrict (Icc 0 1)).withDensity
      (fun s => ENNReal.ofReal (cuspSpeed s))) =
    (H₁ : Measure Plane).restrict (cuspBranch σ '' Icc 0 1) := by
  apply (cuspBranch_piece σ hσ).map_restrict_weight_eq_image_length
  have hAway := (countable_singleton (0 : ℝ)).ae_notMem (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1)), ae_restrict_of_ae hAway]
    with s hs hNonzero
  exact cuspBranch_deriv_norm hσ (lt_of_le_of_ne hs.1 (fun h => hNonzero (mem_singleton_iff.mpr h.symm)))

/-- The Hausdorff length of the image of an arbitrary Borel subset of either branch's interval. -/
theorem cuspBranch_parameter_length {σ : ℝ} (hσ : |σ| = 1) {S : Set ℝ} (hS : MeasurableSet S)
    (hSub : S ⊆ Icc 0 1) : (H₁ : Measure Plane) (cuspBranch σ '' S) = ENNReal.ofReal (∫ s in S, cuspSpeed s) := by
  have hImage : MeasurableSet (cuspBranch σ '' S) :=
    hS.image_of_continuousOn_injOn (cuspBranch_continuous σ).continuousOn (cuspBranch_injective σ).injOn
  have hMap := congrArg (fun μ : Measure Plane => μ (cuspBranch σ '' S)) (cuspBranch_length_measure hσ)
  change (Measure.map (cuspBranch σ) (((volume : Measure ℝ).restrict (Icc 0 1)).withDensity
    (fun s => ENNReal.ofReal (cuspSpeed s)))) (cuspBranch σ '' S) =
     ((H₁ : Measure Plane).restrict (cuspBranch σ '' Icc 0 1)) (cuspBranch σ '' S) at hMap
  rw [Measure.map_apply (cuspBranch_continuous σ).measurable hImage, preimage_image_eq _ (cuspBranch_injective σ),
    withDensity_apply _ hS, Measure.restrict_restrict hS, inter_eq_left.mpr hSub,
    Measure.restrict_apply hImage, inter_eq_left.mpr (image_mono hSub)] at hMap
  have hInt : Integrable cuspSpeed ((volume : Measure ℝ).restrict S) :=
    (cuspSpeed_continuous.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ))
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set hSub
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => Real.sqrt_nonneg _)] at hMap
  exact hMap.symm

/-- Both signed branch measures are finite. -/
theorem cuspBranch_length_finite {σ : ℝ} (hσ : |σ| = 1) :
    IsFiniteMeasure ((H₁ : Measure Plane).restrict (cuspBranch σ '' Icc 0 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, cuspBranch_parameter_length hσ measurableSet_Icc Subset.rfl]
  exact ENNReal.ofReal_lt_top

/-- The actual cusp length measure is the sum of the two branch measures;
the single common origin is Hausdorff-null. -/
theorem cusp_length_add_branches :
    (H₁ : Measure Plane).restrict cuspImage =
      (H₁ : Measure Plane).restrict (cuspBranch 1 '' Icc 0 1) +
        (H₁ : Measure Plane).restrict (cuspBranch (-1) '' Icc 0 1) := by
  letI : NoAtoms (H₁ : Measure Plane) := Measure.noAtoms_hausdorff _ (by norm_num)
  have hInter : (H₁ : Measure Plane) ((cuspBranch 1 '' Icc 0 1) ∩ (cuspBranch (-1) '' Icc 0 1)) = 0 := by
    rw [cuspBranch_images_inter, measure_singleton]
  have hMeas := (cuspBranch_piece (-1) (by norm_num)).image_measurableSet
  rw [cuspImage_eq_union]
  exact Measure.restrict_union₀ (show AEDisjoint (H₁ : Measure Plane) _ _ from hInter) hMeas.nullMeasurableSet

/-- The explicit one-branch scaled formula appearing in the paired solution. -/
theorem cuspBranch_scaled_test_formula {σ r : ℝ} (hσ : |σ| = 1) (hr : 0 < r)
    {φ : Plane → ℝ} (hφ : Continuous φ) :
    (∫ y in cuspBranch σ '' Icc 0 1, φ (r⁻¹ • y) ∂(H₁ : Measure Plane)) / r =
      ∫ u in Icc (0 : ℝ) r⁻¹,
        φ (WithLp.toLp 2 ![u, σ * (Real.sqrt r * (u * Real.sqrt u))]) *
          Real.sqrt (1 + (9 / 4) * (r * u)) := by
  have hCont : Continuous (fun y : Plane => φ (r⁻¹ • y)) := hφ.comp (continuous_const.smul continuous_id)
  rw [← cuspBranch_length_measure hσ,
    integral_map_of_stronglyMeasurable (cuspBranch_continuous σ).measurable hCont.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul cuspSpeed_continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hSpeed (s : ℝ) : (ENNReal.ofReal (cuspSpeed s)).toReal = cuspSpeed s :=
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  simp_rw [hSpeed, smul_eq_mul]
  rw [integral_Icc_unit_div_eq_rescale _ hr]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  have hCoordinates : r⁻¹ • cuspBranch σ (r*u) = WithLp.toLp 2 ![u, σ * (Real.sqrt r * (u * Real.sqrt u))] := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change r⁻¹ * (r*u) = u
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    · change r⁻¹ * (σ * ((r*u) * Real.sqrt (r*u))) = σ * (Real.sqrt r * (u * Real.sqrt u))
      rw [Real.sqrt_mul hr.le]
      field_simp
  change cuspSpeed (r*u) * φ (r⁻¹ • cuspBranch σ (r*u)) =
    φ (WithLp.toLp 2 ![u, σ * (Real.sqrt r * (u * Real.sqrt u))]) * Real.sqrt (1 + (9/4) * (r*u))
  rw [hCoordinates, cuspSpeed, mul_comm]

end MathLibrary.GeometricMeasureTheory
