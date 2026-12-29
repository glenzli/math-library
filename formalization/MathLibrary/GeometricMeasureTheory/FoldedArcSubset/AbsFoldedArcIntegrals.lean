import MathLibrary.GeometricMeasureTheory.FoldedArcSubset.AbsFoldedArcFibers
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "Times" => Icc (-1 : ℝ) 1
local notation "orderedTimes" => (by norm_num : (-1 : ℝ) ≤ 1)

/-- The exact Lebesgue mass of the source parameter set. -/
theorem volume_absFoldedArcParameterSet :
    (volume : Measure ℝ) absFoldedArcParameterSet = ENNReal.ofReal (3 / 2) := by
  have hDisjoint : Disjoint (Icc (-1 : ℝ) 0) (Icc (1 / 4 : ℝ) (3 / 4)) := by
    apply disjoint_left.mpr
    intro t ht hs
    linarith [ht.2, hs.1]
  rw [absFoldedArcParameterSet, measure_union hDisjoint measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 0 - (-1)) (by norm_num : (0 : ℝ) ≤ 3 / 4 - 1 / 4)]
  norm_num

private noncomputable def foldedArcAxis : ℝ →ₗᵢ[ℝ] Plane :=
  LinearIsometry.toSpanSingleton ℝ Plane (v := EuclideanSpace.single 0 1) (by simp)

private theorem foldedArcAxis_single (x : ℝ) : foldedArcAxis x = EuclideanSpace.single 0 x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [foldedArcAxis, PiLp.smul_apply]

private theorem absFoldedArc_speed_one_at_interior {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hNe : t ≠ 0) :
    closedCurveSpeed orderedTimes absFoldedArc t = 1 := by
  rw [closedCurveSpeed_eq_norm_deriv_of_mem_Ioo orderedTimes absFoldedArc ht]
  have hLocal : ∀ᶠ x in 𝓝 t, x ∈ Times := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hEq : IccExtend orderedTimes absFoldedArc =ᶠ[𝓝 t] fun x => foldedArcAxis |x| := by
    filter_upwards [hLocal] with x hx
    rw [Set.IccExtend_of_mem orderedTimes absFoldedArc hx]
    exact (foldedArcAxis_single |x|).symm
  rw [hEq.deriv_eq]
  have hDeriv : HasDerivAt (fun x : ℝ => foldedArcAxis |x|) (foldedArcAxis (SignType.sign t : ℝ)) t :=
    (foldedArcAxis.toContinuousLinearMap.hasFDerivAt (x := |t|)).comp_hasDerivAt t (hasDerivAt_abs hNe)
  rw [hDeriv.deriv, LinearIsometry.norm_map]
  rcases lt_or_gt_of_ne hNe with hNeg | hPos
  · simp [sign_neg hNeg]
  · simp [sign_pos hPos]

/-- The genuine speed on the selected parameters is one almost everywhere.

Math Workspace anchor: h-30fef0670e3d4552
-/
theorem absFoldedArc_speed_one_ae :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict absFoldedArcParameterSet), closedCurveSpeed orderedTimes absFoldedArc t = 1 := by
  have hDomain : Ioo (-1 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Times := Ioo_ae_eq_Icc
  have hNotZero : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  filter_upwards [ae_restrict_mem measurableSet_absFoldedArcParameterSet,
    ae_restrict_of_ae hDomain, ae_restrict_of_ae hNotZero] with t ht hInside hNe
  exact absFoldedArc_speed_one_at_interior (hInside.mpr (absFoldedArc_parameter_subset_interval ht)) hNe

/-- Both sides of the actual area formula have the exact value three halves on the selected parameters.

Math Workspace anchor: h-2e2cc42ca2193696
-/
theorem absFoldedArc_integrals :
    (∫ t in absFoldedArcParameterSet, closedCurveSpeed orderedTimes absFoldedArc t) = 3 / 2 ∧
    (∫⁻ y, absFoldedArcMultiplicity y ∂(Measure.hausdorffMeasure 1)) = ENNReal.ofReal (3 / 2) := by
  constructor
  · rw [integral_congr_ae absFoldedArc_speed_one_ae, setIntegral_const, measureReal_def,
      volume_absFoldedArcParameterSet, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, mul_one]
  · obtain ⟨hFull, hDouble⟩ := measurableSet_absFoldedArcImages
    obtain ⟨hLength, hLengthDouble⟩ := absFoldedArc_segment_lengths
    rw [absFoldedArc_image_eq] at hLength
    simp_rw [absFoldedArc_multiplicity_indicators]
    rw [lintegral_add_left (measurable_const.indicator hFull), lintegral_indicator_const hFull,
      lintegral_indicator_const hDouble, one_mul, one_mul, hLength, hLengthDouble,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num

end MathLibrary.GeometricMeasureTheory
