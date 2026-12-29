import MathLibrary.GeometricMeasureTheory.CompactTransportLipschitzFlatLower.CompactTransportCompactLipschitzTests
import MathLibrary.GeometricMeasureTheory.CompactTransportLipschitzFlatLower.CompactTransportLipschitzMollification
import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSmoothFlatLower
import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportMeasureCurrents

/-! # Every bounded Lipschitz test is bounded by the Euclidean flat norm -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Distributions

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem abs_integral_sub_le_of_bound (μ : Measure s) [IsFiniteMeasure μ]
    {u v : s → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    {δ : ℝ} (hBound : ∀ x, |u x - v x| ≤ δ) :
    |(∫ x, u x ∂μ) - ∫ x, v x ∂μ| ≤ δ * μ.real univ := by
  rw [← integral_sub hu hv, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => u x - v x) (C := δ)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hBound x)

omit [FiniteDimensional ℝ E] in
private theorem ofReal_signed_test_le_flat_of_smooth_approximation (hs : IsCompact s)
    (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {L : ℝ} (hL : 0 < L)
    {g : E → ℝ} (hg : Continuous g)
    (hApprox : ∀ δ > 0, ∃ φ : EuclideanZeroTest E, (∀ x, |φ x| ≤ 1) ∧
      (∀ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ≤ L) ∧ (∀ x : s, |φ x - g x| ≤ δ)) :
    ENNReal.ofReal ((∫ x : s, g x ∂μ) - ∫ x : s, g x ∂ν) ≤
      euclideanScaledFlatNorm L (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let T := compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν
  let F := euclideanScaledFlatNorm L T
  have hCompact : IsCompactFiniteEuclideanCurrent T :=
    compact_transport_measure_current_sub_isCompactFinite μ ν hs
  have hFinite : F ≠ ⊤ :=
    ((euclidean_scaled_flat_norm_le_mass hCompact L).trans_lt (lt_top_iff_ne_top.mpr hCompact.2)).ne
  apply (ENNReal.ofReal_le_iff_le_toReal hFinite).mpr
  refine le_of_forall_pos_le_add fun η hη => ?_
  let B := μ.real univ + ν.real univ
  have hB : 0 ≤ B := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let δ := η / (B + 1)
  have hDen : 0 < B + 1 := by linarith only [hB]
  have hδ : 0 < δ := div_pos hη hDen
  have hBudget : δ * B ≤ η := by
    calc
      _ ≤ δ * (B + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by dsimp [δ]; field_simp
  obtain ⟨φ, hφBound, hφLip, hφClose⟩ := hApprox δ hδ
  have hEval : T φ ≤ F.toReal :=
    (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hFinite).mp
      (ofReal_abs_euclidean_current_apply_le_scaled_flat_norm hL T φ hφBound hφLip))
  have hEval' : (∫ x : s, φ x ∂μ) - (∫ x : s, φ x ∂ν) ≤ F.toReal := by
    simpa only [T, ContinuousLinearMap.sub_apply, compact_transport_measure_current_apply] using hEval
  have integrableRestrict (m : Measure s) [IsFiniteMeasure m] {f : E → ℝ} (hf : Continuous f) :
      Integrable (fun x : s => f x) m := by
    have h := (hf.comp continuous_subtype_val).continuousOn.integrableOn_compact
      (μ := m) (isCompact_univ : IsCompact (univ : Set s))
    rwa [integrableOn_univ] at h
  have hμ := abs_integral_sub_le_of_bound μ (integrableRestrict μ hg)
    (integrableRestrict μ φ.contDiff.continuous) (fun x => by simpa only [abs_sub_comm] using hφClose x)
  have hν := abs_integral_sub_le_of_bound ν (integrableRestrict ν hg)
    (integrableRestrict ν φ.contDiff.continuous) (fun x => by simpa only [abs_sub_comm] using hφClose x)
  have hν' := (abs_le.mp hν).1
  have hμ' := (abs_le.mp hμ).2
  have hSum : δ * μ.real univ + δ * ν.real univ ≤ η := by
    simpa only [B, mul_add] using hBudget
  linarith only [hEval', hμ', hν', hSum]

/-- The original bounded Lipschitz tests give lower bounds on the flat norm
of the genuine compactly carried measure current. -/
theorem ofReal_compact_transport_lipschitz_test_le_flat_norm (hs : IsCompact s)
    (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {L : ℝ≥0} (hL : 0 < L)
    {g : E → ℝ} (hg : LipschitzWith L g) (hBound : ∀ x, |g x| ≤ 1) :
    ENNReal.ofReal ((∫ x : s, g x ∂μ) - ∫ x : s, g x ∂ν) ≤
      euclideanScaledFlatNorm L (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) := by
  obtain ⟨h, hSupport, hhLip, hhBound, hAgree⟩ :=
    exists_compactSupport_bounded_lipschitz_eqOn hs hL hg hBound
  refine ofReal_signed_test_le_flat_of_smooth_approximation hs μ ν
    (NNReal.coe_pos.mpr hL) hg.continuous fun δ hδ => ?_
  obtain ⟨φ, hφBound, hφLip, hClose⟩ := exists_euclideanZeroTest_of_bounded_lipschitz
    hSupport hhLip hhBound hδ
  exact ⟨φ, hφBound, hφLip, fun x => by simpa only [hAgree x.property] using hClose (x : E)⟩

end MathLibrary.GeometricMeasureTheory
