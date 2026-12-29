import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableCurvePartition
import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableTangentCone
import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableBlowupTransfer

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H₁" => Measure.hausdorffMeasure 1

/-- The density, unique approximate tangent, and all continuous compactly
supported tests at a single point of the original set. -/
def RectifiableDensityAndTangentAt {n : ℕ} (E : Set 𝔼[n]) (x : 𝔼[n]) : Prop :=
  ∃ L : Submodule ℝ 𝔼[n], IsApproximateTangentLine E x L ∧
    (∀ M, IsApproximateTangentLine E x M → M = L) ∧
    Tendsto (rectifiableLengthDensity E x) (𝓝[>] 0) (𝓝 1) ∧
    ∀ φ : 𝔼[n] → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun r : ℝ => (∫ y in E, φ (r⁻¹ • (y-x)) ∂(H₁ : Measure 𝔼[n])) / r)
        (𝓝[>] 0) (𝓝 (∫ z in (L : Set 𝔼[n]), φ z ∂(H₁ : Measure 𝔼[n])))

private theorem ae_density_and_tangent_on_piece {n : ℕ} {E : Set 𝔼[n]}
    [IsFiniteMeasureOnCompacts ((H₁ : Measure 𝔼[n]).restrict E)]
    (P : RectifiableCurvePartition E) (i : ℕ) :
    ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict (P.image i)), RectifiableDensityAndTangentAt E x := by
  let G := P.image i
  let μ := (H₁ : Measure 𝔼[n]).restrict E
  let η := (H₁ : Measure 𝔼[n]).restrict G
  let ν := (H₁ : Measure 𝔼[n]).restrict (E \ G)
  have hG : MeasurableSet G := P.image_measurableSet i
  have hGE : G ⊆ E := P.subset_rectifiable i
  have hη : μ.restrict G = η := by
    rw [show μ = (H₁ : Measure 𝔼[n]).restrict E from rfl,
      Measure.restrict_restrict hG, inter_eq_left.mpr hGE]
  have hν : μ.restrict Gᶜ = ν := by
    rw [show μ = (H₁ : Measure 𝔼[n]).restrict E from rfl, Measure.restrict_restrict hG.compl]
    exact congrArg (H₁ : Measure 𝔼[n]).restrict (inter_comm Gᶜ E)
  have hAdd : μ = η + ν := by
    rw [← hη, ← hν, Measure.restrict_add_restrict_compl hG]
  letI : IsFiniteMeasureOnCompacts η := by rw [← hη]; infer_instance
  letI : IsFiniteMeasureOnCompacts ν := by rw [← hν]; infer_instance
  filter_upwards [(P.piece i).ae_one_piece_blowup, P.ae_off_piece_ball_real_div i]
    with x hx hOff
  obtain ⟨t, ht, hPoint, hPieceDensity, hPieceCone, hPieceTests⟩ := hx
  let L := curveTangentLine (deriv (P.curve i) t)
  have hInside := P.domain_subset_open i ht
  have hDim : Module.finrank ℝ L = 1 := finrank_span_singleton ((P.piece i).speed_ne_zero ht hInside)
  have hMass {r : ℝ} {S : Set 𝔼[n]} (hS : S ⊆ ball x r) : μ.real S = η.real S + ν.real S := by
    have hηFin : η S ≠ ∞ := ((measure_mono hS).trans_lt measure_ball_lt_top).ne
    have hνFin : ν S ≠ ∞ := ((measure_mono hS).trans_lt measure_ball_lt_top).ne
    simp only [measureReal_def, hAdd, Measure.add_apply, ENNReal.toReal_add hηFin hνFin]
  have hLocal : Tendsto (fun r : ℝ => η.real (ball x r) / (2*r)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [η, G, RectifiableCurvePartition.image, measureReal_restrict_apply measurableSet_ball,
      measureReal_def, inter_comm] using hPieceDensity
  have hDensity : Tendsto (rectifiableLengthDensity E x) (𝓝[>] 0) (𝓝 1) := by
    have hScaled : Tendsto (fun r : ℝ => (ν.real (ball x r) / r) / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_div] using hOff.div_const (2 : ℝ)
    refine (show Tendsto (fun r : ℝ => η.real (ball x r) / (2*r) + (ν.real (ball x r) / r) / 2)
      (𝓝[>] 0) (𝓝 1) by simpa only [add_zero] using hLocal.add hScaled).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    change _ = μ.real (ball x r) / (2*r)
    rw [hMass (subset_rfl : ball x r ⊆ ball x r)]
    have hr' : 0 < r := hr
    field_simp
  have hTangent : IsApproximateTangentLine E x L := by
    refine ⟨hDim, ?_, ?_⟩
    · rw [hDensity.liminf_eq]
      exact zero_lt_one
    · intro α hα _
      let C := rectifiableTangentCone x L α
      have hEventually : ∀ᶠ r in 𝓝[>] (0 : ℝ), G ∩ ball x r ⊆ C := hPieceCone α hα
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOff
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
        exact div_nonneg measureReal_nonneg (show 0 ≤ r from hr.le)
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hEventually] with r hr hC
        have hZero : η.real (ball x r \ C) = 0 := by
          have hEmpty : (ball x r \ C) ∩ G = ∅ := eq_empty_iff_forall_notMem.mpr
            fun y hy => hy.1.2 (hC ⟨hy.2, hy.1.1⟩)
          change ((H₁ : Measure 𝔼[n]).restrict G).real (ball x r \ C) = 0
          rw [measureReal_restrict_apply' hG, hEmpty, measureReal_empty]
        change μ.real (ball x r \ C) / r ≤ ν.real (ball x r) / r
        rw [hMass diff_subset, hZero, zero_add]
        exact div_le_div_of_nonneg_right (measureReal_mono diff_subset measure_ball_ne_top) (show 0 ≤ r from hr.le)
  refine ⟨L, hTangent, fun M hM => approximateTangentLine_unique (fun _ _ => measure_ball_ne_top) hM hTangent,
    hDensity, ?_⟩
  intro φ hφ hComp
  change Tendsto (fun r : ℝ => (∫ y, φ (r⁻¹ • (y-x)) ∂μ) / r) (𝓝[>] 0) _
  rw [hAdd]
  exact tendsto_rescaled_test_add η ν x hOff hφ hComp (hPieceTests φ hφ hComp)

/-- The original locally finite Borel countably rectifiable set has the
claimed density, unique approximate tangent, and all stated test limits at
Hausdorff-almost every one of its points.

Math Workspace anchor: h-05a9a0a60e91de23
-/
theorem rectifiable_ae_density_and_tangent {n : ℕ} {E : Set 𝔼[n]} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hFinite : ∀ K : Set 𝔼[n], IsCompact K → (H₁ : Measure 𝔼[n]) (E ∩ K) < ∞) :
    ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict E), RectifiableDensityAndTangentAt E x := by
  letI : IsFiniteMeasureOnCompacts ((H₁ : Measure 𝔼[n]).restrict E) :=
    ⟨fun K hK => by rw [Measure.restrict_apply hK.measurableSet, inter_comm]; exact hFinite K hK⟩
  obtain ⟨P⟩ := rectifiable_has_disjoint_curve_partition hE hRect
  have hSubset : (⋃ i, P.image i) ⊆ E := iUnion_subset P.subset_rectifiable
  have hSame : E =ᵐ[(H₁ : Measure 𝔼[n])] (⋃ i, P.image i) :=
    ae_eq_set.mpr ⟨P.complement_null, by rw [diff_eq_empty.mpr hSubset, measure_empty]⟩
  rw [Measure.restrict_congr_set hSame, ae_restrict_iUnion_iff]
  exact ae_density_and_tangent_on_piece P

end MathLibrary.GeometricMeasureTheory
