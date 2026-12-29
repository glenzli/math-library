import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableDensityAndTangent

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H₁" => Measure.hausdorffMeasure 1

private theorem approximate_tangent_of_subset {n : ℕ} {B E : Set 𝔼[n]} (hSub : B ⊆ E)
    {x : 𝔼[n]} (hLocal : ∀ K : Set 𝔼[n], IsCompact K → (H₁ : Measure 𝔼[n]) (E ∩ K) < ∞)
    (hDensity : Tendsto (rectifiableLengthDensity B x) (𝓝[>] 0) (𝓝 1))
    {L : Submodule ℝ 𝔼[n]} (hLine : IsApproximateTangentLine E x L) :
    IsApproximateTangentLine B x L := by
  let μ := (H₁ : Measure 𝔼[n]).restrict E
  let ν := (H₁ : Measure 𝔼[n]).restrict B
  have hMeasure : ν ≤ μ := Measure.restrict_mono hSub le_rfl
  refine ⟨hLine.1, ?_, ?_⟩
  · rw [hDensity.liminf_eq]
    exact zero_lt_one
  · intro α hα0 hα1
    let C := rectifiableTangentCone x L α
    have hTop : Tendsto (fun r : ℝ => μ.real (ball x r \ C) / r) (𝓝[>] 0) (𝓝 0) :=
      hLine.2.2 α hα0 hα1
    change Tendsto (fun r : ℝ => ν.real (ball x r \ C) / r) (𝓝[>] 0) (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
      exact div_nonneg measureReal_nonneg (show 0 ≤ r from hr.le)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
      have hBall : μ (ball x r) < ∞ := by
        change ((H₁ : Measure 𝔼[n]).restrict E) (ball x r) < ∞
        rw [Measure.restrict_apply measurableSet_ball, inter_comm]
        exact (measure_mono (inter_subset_inter_right E ball_subset_closedBall)).trans_lt
          (hLocal (closedBall x r) (isCompact_closedBall x r))
      have hFinite : μ (ball x r \ C) ≠ ∞ := ((measure_mono diff_subset).trans_lt hBall).ne
      apply div_le_div_of_nonneg_right _ (show 0 ≤ r from hr.le)
      exact ENNReal.toReal_mono hFinite (Measure.le_iff'.mp hMeasure _)

/-- Almost every common point has the same actual approximate tangent in
both locally finite rectifiable sets.

Math Workspace anchor: h-859bc97f78652aa0
-/
theorem rectifiable_intersection_ae_common_tangent {n : ℕ} {E F : Set 𝔼[n]}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hRectE : countablyEuclideanRectifiable 1 E) (hRectF : countablyEuclideanRectifiable 1 F)
    (hFiniteE : ∀ K : Set 𝔼[n], IsCompact K → (H₁ : Measure 𝔼[n]) (E ∩ K) < ∞)
    (hFiniteF : ∀ K : Set 𝔼[n], IsCompact K → (H₁ : Measure 𝔼[n]) (F ∩ K) < ∞) :
    ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict (E ∩ F)),
      (∃ L, IsApproximateTangentLine E x L ∧ IsApproximateTangentLine F x L) ∧
      ∀ L M, IsApproximateTangentLine E x L → IsApproximateTangentLine F x M → L = M := by
  have hRect : countablyEuclideanRectifiable 1 (E ∩ F) := by
    obtain ⟨A, g, K, hLip, hNull⟩ := hRectE
    exact ⟨A, g, K, hLip, measure_mono_null (diff_subset_diff_left inter_subset_left) hNull⟩
  have hFinite (K : Set 𝔼[n]) (hK : IsCompact K) : (H₁ : Measure 𝔼[n]) ((E ∩ F) ∩ K) < ∞ :=
    (measure_mono (inter_subset_inter_left K inter_subset_left)).trans_lt (hFiniteE K hK)
  have hAE : ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict (E ∩ F)), RectifiableDensityAndTangentAt E x :=
    (rectifiable_ae_density_and_tangent hE hRectE hFiniteE).filter_mono
      (ae_mono (Measure.restrict_mono (μ := (H₁ : Measure 𝔼[n])) inter_subset_left le_rfl))
  have hAF : ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict (E ∩ F)), RectifiableDensityAndTangentAt F x :=
    (rectifiable_ae_density_and_tangent hF hRectF hFiniteF).filter_mono
      (ae_mono (Measure.restrict_mono (μ := (H₁ : Measure 𝔼[n])) inter_subset_right le_rfl))
  filter_upwards [rectifiable_ae_density_and_tangent (hE.inter hF) hRect hFinite, hAE, hAF] with x hx hxE hxF
  obtain ⟨_, _, hUnique, hDensity, _⟩ := hx
  obtain ⟨L, hL, _⟩ := hxE
  obtain ⟨M, hM, _⟩ := hxF
  have hEq (A B : Submodule ℝ 𝔼[n]) (hA : IsApproximateTangentLine E x A)
      (hB : IsApproximateTangentLine F x B) : A = B :=
    (hUnique A (approximate_tangent_of_subset inter_subset_left hFiniteE hDensity hA)).trans
      (hUnique B (approximate_tangent_of_subset inter_subset_right hFiniteF hDensity hB)).symm
  exact ⟨⟨L, hL, (hEq L M hL hM).symm ▸ hM⟩, hEq⟩

/-- The actual common points admitting distinct approximate tangent lines
have zero one-dimensional Hausdorff measure.

Math Workspace anchor: h-e00da21276e7876a
-/
theorem rectifiable_transverse_intersection_length_zero {n : ℕ} {E F : Set 𝔼[n]}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hRectE : countablyEuclideanRectifiable 1 E) (hRectF : countablyEuclideanRectifiable 1 F)
    (hFiniteE : ∀ K : Set 𝔼[n], IsCompact K → (H₁ : Measure 𝔼[n]) (E ∩ K) < ∞)
    (hFiniteF : ∀ K : Set 𝔼[n], IsCompact K → (H₁ : Measure 𝔼[n]) (F ∩ K) < ∞) :
    (H₁ : Measure 𝔼[n]) {x | x ∈ E ∩ F ∧ ∃ L M,
      IsApproximateTangentLine E x L ∧ IsApproximateTangentLine F x M ∧ L ≠ M} = 0 := by
  let B : Set 𝔼[n] := {x | x ∈ E ∩ F ∧ ∃ L M,
      IsApproximateTangentLine E x L ∧ IsApproximateTangentLine F x M ∧ L ≠ M}
  have hAE := rectifiable_intersection_ae_common_tangent hE hF hRectE hRectF hFiniteE hFiniteF
  have hZero : ((H₁ : Measure 𝔼[n]).restrict (E ∩ F)) B = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hAE] with x hx
    rintro ⟨_, L, M, hL, hM, hNe⟩
    exact hNe (hx.2 L M hL hM)
  rwa [Measure.restrict_apply' (hE.inter hF), inter_eq_left.mpr (show B ⊆ E ∩ F from fun _ hx => hx.1)] at hZero

end MathLibrary.GeometricMeasureTheory
