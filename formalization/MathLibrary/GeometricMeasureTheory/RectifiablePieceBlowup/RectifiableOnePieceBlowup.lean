import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceTestLimit

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- At almost every point of one actual curve piece the density is one, all narrow cones eventually contain
the piece locally, and all continuous compactly supported tests converge to length on the true derivative line.

Math Workspace anchor: h-6391119fd96900c0
-/
theorem BilipschitzCurvePiece.ae_one_piece_blowup {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {A : Set ℝ}
    (P : BilipschitzCurvePiece γ a b A) :
    ∀ᵐ x ∂((μH[1] : Measure 𝔼[n]).restrict (γ '' A)), ∃ t ∈ A, γ t = x ∧
      Tendsto (fun r => (μH[1] ((γ '' A) ∩ ball x r)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 1) ∧
      (∀ α : ℝ, 0 < α → ∀ᶠ r in 𝓝[>] (0 : ℝ), (γ '' A) ∩ ball x r ⊆ curveTangentCone x (deriv γ t) α) ∧
      ∀ φ : 𝔼[n] → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun r : ℝ => (∫ y in γ '' A, φ (r⁻¹ • (y - x)) ∂(μH[1] : Measure 𝔼[n])) / r)
          (𝓝[>] 0) (𝓝 (∫ z in (curveTangentLine (deriv γ t) : Set 𝔼[n]), φ z ∂(μH[1] : Measure 𝔼[n]))) := by
  let h := curvePieceSpeedDensity γ A
  let Good (t : ℝ) := t ∈ Ioo a b ∧ Tendsto (curveBallAverage h t) (𝓝[>] 0) (𝓝 (h t)) ∧
    Tendsto (curveBallAverage (fun s => ‖h s - h t‖) t) (𝓝[>] 0) (𝓝 0)
  let Bad : Set ℝ := {t ∈ A | ¬Good t}
  have hI : Ioo a b =ᵐ[(volume : Measure ℝ)] Icc a b := Ioo_ae_eq_Icc
  have hBad : (volume : Measure ℝ) Bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_tendsto_curveBallAverage P.integrable_speedDensity, hI] with t ht hInside
    intro hB
    exact hB.2 ⟨hInside.mpr (P.subset_interval hB.1), ht⟩
  have hBadImage : μH[1] (γ '' Bad) = 0 := by
    have hf := P.lipschitz.mono (show Bad ⊆ Icc a b from fun _ ht => P.subset_interval ht.1)
    have hBound := hf.hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [hausdorffMeasure_real, hBad, mul_zero] at hBound
    exact le_antisymm hBound (zero_le _)
  filter_upwards [ae_restrict_mem P.image_measurableSet,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hBadImage)] with x hx hNotBad
  obtain ⟨t, ht, rfl⟩ := hx
  have hGood : Good t := by
    by_contra hFailed
    exact hNotBad ⟨t, ⟨ht, hFailed⟩, rfl⟩
  refine ⟨t, ht, rfl, ?_, fun α hα => P.eventually_image_ball_subset_tangentCone ht hGood.1 hα,
    fun φ hφ hComp => P.tendsto_test_integral_of_speed_oscillation ht hGood.1 hGood.2.2 hφ hComp⟩
  have hDensity : curvePieceLengthDensity γ A t = fun r => (μH[1] ((γ '' A) ∩ ball (γ t) r)).toReal / (2 * r) := by
    funext r
    rw [curvePieceLengthDensity, Measure.restrict_apply measurableSet_ball, inter_comm]
  rw [← hDensity]
  exact P.tendsto_lengthDensity_of_speed_average ht hGood.1 hGood.2.1

end MathLibrary.GeometricMeasureTheory
