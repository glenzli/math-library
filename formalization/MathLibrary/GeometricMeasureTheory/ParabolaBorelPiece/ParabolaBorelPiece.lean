import MathLibrary.GeometricMeasureTheory.ParabolaArc.ParabolaLocalMeasure
import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiableOnePieceBlowup
import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableTangentCone
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "H₁" => Measure.hausdorffMeasure 1

/-- The vector velocity of the actual standard parabola. -/
def parabolaVelocity (t : ℝ) : Plane := WithLp.toLp 2 ![1, 2*t]

/-- The derivative coordinates of the parametrized parabola.

Math Workspace anchor: h-b9e6d3f93cfa0327
-/
theorem parabola_hasDerivAt (t : ℝ) : HasDerivAt parabola (parabolaVelocity t) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun s : ℝ => (![s, s^2] : Fin 2 → ℝ)) ![1, 2*t] t := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact hasDerivAt_id t
    · simpa using (hasDerivAt_id t).pow 2
  exact e.hasFDerivAt.comp_hasDerivAt t h

private theorem parabolaVelocity_ne_zero (t : ℝ) : parabolaVelocity t ≠ 0 := by
  intro h
  have hFirst := congrArg (fun z : Plane => z 0) h
  exact one_ne_zero hFirst

private theorem norm_deriv_parabola (t : ℝ) : ‖deriv parabola t‖ = parabolaSpeed t := by
  rw [(parabola_hasDerivAt t).deriv]
  have hNorm := EuclideanSpace.real_norm_sq_eq (parabolaVelocity t)
  rw [Fin.sum_univ_two] at hNorm
  change ‖parabolaVelocity t‖ ^ 2 = (1 : ℝ)^2 + (2*t)^2 at hNorm
  rw [parabolaSpeed, ← Real.sqrt_sq (norm_nonneg (parabolaVelocity t))]
  congr 1
  nlinarith only [hNorm]

/-- The retained Borel time set keeps the same uniform lower chord bound and nonzero velocity. -/
noncomputable def parabola_bilipschitz_piece {A : Set ℝ} (hA : MeasurableSet A)
    (hSubset : A ⊆ Icc (0 : ℝ) 1) : BilipschitzCurvePiece parabola 0 1 A where
  ordered := zero_le_one
  subset_interval := hSubset
  measurableSet := hA
  upper := (parabolaSpeed 1).toNNReal
  lipschitz := parabola_lipschitzOnWith (le_rfl : (0 : ℝ) ≤ 0)
  lower := parabolaSpeed 0
  lower_pos := parabolaSpeed_pos 0
  lower_bound := fun _ _ hs ht => (parabola_local_distance_bounds le_rfl (hSubset hs) (hSubset ht)).1
  differentiable := fun t _ _ => (parabola_hasDerivAt t).differentiableAt
  speed_ne_zero := fun t _ _ => (parabola_hasDerivAt t).deriv ▸ parabolaVelocity_ne_zero t

/-- The actual Hausdorff length of any Borel parameter piece is the integral of its speed.

Math Workspace anchor: h-b9e6d3f93cfa0327
-/
theorem hausdorffMeasure_parabola_borel_piece {A : Set ℝ} (hA : MeasurableSet A)
    (hSubset : A ⊆ Icc (0 : ℝ) 1) :
    (H₁ : Measure Plane) (parabola '' A) = ENNReal.ofReal (∫ t in A, parabolaSpeed t) := by
  let P := parabola_bilipschitz_piece hA hSubset
  have h := congrArg (fun μ : Measure Plane => μ univ) P.map_speedDensity_eq_image_length
  change (Measure.map P.clippedCurve ((volume : Measure ℝ).withDensity
    (fun t => ENNReal.ofReal (curvePieceSpeedDensity parabola A t)))) univ =
    ((H₁ : Measure Plane).restrict (parabola '' A)) univ at h
  rw [Measure.map_apply P.lipschitz_clippedCurve.continuous.measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.restrict_apply_univ] at h
  rw [← h, ← ofReal_integral_eq_lintegral_ofReal P.integrable_speedDensity
    (ae_of_all _ (curvePieceSpeedDensity_nonneg parabola A)), curvePieceSpeedDensity, integral_indicator hA]
  congr 1
  exact setIntegral_congr_fun hA (fun t _ => norm_deriv_parabola t)

/-- Density one and the actual affine approximate tangent hold almost everywhere
on a Borel parabola piece, with no requirement of containing an interval.

Math Workspace anchor: h-33221cd56f42c6ed
-/
theorem parabola_borel_piece_ae_tangent {A : Set ℝ} (hA : MeasurableSet A)
    (hSubset : A ⊆ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂((H₁ : Measure Plane).restrict (parabola '' A)), ∃ t ∈ A, parabola t = x ∧
      Tendsto (rectifiableLengthDensity (parabola '' A) x) (𝓝[>] 0) (𝓝 1) ∧
      IsApproximateTangentLine (parabola '' A) x (curveTangentLine (parabolaVelocity t)) := by
  let P := parabola_bilipschitz_piece hA hSubset
  filter_upwards [P.ae_one_piece_blowup] with x hx
  obtain ⟨t, ht, hPoint, hLocal, hCone, _⟩ := hx
  have hDensity : Tendsto (rectifiableLengthDensity (parabola '' A) x) (𝓝[>] 0) (𝓝 1) := by
    change Tendsto (fun r : ℝ => ((H₁ : Measure Plane).restrict (parabola '' A)).real (ball x r) / (2*r))
      (𝓝[>] 0) (𝓝 1)
    simpa only [measureReal_restrict_apply measurableSet_ball,
      measureReal_def, inter_comm] using hLocal
  refine ⟨t, ht, hPoint, hDensity, finrank_span_singleton (parabolaVelocity_ne_zero t), ?_, ?_⟩
  · rw [hDensity.liminf_eq]
    exact zero_lt_one
  · intro α hα _
    let C := rectifiableTangentCone x (curveTangentLine (parabolaVelocity t)) α
    have hInside : ∀ᶠ r in 𝓝[>] (0 : ℝ), (parabola '' A) ∩ ball x r ⊆ C := by
      simpa only [C, rectifiableTangentCone, curveTangentCone, (parabola_hasDerivAt t).deriv] using hCone α hα
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hInside] with r hr
    have hEmpty : (ball x r \ C) ∩ (parabola '' A) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => hy.1.2 (hr ⟨hy.2, hy.1.1⟩)
    change 0 = ((H₁ : Measure Plane).restrict (parabola '' A)).real (ball x r \ C) / r
    rw [measureReal_restrict_apply' P.image_measurableSet, hEmpty, measureReal_empty, zero_div]

end MathLibrary.GeometricMeasureTheory
