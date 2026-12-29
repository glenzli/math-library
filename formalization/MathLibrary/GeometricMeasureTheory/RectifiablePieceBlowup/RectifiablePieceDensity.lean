import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceMeasure
import Mathlib.MeasureTheory.Covering.DensityTheorem

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The real integral on an open interval about `t`, divided by its true length `2r`. -/
noncomputable def curveBallAverage (h : ℝ → ℝ) (t r : ℝ) : ℝ := (∫ s in ball t r, h s) / (2 * r)

private theorem closedBallAverage_eq (h : ℝ → ℝ) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (⨍ s in closedBall t r, h s) = curveBallAverage h t r := by
  rw [average_eq, measureReal_def, Measure.restrict_apply_univ, Real.volume_closedBall,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr.le), smul_eq_mul, ← div_eq_inv_mul,
    curveBallAverage, Real.closedBall_eq_Icc, Real.ball_eq_Ioo, integral_Icc_eq_integral_Ioo]

/-- The two forms of Lebesgue differentiation needed for both limits at the same parameter. -/
theorem ae_tendsto_curveBallAverage {h : ℝ → ℝ} (hh : Integrable h) : ∀ᵐ t ∂(volume : Measure ℝ),
    Tendsto (curveBallAverage h t) (𝓝[>] 0) (𝓝 (h t)) ∧
    Tendsto (curveBallAverage (fun s => ‖h s - h t‖) t) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure ℝ) hh.locallyIntegrable 1,
    IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure ℝ) hh.locallyIntegrable 1] with t hMean hOscillation
  have hCenter : ∀ᶠ r : ℝ in 𝓝[>] 0, t ∈ closedBall t (1 * id r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (mul_nonneg zero_le_one (le_of_lt hr))
  refine ⟨(hMean (fun _ : ℝ => t) id tendsto_id hCenter).congr' ?_,
    (hOscillation (fun _ : ℝ => t) id tendsto_id hCenter).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact closedBallAverage_eq h t hr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact closedBallAverage_eq (fun s => ‖h s - h t‖) t hr

/-- Positive rescaling preserves convergence to zero through positive radii. -/
theorem tendsto_positiveRadius_div {d : ℝ} (hd : 0 < d) :
    Tendsto (fun r : ℝ => r / d) (𝓝[>] 0) (𝓝[>] 0) := by
  have hBase : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_div] using hBase.div_const d, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_pos hr hd

/-- The actual normalized length density of the image at the given curve parameter. -/
noncomputable def curvePieceLengthDensity {n : ℕ} (γ : ℝ → 𝔼[n]) (A : Set ℝ) (t r : ℝ) : ℝ :=
  ((μH[1] : Measure 𝔼[n]).restrict (γ '' A) (ball (γ t) r)).toReal / (2 * r)

namespace BilipschitzCurvePiece

variable {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {A : Set ℝ}

private theorem integral_speedDensity_inter (P : BilipschitzCurvePiece γ a b A) (S : Set ℝ) :
    (∫ x in A ∩ S, curvePieceSpeedDensity γ A x) = ∫ x in S, curvePieceSpeedDensity γ A x := by
  have h : (A ∩ S) ∩ A = S ∩ A := by
    ext x
    simp only [mem_inter_iff]
    tauto
  simp only [curvePieceSpeedDensity, setIntegral_indicator P.measurableSet, h]

private theorem density_eq_parameter_integral (P : BilipschitzCurvePiece γ a b A) (t r : ℝ) :
    curvePieceLengthDensity γ A t r =
      (∫ x in A ∩ P.clippedCurve ⁻¹' ball (γ t) r, curvePieceSpeedDensity γ A x) / (2 * r) := by
  let S := P.clippedCurve ⁻¹' ball (γ t) r
  have hClipped := P.lipschitz_clippedCurve.continuous.measurable
  have hS : MeasurableSet S := hClipped measurableSet_ball
  have hIntegral :
      ((μH[1] : Measure 𝔼[n]).restrict (γ '' A) (ball (γ t) r)) =
        ENNReal.ofReal (∫ x in S, curvePieceSpeedDensity γ A x) := by
    rw [← P.map_speedDensity_eq_image_length, Measure.map_apply hClipped measurableSet_ball, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal P.integrable_speedDensity.integrableOn
        (ae_of_all _ (curvePieceSpeedDensity_nonneg γ A))]
  unfold curvePieceLengthDensity
  rw [P.integral_speedDensity_inter, hIntegral, ENNReal.toReal_ofReal (integral_nonneg
    (curvePieceSpeedDensity_nonneg γ A))]

private theorem radius_change_average (h : ℝ → ℝ) (t : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (∫ x in ball t (r / d), h x) / (2 * r) = curveBallAverage h t (r / d) / d := by
  unfold curveBallAverage
  field_simp [hr.ne', hd.ne']

private theorem density_sandwich (P : BilipschitzCurvePiece γ a b A) {t : ℝ} (ht : t ∈ A) (htI : t ∈ Ioo a b)
    {ε : ℝ} (hε : 0 < ε) (hSmall : ε < ‖deriv γ t‖) :
    let q := ‖deriv γ t‖
    let h := curvePieceSpeedDensity γ A
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      curveBallAverage h t (r / (q + ε)) / (q + ε) ≤ curvePieceLengthDensity γ A t r ∧
      curvePieceLengthDensity γ A t r ≤ curveBallAverage h t (r / (q - ε)) / (q - ε) := by
  let q := ‖deriv γ t‖
  let h := curvePieceSpeedDensity γ A
  have hPlus : 0 < q + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
  have hMinus : 0 < q - ε := sub_pos.mpr hSmall
  obtain ⟨δ, hδ, hBounds⟩ := P.derivative_radial_bounds ht htI hε
  have hR : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min (P.lower * δ) ((q + ε) * δ) :=
    (eventually_lt_nhds (lt_min (mul_pos P.lower_pos hδ) (mul_pos hPlus hδ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hR] with r hr hSmallR
  have hr' : 0 < r := hr
  let S := P.clippedCurve ⁻¹' ball (γ t) r
  have hSubLower : A ∩ ball t (r / (q + ε)) ⊆ A ∩ S := by
    rintro s ⟨hsA, hs⟩
    have hNear : dist s t < δ := (mem_ball.mp hs).trans
      ((div_lt_iff₀ hPlus).mpr ((lt_min_iff.mp hSmallR).2.trans_eq (mul_comm (q + ε) δ)))
    refine ⟨hsA, ?_⟩
    change P.clippedCurve s ∈ ball (γ t) r
    rw [P.clippedCurve_eq (P.subset_interval hsA), mem_ball]
    exact (hBounds s hNear).2.trans_lt ((lt_div_iff₀' hPlus).mp (mem_ball.mp hs))
  have hSubUpper : A ∩ S ⊆ A ∩ ball t (r / (q - ε)) := by
    rintro s ⟨hsA, hs⟩
    have hsB : P.clippedCurve s ∈ ball (γ t) r := hs
    rw [P.clippedCurve_eq (P.subset_interval hsA), mem_ball] at hsB
    have hNear : dist s t < δ := lt_of_mul_lt_mul_left
      ((P.lower_bound hsA ht).trans_lt (hsB.trans (lt_min_iff.mp hSmallR).1)) P.lower_pos.le
    exact ⟨hsA, mem_ball.mpr ((lt_div_iff₀' hMinus).mpr ((hBounds s hNear).1.trans_lt hsB))⟩
  have hMono {U V : Set ℝ} (hSub : U ⊆ V) : (∫ x in U, h x) ≤ ∫ x in V, h x :=
    setIntegral_mono_set P.integrable_speedDensity.integrableOn (ae_of_all _ (curvePieceSpeedDensity_nonneg γ A))
      (Eventually.of_forall hSub)
  have hLower : (∫ x in ball t (r / (q + ε)), h x) ≤ ∫ x in A ∩ S, h x := by
    rw [← P.integral_speedDensity_inter (ball t (r / (q + ε)))]
    exact hMono hSubLower
  have hUpper : (∫ x in A ∩ S, h x) ≤ ∫ x in ball t (r / (q - ε)), h x := by
    rw [← P.integral_speedDensity_inter (ball t (r / (q - ε)))]
    exact hMono hSubUpper
  rw [P.density_eq_parameter_integral, ← radius_change_average h t hr' hPlus,
    ← radius_change_average h t hr' hMinus]
  exact ⟨div_le_div_of_nonneg_right hLower (by positivity), div_le_div_of_nonneg_right hUpper (by positivity)⟩

/-- At an interior Lebesgue point of speed in the source piece, the true image density is one.

Math Workspace anchor: h-6391119fd96900c0
-/
theorem tendsto_lengthDensity_of_speed_average (P : BilipschitzCurvePiece γ a b A) {t : ℝ} (ht : t ∈ A) (htI : t ∈ Ioo a b)
    (hAvg : Tendsto (curveBallAverage (curvePieceSpeedDensity γ A) t) (𝓝[>] 0)
      (𝓝 (curvePieceSpeedDensity γ A t))) :
    Tendsto (curvePieceLengthDensity γ A t) (𝓝[>] 0) (𝓝 1) := by
  let q := ‖deriv γ t‖
  let h := curvePieceSpeedDensity γ A
  have hq : 0 < q := norm_pos_iff.mpr (P.speed_ne_zero ht htI)
  have hAt : h t = q := indicator_of_mem ht _
  have hScaled {d : ℝ} (hd : 0 < d) :
      Tendsto (fun r => curveBallAverage h t (r / d) / d) (𝓝[>] 0) (𝓝 (q / d)) := by
    rw [← hAt]
    exact (hAvg.comp (tendsto_positiveRadius_div hd)).div_const d
  have hBase : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hConst : Tendsto (fun _ : ℝ => q) (𝓝[>] 0) (𝓝 q) := tendsto_const_nhds
  have hLowerLimit : Tendsto (fun ε : ℝ => q / (q + ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [id_eq, add_zero, div_self hq.ne'] using
      hConst.div (hConst.add hBase) (show q + 0 ≠ 0 by simpa using hq.ne')
  have hUpperLimit : Tendsto (fun ε : ℝ => q / (q - ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [id_eq, sub_zero, div_self hq.ne'] using
      hConst.div (hConst.sub hBase) (show q - 0 ≠ 0 by simpa using hq.ne')
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hEps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 q :=
    hPos.and ((eventually_lt_nhds hq).filter_mono nhdsWithin_le_nhds)
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨ε, hε, hlq⟩ := (hEps.and ((tendsto_order.1 hLowerLimit).1 l hl)).exists
    have hLimit := hScaled (add_pos hq hε.1)
    filter_upwards [P.density_sandwich ht htI hε.1 hε.2, (tendsto_order.1 hLimit).1 l hlq] with r hr hBelow
    exact hBelow.trans_le hr.1
  · obtain ⟨ε, hε, hqu⟩ := (hEps.and ((tendsto_order.1 hUpperLimit).2 u hu)).exists
    have hLimit := hScaled (sub_pos.mpr hε.2)
    filter_upwards [P.density_sandwich ht htI hε.1 hε.2, (tendsto_order.1 hLimit).2 u hqu] with r hr hAbove
    exact hr.2.trans_lt hAbove

end BilipschitzCurvePiece

end MathLibrary.GeometricMeasureTheory
