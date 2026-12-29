import MathLibrary.GeometricMeasureTheory.CroftonFixedDirection.CroftonPieceTangent
import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceMeasure
import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Plane" => 𝔼[2]

namespace BilipschitzCurvePiece

variable {γ : ℝ → Plane} {a b : ℝ} {A : Set ℝ} (P : BilipschitzCurvePiece γ a b A)

private noncomputable def crofton_closed_projection (u : Plane) (s : Icc a b) : 𝔼[1] :=
  euclideanLineCoordinate.symm (crofton_projection u (γ s))

private theorem lipschitz_crofton_closed_projection (u : Plane) :
    LipschitzWith (‖crofton_projCLM u‖₊ * P.upper) (crofton_closed_projection (γ := γ) (a := a) (b := b) u) := by
  simpa only [one_mul] using euclideanLineCoordinate.symm.isometry.lipschitz.comp
    ((crofton_projCLM u).lipschitz.comp P.lipschitz_curveOnInterval)

private noncomputable def crofton_projected_fiber_equiv (u : Plane) (t : ℝ) :
    closedCurveFiber (crofton_closed_projection (γ := γ) (a := a) (b := b) u) A
      (euclideanLineCoordinate.symm t) ≃ crofton_line_fiber (γ '' A) u t := by
  let f : closedCurveFiber (crofton_closed_projection (γ := γ) (a := a) (b := b) u) A
      (euclideanLineCoordinate.symm t) → crofton_line_fiber (γ '' A) u t := fun s =>
    ⟨γ s.val.val, ⟨s.val.val, s.property.1, rfl⟩, euclideanLineCoordinate.symm.injective s.property.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (P.injOn x.property.1 y.property.1 (congrArg Subtype.val h)))
  · intro x
    obtain ⟨⟨s, hs, hValue⟩, hProj⟩ := x.property
    let sI : Icc a b := ⟨s, P.subset_interval hs⟩
    have hEq : crofton_projection u (γ s) = t := hValue.symm ▸ hProj
    exact ⟨⟨sI, hs, congrArg euclideanLineCoordinate.symm hEq⟩, Subtype.ext hValue⟩

private theorem crofton_projected_fiber_weight (u : Plane) (t : ℝ) (g : Plane → ℝ≥0∞) :
    (∑' s : closedCurveFiber (crofton_closed_projection (γ := γ) (a := a) (b := b) u) A
        (euclideanLineCoordinate.symm t), g (P.clippedCurve s.val.val)) =
      crofton_weighted_count (γ '' A) g u t := by
  let e := P.crofton_projected_fiber_equiv u t
  calc
    _ = ∑' s, g (e s) := tsum_congr fun s => by
      change g (P.clippedCurve s.val.val) = g (γ s.val.val)
      rw [P.clippedCurve_eq s.val.property]
    _ = _ := e.tsum_eq fun x => g x.val

private theorem crofton_closed_projection_speed (u : Plane) {s : ℝ} (hs : s ∈ A) (hsI : s ∈ Ioo a b) :
    closedCurveSpeed P.ordered (crofton_closed_projection (γ := γ) (a := a) (b := b) u) s =
      |crofton_projection u (deriv γ s)| := by
  let L := euclideanLineCoordinate.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (crofton_projCLM u)
  let G := crofton_closed_projection (γ := γ) (a := a) (b := b) u
  have hNear : IccExtend P.ordered G =ᶠ[𝓝 s] L ∘ γ := by
    filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht
    exact IccExtend_of_mem P.ordered G (Ioo_subset_Icc_self ht)
  have hD := L.hasFDerivAt.comp_hasDerivAt s (P.differentiable hs hsI).hasDerivAt
  rw [closedCurveSpeed_eq_norm_deriv_of_mem_Ioo P.ordered G hsI, hNear.deriv_eq, hD.deriv]
  change ‖euclideanLineCoordinate.symm (crofton_projection u (deriv γ s))‖ =
    |crofton_projection u (deriv γ s)|
  rw [euclideanLineCoordinate.symm.norm_map, Real.norm_eq_abs]

private theorem lintegral_crofton_piece_image (P : BilipschitzCurvePiece γ a b A)
    {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in γ '' A, F x ∂(Measure.hausdorffMeasure 1 : Measure Plane)) =
      ∫⁻ s in A, F (γ s) * ENNReal.ofReal ‖deriv γ s‖ := by
  classical
  have hDensity : (fun s => ENNReal.ofReal (curvePieceSpeedDensity γ A s)) =
      A.indicator (fun s => ENNReal.ofReal ‖deriv γ s‖) := by
    funext s
    by_cases hs : s ∈ A <;> simp [curvePieceSpeedDensity, hs]
  have hClip := P.lipschitz_clippedCurve.continuous.measurable
  rw [← P.map_speedDensity_eq_image_length, lintegral_map hF hClip, hDensity,
    withDensity_indicator P.measurableSet, ← restrict_withDensity P.measurableSet]
  have hClipWeight : Measurable (fun s => F (P.clippedCurve s)) := hF.comp hClip
  calc
    _ = ∫⁻ s in A, ENNReal.ofReal ‖deriv γ s‖ * F (P.clippedCurve s) :=
      setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_deriv γ).norm.ennreal_ofReal
        hClipWeight P.measurableSet
    _ = _ := by
      apply setLIntegral_congr_fun P.measurableSet
      intro s hs
      change ENNReal.ofReal ‖deriv γ s‖ * F (P.clippedCurve s) = F (γ s) * ENNReal.ofReal ‖deriv γ s‖
      rw [P.clippedCurve_eq (P.subset_interval hs), mul_comm]

/-- The weighted fixed-direction formula on a true bi-Lipschitz image piece.
The geometric intersections are counted by the actual unrestricted nonnegative sum.

Math Workspace anchor: h-66f020f824cdbe36
-/
theorem crofton_weighted_projection_piece (hInside : A ⊆ Ioo a b) (u : Plane)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (crofton_weighted_count (γ '' A) g u) (volume : Measure ℝ) ∧
    (∫⁻ t, crofton_weighted_count (γ '' A) g u t) =
      ∫⁻ x in γ '' A, g x * ENNReal.ofReal |crofton_projection u (P.crofton_piece_tangent x)|
        ∂(normalizedHausdorffMeasure 1 : Measure Plane) := by
  let G := crofton_closed_projection (γ := γ) (a := a) (b := b) u
  let w : ℝ → ℝ≥0∞ := g ∘ P.clippedCurve
  have hw : Measurable w := hg.comp P.lipschitz_clippedCurve.continuous.measurable
  obtain ⟨hMeas, hArea⟩ := lipschitz_curve_area_formula_Icc_weighted P.ordered
    (P.lipschitz_crofton_closed_projection u) P.measurableSet P.subset_interval hw
  let H : 𝔼[1] → ℝ≥0∞ := fun y => ∑' t : closedCurveFiber G A y, w t.val.val
  let e := euclideanLineCoordinate.symm
  have hMap : Measure.map e (volume : Measure ℝ) = (Measure.hausdorffMeasure 1 : Measure 𝔼[1]) := by
    rw [← hausdorffMeasure_real]
    exact e.toIsometryEquiv.map_hausdorffMeasure 1
  have hHMap : AEMeasurable H (Measure.map e volume) := hMap.symm ▸ hMeas
  have hMeasEq : H ∘ e = crofton_weighted_count (γ '' A) g u :=
    funext (fun t => P.crofton_projected_fiber_weight u t g)
  refine ⟨?_, ?_⟩
  · rw [← hMeasEq]
    exact hHMap.comp_aemeasurable e.continuous.measurable.aemeasurable
  · have hH := lintegral_map' hHMap e.continuous.measurable.aemeasurable
    rw [hMap] at hH
    calc
      _ = ∫⁻ y, H (e y) := lintegral_congr fun t => (congrFun hMeasEq t).symm
      _ = ∫⁻ y, H y ∂(Measure.hausdorffMeasure 1 : Measure 𝔼[1]) := hH.symm
      _ = ∫⁻ s in A, w s * ENNReal.ofReal (closedCurveSpeed P.ordered G s) := hArea.symm
      _ = _ := by
        rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure, P.lintegral_crofton_piece_image]
        · apply setLIntegral_congr_fun P.measurableSet
          intro s hs
          change w s * ENNReal.ofReal (closedCurveSpeed P.ordered G s) =
            g (γ s) * ENNReal.ofReal |crofton_projection u (P.crofton_piece_tangent (γ s))| *
              ENNReal.ofReal ‖deriv γ s‖
          rw [P.crofton_closed_projection_speed u hs (hInside hs), P.crofton_piece_tangent_apply hs]
          have hSpeed : 0 < ‖deriv γ s‖ := norm_pos_iff.mpr (P.speed_ne_zero hs (hInside hs))
          have hFactor : |crofton_projection u (‖deriv γ s‖⁻¹ • deriv γ s)| * ‖deriv γ s‖ =
              |crofton_projection u (deriv γ s)| := by
            change |crofton_projCLM u (‖deriv γ s‖⁻¹ • deriv γ s)| * ‖deriv γ s‖ =
              |crofton_projCLM u (deriv γ s)|
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hSpeed.le)]
            field_simp
          dsimp only [w, Function.comp_apply]
          rw [P.clippedCurve_eq (P.subset_interval hs), mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hFactor]
        · have hProjection : Measurable (fun x => crofton_projection u (P.crofton_piece_tangent x)) :=
            (crofton_projCLM u).continuous.measurable.comp P.measurable_crofton_piece_tangent
          exact hg.mul (continuous_abs.measurable.comp hProjection).ennreal_ofReal

end BilipschitzCurvePiece

end MathLibrary.GeometricMeasureTheory
