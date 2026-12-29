import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleFibers
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.LipschitzCurveAreaMultiplicity
import MathLibrary.GeometricMeasureTheory.Crofton.CroftonAngularAverage
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea

/-! # The angular normalization in the plane -/

noncomputable section

open Filter MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
local notation "γ" => unit_circle_parametrization
local notation "Turn" => Ico (0 : ℝ) (2 * Real.pi)

private theorem unit_circle_half_open_turn_image : γ '' Turn = Circle := by
  have hEndpoint : γ (2 * Real.pi) = γ 0 := by simpa using unitCircle_add_two_pi 0
  have hImage : γ '' Icc (0 : ℝ) (2 * Real.pi) = Circle := by
    rw [unit_circle_one_turn_image]
    ext z
    simp
  rw [← hImage]
  refine le_antisymm (image_mono Ico_subset_Icc_self) ?_
  rintro z ⟨t, ht, rfl⟩
  rcases lt_or_eq_of_le ht.2 with htlt | rfl
  · exact ⟨t, ⟨ht.1, htlt⟩, rfl⟩
  · exact ⟨0, ⟨le_rfl, by positivity⟩, hEndpoint.symm⟩

/-- The normalized Hausdorff angular measure of the actual unit circle
integrates by a single half-open, unit-speed turn. -/
theorem radial_circle_lintegral_param {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ : Circle, f θ.val ∂radialSphereArea 1) = ∫⁻ t in Turn, f (γ t) := by
  let closedTurn : Icc (0 : ℝ) (2 * Real.pi) → Plane := fun t => γ t.val
  have hPos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hGlobal : LipschitzWith 1 γ :=
    lipschitzWith_of_nnnorm_deriv_le (fun t => (threeHalfCircle_hasDerivAt t).differentiableAt)
      (fun t => by exact_mod_cast (threeHalfCircle_speed t).le)
  have hLipschitz : LipschitzWith 1 closedTurn := by
    simpa only [closedTurn, mul_one] using hGlobal.comp
      (isometry_subtype_coe.lipschitz : LipschitzWith 1 (Subtype.val : Icc (0 : ℝ) (2 * Real.pi) → ℝ))
  have hSpeed {t : ℝ} (ht : t ∈ Turn) : closedCurveSpeed hPos.le closedTurn t = 1 := by
    have hEq : EqOn (IccExtend hPos.le closedTurn) γ (Icc 0 (2 * Real.pi)) :=
      fun x hx => IccExtend_of_mem hPos.le closedTurn hx
    have hClosed := Ico_subset_Icc_self ht
    rw [closedCurveSpeed, derivWithin_congr hEq (hEq hClosed),
      (threeHalfCircle_hasDerivAt t).differentiableAt.derivWithin (uniqueDiffOn_Icc hPos t hClosed),
      threeHalfCircle_speed]
  have hSums (z : Plane) :
      (∑' t : closedCurveFiber closedTurn Turn z, f (γ t.val.val)) = (Circle).indicator f z := by
    classical
    by_cases hz : z ∈ Circle
    · obtain ⟨t, ht, heq⟩ : z ∈ γ '' Turn := unit_circle_half_open_turn_image.symm ▸ hz
      let point : closedCurveFiber closedTurn Turn z :=
        ⟨⟨t, Ico_subset_Icc_self ht⟩, ht, heq⟩
      have hUnique (q : closedCurveFiber closedTurn Turn z) : q = point :=
        Subtype.ext (Subtype.ext (unit_circle_one_turn_injOn q.prop.1 ht (q.prop.2.trans heq.symm)))
      rw [tsum_eq_single point (fun q hq => False.elim (hq (hUnique q))), indicator_of_mem hz]
      exact congrArg f heq
    · haveI : IsEmpty (closedCurveFiber closedTurn Turn z) := ⟨fun ⟨t, ht, heq⟩ => hz <| by
        rw [← unit_circle_half_open_turn_image]
        exact ⟨t.val, ht, heq⟩⟩
      rw [tsum_empty, indicator_of_notMem hz]
  have hArea := (lipschitz_curve_area_formula_Icc_weighted hPos.le hLipschitz
    measurableSet_Ico Ico_subset_Icc_self (hf.comp hGlobal.continuous.measurable)).2
  change (∫⁻ t in Turn, f (γ t) * ENNReal.ofReal (closedCurveSpeed hPos.le closedTurn t)) =
    ∫⁻ z, (∑' t : closedCurveFiber closedTurn Turn z, f (γ t.val.val)) ∂(Measure.hausdorffMeasure 1)
    at hArea
  rw [funext hSums, lintegral_indicator isClosed_sphere.measurableSet] at hArea
  rw [radialSphereArea, lintegral_subtype_comap isClosed_sphere.measurableSet,
    normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
  refine hArea.symm.trans ?_
  exact setLIntegral_congr_fun measurableSet_Ico fun t ht => by simp [hSpeed ht]

private theorem lintegral_half_turns {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hp : Function.Periodic f Real.pi) :
    (∫⁻ t in Turn, f t) = 2 * ∫⁻ t in Ico 0 Real.pi, f t := by
  have hπ := Real.pi_pos
  have hπTwo : Real.pi ≤ 2 * Real.pi := by linarith
  have hDisjoint : Disjoint (Ico (0 : ℝ) Real.pi) (Ico Real.pi (2 * Real.pi)) :=
    disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1
  have hPreimage : (fun t : ℝ => t + Real.pi) ⁻¹' Ico Real.pi (2 * Real.pi) = Ico 0 Real.pi := by
    ext t
    simp only [mem_preimage, mem_Ico]
    constructor
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hShift := (measurePreserving_add_right (volume : Measure ℝ) Real.pi).setLIntegral_comp_preimage
    (measurableSet_Ico (a := Real.pi) (b := 2 * Real.pi)) hf
  rw [hPreimage] at hShift
  change (∫⁻ t in Ico (0 : ℝ) Real.pi, f (t + Real.pi)) = _ at hShift
  have hSame : (∫⁻ t in Ico (0 : ℝ) Real.pi, f t) = ∫⁻ t in Ico Real.pi (2 * Real.pi), f t :=
    (setLIntegral_congr_fun measurableSet_Ico (fun t _ => (hp t).symm)).trans hShift
  rw [← Ico_union_Ico_eq_Ico hπ.le hπTwo, lintegral_union measurableSet_Ico hDisjoint,
    ← hSame, two_mul]

/-- Both coordinate absolute values integrate to four against the true
normalized angular measure in the plane. -/
theorem lintegral_radial_circle_abs_coord (i : Fin 2) :
    (∫⁻ θ : Circle, ENNReal.ofReal |θ.val i| ∂radialSphereArea 1) = 4 := by
  have hCoord : Measurable fun x : Plane => ENNReal.ofReal |x i| := by
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).abs.measurable).ennreal_ofReal
  rw [radial_circle_lintegral_param hCoord]
  fin_cases i
  · change (∫⁻ t in Turn, ENNReal.ofReal |Real.cos t|) = 4
    have hPeriodic : Function.Periodic (fun t => ENNReal.ofReal |Real.cos t|) Real.pi :=
      fun t => by dsimp; rw [Real.cos_add_pi, abs_neg]
    rw [lintegral_half_turns Real.continuous_cos.abs.measurable.ennreal_ofReal hPeriodic,
      crofton_lintegral_angles_abs_cos]
    norm_num
  · change (∫⁻ t in Turn, ENNReal.ofReal |Real.sin t|) = 4
    have hPeriodic : Function.Periodic (fun t => ENNReal.ofReal |Real.sin t|) Real.pi :=
      fun t => by dsimp; rw [Real.sin_add_pi, abs_neg]
    rw [lintegral_half_turns Real.continuous_sin.abs.measurable.ennreal_ofReal hPeriodic,
      crofton_lintegral_angles_abs_sin]
    norm_num

theorem integral_radial_circle_abs_coord (i : Fin 2) :
    (∫ θ : Circle, |θ.val i| ∂radialSphereArea 1) = 4 := by
  have hContinuous : Continuous fun θ : Circle => |θ.val i| :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_subtype_val).abs
  have hInt : Integrable (fun θ : Circle => |θ.val i|) (radialSphereArea 1) :=
    hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    hInt.aestronglyMeasurable, lintegral_radial_circle_abs_coord]
  norm_num

/-- The integral of the actual unit-circle directional expression for a
rectangle of side lengths `a` and `b`. -/
theorem integral_radial_circle_rectangle_directional_expression (a b : ℝ) :
    (∫ θ : Circle, 2 * b * |θ.val 0| + 2 * a * |θ.val 1| ∂radialSphereArea 1) = 8 * (a + b) := by
  have hIntegrable (i : Fin 2) : Integrable (fun θ : Circle => |θ.val i|) (radialSphereArea 1) := by
    have hContinuous : Continuous fun θ : Circle => |θ.val i| :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_subtype_val).abs
    exact hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add ((hIntegrable 0).const_mul _) ((hIntegrable 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_radial_circle_abs_coord, integral_radial_circle_abs_coord]
  ring

/-- In dimension two the directional normalization `κ₂` is twice the
volume of the actual one-dimensional Euclidean unit ball. -/
theorem integral_radial_circle_normalization :
    (∫ θ : Circle, |θ.val 0| ∂radialSphereArea 1) =
      2 * (volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ := euclideanLineCoordinate
  have hPre : e ⁻¹' ball (0 : ℝ) 1 = ball 0 1 := by
    ext x
    simp [mem_ball, dist_zero_right]
  have hVolume := e.measurePreserving.measure_preimage
    (measurableSet_ball.nullMeasurableSet : NullMeasurableSet (ball (0 : ℝ) 1) volume)
  rw [hPre, Real.ball_eq_Ioo, Real.volume_Ioo] at hVolume
  rw [integral_radial_circle_abs_coord, hVolume, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end MathLibrary.GeometricMeasureTheory
