import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportSegmentTests
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Integrating oriented segments against a finite positive plan -/

open BoundedContinuousFunction MeasureTheory Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} [MeasurableSpace s] [BorelSpace s]

omit [NormedSpace ℝ E] in
private theorem integrable_plan_distance (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] : Integrable (fun z => ‖(z.1 : E) - z.2‖) π := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have h : Continuous (fun z : s × s => ‖(z.1 : E) - z.2‖) := by fun_prop
  simpa only [integrableOn_univ] using h.continuousOn.integrableOn_compact
    (μ := π) (isCompact_univ : IsCompact (univ : Set (s × s)))

private theorem integrable_plan_curveIntegral (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] (ω : E →ᵇ (E →L[ℝ] ℝ)) :
    Integrable (fun z => curveIntegral ω (Path.segment (z.2 : E) z.1)) π := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have h : Continuous (fun z : s × s => curveIntegral ω (Path.segment (z.2 : E) z.1)) :=
    (compact_transport_segment_action_continuous ω.continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  simpa only [integrableOn_univ] using h.continuousOn.integrableOn_compact
    (μ := π) (isCompact_univ : IsCompact (univ : Set (s × s)))

/-- Integrating the segment action gives a bounded linear functional on
bounded continuous one-forms. -/
def compactTransportPlanIntegral (hs : IsCompact s) (π : Measure (s × s)) [IsFiniteMeasure π] :
    (E →ᵇ (E →L[ℝ] ℝ)) →L[ℝ] ℝ := by
  let linear : (E →ᵇ (E →L[ℝ] ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ∫ z, curveIntegral ω (Path.segment (z.2 : E) z.1) ∂π
      map_add' := by
        intro ω η
        rw [← integral_add (integrable_plan_curveIntegral hs π ω)
          (integrable_plan_curveIntegral hs π η)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact curveIntegral_fun_add (compact_transport_segment_integrable ω.continuous _ _)
          (compact_transport_segment_integrable η.continuous _ _)
      map_smul' := by
        intro c ω
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact curveIntegral_smul }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E →ᵇ (E →L[ℝ] ℝ)) (F := ℝ)
    linear (∫ z, ‖(z.1 : E) - z.2‖ ∂π) fun ω => ?_
  change ‖∫ z, curveIntegral ω (Path.segment (z.2 : E) z.1) ∂π‖ ≤ _
  calc
    _ ≤ ∫ z, ‖curveIntegral ω (Path.segment (z.2 : E) z.1)‖ ∂π :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖ω‖ * ‖(z.1 : E) - z.2‖ ∂π :=
      integral_mono (integrable_plan_curveIntegral hs π ω).norm
        ((integrable_plan_distance hs π).const_mul _) fun _ =>
          norm_curveIntegral_segment_le (fun x _ => ω.norm_coe_le_norm x)
    _ = _ := by rw [integral_const_mul, mul_comm]

theorem compact_transport_plan_integral_apply (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] (ω : E →ᵇ (E →L[ℝ] ℝ)) :
    compactTransportPlanIntegral hs π ω = ∫ z, curveIntegral ω (Path.segment (z.2 : E) z.1) ∂π :=
  rfl

/-- The integrated distance bounds the action on any unit-bounded form. -/
theorem compact_transport_plan_integral_norm_le (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] (ω : E →ᵇ (E →L[ℝ] ℝ)) (hω : ∀ x, ‖ω x‖ ≤ 1) :
    ‖compactTransportPlanIntegral hs π ω‖ ≤ ∫ z, ‖(z.1 : E) - z.2‖ ∂π := by
  rw [compact_transport_plan_integral_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (integrable_plan_curveIntegral hs π ω).norm
    (integrable_plan_distance hs π) fun z => ?_
  simpa only [one_mul] using
    (norm_curveIntegral_segment_le (a := (z.2 : E)) (b := (z.1 : E))
      (ω := ω) (fun x _ => hω x))

end MathLibrary.GeometricMeasureTheory
