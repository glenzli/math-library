import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportMeasureCurrents
import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportPlanIntegral

/-! # A compact normal one-current from a finite partial plan -/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Distributions ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def planSegments (s : Set E) : Set E :=
  (fun q : E × E × ℝ => AffineMap.lineMap q.1 q.2.1 q.2.2) ''
    (s ×ˢ (s ×ˢ Icc (0 : ℝ) 1))

private theorem isCompact_planSegments {s : Set E} (hs : IsCompact s) :
    IsCompact (planSegments s) :=
  (hs.prod (hs.prod isCompact_Icc)).image AffineMap.lineMap_continuous_uncurry

private theorem segment_subset_planSegments {s : Set E} {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) : segment ℝ y x ⊆ planSegments s := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(y, x, t), ⟨hy, hx, ht⟩, rfl⟩

variable [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- Integration over oriented segments from the negative to the positive
endpoint of a finite product plan on a compact carrier. -/
def compactTransportPlanCurrent (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] : EuclideanOneCurrent E :=
  (compactTransportPlanIntegral hs π).comp (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem compact_transport_plan_current_apply (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] (ω : EuclideanOneTest E) :
    compactTransportPlanCurrent hs π ω =
      ∫ z, curveIntegral (ω : E → E →L[ℝ] ℝ) (Path.segment (z.2 : E) z.1) ∂π :=
  rfl

/-- The boundary is the positive marginal minus the negative marginal. -/
theorem compact_transport_plan_current_boundary (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] :
    euclideanCurrentBoundary (compactTransportPlanCurrent hs π) =
      compactTransportMeasureCurrent (π.map Prod.fst) - compactTransportMeasureCurrent (π.map Prod.snd) := by
  ext φ
  rw [euclideanCurrentBoundary_apply, compact_transport_plan_current_apply,
    compact_transport_measure_current_marginal_difference_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hd : ((TestFunction.fderivCLM ℝ ⊤ ⊤ φ : EuclideanOneTest E) : E → E →L[ℝ] ℝ) =
      fderiv ℝ (φ : E → ℝ) := funext (euclideanTest_fderiv_apply φ)
  rw [hd]
  exact compact_transport_segment_action_boundary (φ.contDiff.of_le (by simp)) z.1 z.2

/-- The mass bound is the integral of the original Euclidean distance. -/
theorem compact_transport_plan_current_mass_le (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] : euclideanCurrentMass (compactTransportPlanCurrent hs π) ≤
      ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
  refine euclidean_current_mass_le _ fun ω hω => ENNReal.ofReal_le_ofReal ?_
  rw [← Real.norm_eq_abs]
  simpa only [compactTransportPlanCurrent, ContinuousLinearMap.comp_apply,
    Subtype.dist_eq, dist_eq_norm] using compact_transport_plan_integral_norm_le hs π
    (TestFunction.toBoundedContinuousFunctionCLM ℝ ω) hω

private theorem compact_transport_plan_current_supportedIn_segments
    (hs : IsCompact s) (π : Measure (s × s)) [IsFiniteMeasure π] :
    EuclideanCurrentSupportedIn (compactTransportPlanCurrent hs π) (planSegments s) := by
  intro ω hd
  rw [compact_transport_plan_current_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  refine compact_transport_segment_action_eq_zero_of_vanishes fun x hx => ?_
  have hx' : x ∈ planSegments s := segment_subset_planSegments z.1.property z.2.property hx
  by_contra hNonzero
  exact Set.disjoint_left.mp hd (subset_tsupport _ hNonzero) hx'

theorem compact_transport_plan_current_isCompactNormal (hs : IsCompact s) (π : Measure (s × s))
    [IsFiniteMeasure π] : IsCompactNormalEuclideanOneCurrent (compactTransportPlanCurrent hs π) := by
  refine ⟨⟨⟨planSegments s, isCompact_planSegments hs,
    compact_transport_plan_current_supportedIn_segments hs π⟩,
    ((compact_transport_plan_current_mass_le hs π).trans_lt ENNReal.ofReal_lt_top).ne⟩, ?_⟩
  rw [compact_transport_plan_current_boundary]
  exact (compact_transport_measure_current_sub_isCompactFinite
    (π.map Prod.fst) (π.map Prod.snd) hs).2

end MathLibrary.GeometricMeasureTheory
