import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergy
import MathLibrary.GeometricMeasureTheory.RieszBallCounting.RieszRadialIntegrals

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The integral of the actual closed-ball masses over all centers in the measure. -/
noncomputable def rieszClosedBallCount {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, μ (closedBall x r) ∂μ

private def closedBallRelation {X : Type*} [MetricSpace X] (r : ℝ) : Set (X × X) :=
  {z | dist z.2 z.1 ≤ r}

private theorem measurableSet_closedBallRelation {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (r : ℝ) :
    MeasurableSet (closedBallRelation (X := X) r) :=
  measurableSet_le (measurable_snd.dist measurable_fst) measurable_const

/-- The closed-ball count is precisely the product measure of the pairs at distance at most the radius.

Math Workspace anchor: h-cbe95b308a56d4e1
-/
theorem measure_prod_closedBallRelation_eq_rieszClosedBallCount {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (r : ℝ) :
    (μ.prod μ) {z : X × X | dist z.2 z.1 ≤ r} = rieszClosedBallCount μ r :=
  Measure.prod_apply (measurableSet_closedBallRelation r)

/-- The actual Riesz energy is the closed-ball count integrated against the exact radial weight.

Math Workspace anchor: h-cbe95b308a56d4e1
-/
theorem rieszEnergy_eq_closedBall_lintegral {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    rieszEnergy μ t = ENNReal.ofReal t * ∫⁻ r in Ioi (0 : ℝ), rieszRadialWeight t r * rieszClosedBallCount μ r := by
  let ρ : Measure ℝ := volume.restrict (Ioi 0)
  let g (r : ℝ) : X × X → ℝ≥0∞ := (closedBallRelation r).indicator fun _ => rieszRadialWeight t r
  let G : Set (ℝ × (X × X)) := {p | dist p.2.2 p.2.1 ≤ p.1}
  have hG : MeasurableSet G := measurableSet_le (measurable_snd.snd.dist measurable_snd.fst) measurable_fst
  have hWeight : Measurable (rieszRadialWeight t) :=
    ENNReal.continuous_rpow_const.measurable.comp ENNReal.continuous_ofReal.measurable
  have hg : Measurable (uncurry g) := (hWeight.comp measurable_fst).indicator hG
  have hInner : Measurable (fun z => ∫⁻ r, g r z ∂ρ) := hg.lintegral_prod_left'
  have hPair (z : X × X) : rieszKernel t z.1 z.2 = ENNReal.ofReal t * ∫⁻ r, g r z ∂ρ := by
    rw [rieszKernel, edist_dist, dist_comm z.1 z.2, riesz_distance_eq_closed_tail_lintegral ht dist_nonneg]
    rfl
  have hWeighted (r : ℝ) :
      (∫⁻ z, g r z ∂μ.prod μ) = rieszRadialWeight t r * rieszClosedBallCount μ r := by
    change (∫⁻ z, (closedBallRelation r).indicator (fun _ => rieszRadialWeight t r) z ∂μ.prod μ) = _
    rw [lintegral_indicator (measurableSet_closedBallRelation r), lintegral_const, Measure.restrict_apply_univ]
    rw [show (μ.prod μ) (closedBallRelation r) = rieszClosedBallCount μ r from
      measure_prod_closedBallRelation_eq_rieszClosedBallCount μ r]
  calc
    rieszEnergy μ t = ∫⁻ z : X × X, rieszKernel t z.1 z.2 ∂μ.prod μ := rieszEnergy_eq_lintegral_prod μ t
    _ = ∫⁻ z, ENNReal.ofReal t * (∫⁻ r, g r z ∂ρ) ∂μ.prod μ := lintegral_congr hPair
    _ = ENNReal.ofReal t * ∫⁻ z, ∫⁻ r, g r z ∂ρ ∂μ.prod μ := lintegral_const_mul _ hInner
    _ = ENNReal.ofReal t * ∫⁻ r, ∫⁻ z, g r z ∂μ.prod μ ∂ρ := by
      exact congrArg (fun c : ℝ≥0∞ => ENNReal.ofReal t * c)
        (lintegral_lintegral_swap (μ := ρ) (ν := μ.prod μ) hg.aemeasurable).symm
    _ = _ := congrArg (fun c : ℝ≥0∞ => ENNReal.ofReal t * c) (lintegral_congr hWeighted)

end MathLibrary.GeometricMeasureTheory
