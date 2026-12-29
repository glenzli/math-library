import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Weak convergence under uniformly small measurable moves -/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MeasurableSpace K]

/-- A measurable map of the carrier preserves the total mass of a finite measure. -/
theorem finite_measure_map_mass_eq (μ : FiniteMeasure K) {q : K → K}
    (hq : Measurable q) : (μ.map q).mass = μ.mass := by
  change μ.map q univ = μ univ
  simpa only [preimage_univ] using μ.map_apply hq MeasurableSet.univ

variable [MetricSpace K] [BorelSpace K]

private theorem finite_measure_map_integral_error_le (μ : FiniteMeasure K) {q : K → K}
    (hq : Measurable q) (f : K →ᵇ ℝ) {b : ℝ} (h : ∀ x, |f (q x) - f x| ≤ b) :
    |(∫ x, f x ∂(μ.map q : Measure K)) - (∫ x, f x ∂(μ : Measure K))| ≤
      b * (μ : Measure K).real univ := by
  have hInt : Integrable (fun x => f (q x)) (μ : Measure K) :=
    (f.integrable (μ.map q : Measure K)).comp_measurable hq
  rw [FiniteMeasure.toMeasure_map, integral_map hq.aemeasurable f.continuous.aestronglyMeasurable,
    ← integral_sub hInt (f.integrable (μ : Measure K))]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x

/-- The change in a Lipschitz test integral is bounded by the Lipschitz
constant times the displacement bound and the total mass. -/
theorem finite_measure_map_lipschitz_integral_error_le (μ : FiniteMeasure K) {q : K → K}
    (hq : Measurable q) (f : K →ᵇ ℝ) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {ε : ℝ} (hMove : ∀ x, dist x (q x) ≤ ε) :
    |(∫ x, f x ∂(μ.map q : Measure K)) - (∫ x, f x ∂(μ : Measure K))| ≤
      (L : ℝ) * ε * (μ : Measure K).real univ := by
  refine finite_measure_map_integral_error_le μ hq f fun x => ?_
  rw [← Real.dist_eq]
  refine (hLip.dist_le_mul (q x) x).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  simpa only [dist_comm] using hMove x

/-- Pushforwards by measurable maps tending uniformly to the identity on
a compact carrier converge in the weak topology of finite measures. -/
theorem finite_measure_tendsto_map_of_distance_le [CompactSpace K]
    (μ : FiniteMeasure K) {q : ℕ → K → K} {ε : ℕ → ℝ}
    (hq : ∀ n, Measurable (q n)) (hε : Tendsto ε atTop (𝓝 0))
    (hMove : ∀ n x, dist x (q n x) ≤ ε n) :
    Tendsto (fun n => μ.map (q n)) atTop (𝓝 μ) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let m := (μ : Measure K).real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hDen : 0 < m + 1 := by positivity
  let c := η / (m + 1)
  have hc : 0 < c := div_pos hη hDen
  have hBudget : c * m < η := calc
    _ < c * (m + 1) := mul_lt_mul_of_pos_left (by linarith) hc
    _ = η := div_mul_cancel₀ η hDen.ne'
  obtain ⟨r, hr, hUniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) c hc
  filter_upwards [(tendsto_order.mp hε).2 r hr] with n hn
  rw [Real.dist_eq]
  refine (finite_measure_map_integral_error_le μ (hq n) f (b := c) ?_).trans_lt hBudget
  intro x
  rw [← Real.dist_eq]
  apply (hUniform ?_).le
  rw [dist_comm]
  exact (hMove n x).trans_lt hn

end MathLibrary.GeometricMeasureTheory
