import MathLibrary.Analysis.MetricCurveLipschitzObservables
import MathLibrary.Analysis.MetricDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- Where the actual relative metric speed and the scalar derivative both exist,
a Lipschitz observation cannot exceed its Lipschitz constant times that speed. -/
theorem abs_deriv_observation_le_lipschitz_mul_metric_speed {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {φ : X → ℝ} {K : ℝ≥0} {a b t m d : ℝ} (ht : t ∈ Ioo a b)
    (hLip : LipschitzWith K φ)
    (hMetric : Tendsto (fun h : ℝ => dist (γ (t + h)) (γ t) / |h|)
      (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ Icc a b}] 0) (𝓝 m))
    (hDeriv : HasDerivAt (φ ∘ γ) d t) : |d| ≤ (K : ℝ) * m := by
  have hShift : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
    have hc : ContinuousAt (fun h : ℝ => t + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using hc.tendsto
  have hClose : {h : ℝ | t + h ∈ Icc a b} ∈ 𝓝 0 :=
    hShift.eventually (Icc_mem_nhds ht.1 ht.2)
  have hRight : 𝓝[>] (0 : ℝ) ≤ 𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ Icc a b}] 0 := by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0),
      mem_nhdsWithin_of_mem_nhds hClose] with h hp hs
    exact ⟨(show 0 < h from hp).ne', hs⟩
  have hObservation : Tendsto (fun h : ℝ => |(φ (γ (t + h)) - φ (γ t)) / h|)
      (𝓝[>] 0) (𝓝 |d|) := by
    simpa only [Function.comp_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hDeriv.tendsto_slope_zero_right.abs
  have hScaled : Tendsto (fun h : ℝ => (K : ℝ) * (dist (γ (t + h)) (γ t) / |h|))
      (𝓝[>] 0) (𝓝 ((K : ℝ) * m)) :=
    tendsto_const_nhds.mul (hMetric.mono_left hRight)
  refine le_of_tendsto_of_tendsto hObservation hScaled (Filter.Eventually.of_forall ?_)
  intro h
  change |(φ (γ (t + h)) - φ (γ t)) / h| ≤ (K : ℝ) * (dist (γ (t + h)) (γ t) / |h|)
  rw [abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by simpa only [Real.dist_eq] using hLip.dist_le_mul (γ (t + h)) (γ t)) (abs_nonneg _)

/-- For a curve with interval-integral control, a real Lipschitz observable has an
absolute derivative bounded a.e. by the Lipschitz constant times the metric speed.

Math Workspace anchor: h-91900036fb69bd07 The a.e. observable speed bound and the vertical-axis counterexample.
-/
theorem exists_measurable_metric_speed_ae_deriv_observation_le {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {φ : X → ℝ} {K : ℝ≥0} {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (h : HasIntervalIntegralControlOn γ a b g) (hLip : LipschitzWith K φ) :
    ∃ m : ℝ → ℝ, Measurable m ∧ HasIntervalIntegralControlOn γ a b m ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        Tendsto (fun r : ℝ => dist (γ (t + r)) (γ t) / |r|)
          (𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0) (𝓝 (m t)) ∧
        HasDerivAt (φ ∘ γ) (deriv (φ ∘ γ) t) t ∧
        |deriv (φ ∘ γ) t| ≤ (K : ℝ) * m t := by
  obtain ⟨m, hMeasurable, hControl, hSpeed, _, _⟩ := exists_measurable_metric_speed hab h
  refine ⟨m, hMeasurable, hControl, ?_⟩
  have hInterior : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ Ioo a b :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hInterior, hSpeed, h.ae_deriv_comp_lipschitzWith_le hLip] with t ht hs hd
  exact ⟨hs, hd.1, abs_deriv_observation_le_lipschitz_mul_metric_speed ht hLip hs hd.1⟩

/-- The vertical Euclidean unit-speed curve has zero horizontal observation
and zero derivative of that observation.

Math Workspace anchor: h-91900036fb69bd07 The a.e. observable speed bound and the vertical-axis counterexample.
-/
theorem vertical_curve_zero_horizontal_observable :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => x 0
    Isometry γ ∧ LipschitzWith 1 φ ∧ (∀ t, φ (γ t) = 0) ∧
    (∀ t, HasDerivAt (φ ∘ γ) 0 t) ∧
    (∀ t, Tendsto (fun h : ℝ => dist (γ (t + h)) (γ t) / |h|) (𝓝[≠] 0) (𝓝 1)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => x 0
  change Isometry γ ∧ LipschitzWith 1 φ ∧ (∀ t, φ (γ t) = 0) ∧
    (∀ t, HasDerivAt (φ ∘ γ) 0 t) ∧
    (∀ t, Tendsto (fun h : ℝ => dist (γ (t + h)) (γ t) / |h|) (𝓝[≠] 0) (𝓝 1))
  have hIso : Isometry γ := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [γ, PiLp.dist_single_same]
  have hLip : LipschitzWith 1 φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [φ, NNReal.coe_one, one_mul] using PiLp.dist_apply_le x y (0 : Fin 2)
  have hZero (t : ℝ) : φ (γ t) = 0 := by
    norm_num [φ, γ, PiLp.single_apply]
  refine ⟨hIso, hLip, hZero, ?_, ?_⟩
  · intro t
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hZero)
  · intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := by simpa using hh
    rw [hIso.dist_eq, Real.dist_eq, add_sub_cancel_left, div_self (abs_ne_zero.mpr hne)]

end MathLibrary.Analysis
