import MathLibrary.GeometricMeasureTheory.BallMass.HausdorffContentAtTop
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

/-- Positive power-law growth bounds on all positive-radius closed balls force
all singleton masses to vanish, including at the centers of the balls.

Math Workspace anchor: h-49e9f46179ba2e1a
-/
theorem measure_singleton_eq_zero_of_closedBall_growth {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {A s : ℝ} (hs : 0 < s)
    (hBall : ∀ (x : X) (r : ℝ), 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal A * (ENNReal.ofReal r)^s)
    (x : X) : μ {x} = 0 := by
  have hContinuous : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal (0 : ℝ))) :=
    ENNReal.continuous_ofReal.continuousAt
  have hRad : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using hContinuous.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hLim := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (c := ENNReal.ofReal A) ENNReal.ofReal_ne_top hs).comp hRad
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hLim ?_) (zero_le _)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self hr.le))).trans (hBall x r hr)

private theorem measure_le_ediam_rpow_of_closedBall_growth {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hBall : ∀ (x : X) (r : ℝ), 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal A * (ENNReal.ofReal r)^s)
    (U : Set X) : μ U ≤ ENNReal.ofReal A * ediam U ^ s := by
  by_cases hTop : ediam U = ∞
  · rw [hTop, ENNReal.top_rpow_of_pos hs, ENNReal.mul_top (ENNReal.ofReal_pos.2 hA).ne']
    exact le_top
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hRadius : ENNReal.ofReal (diam U) = ediam U := ENNReal.ofReal_toReal hTop
  rcases (diam_nonneg (s := U)).eq_or_lt with hZero | hPos
  · have hSub : U.Subsingleton := ediam_eq_zero_iff.mp (by rw [← hRadius, ← hZero, ENNReal.ofReal_zero])
    letI : NoAtoms μ := ⟨measure_singleton_eq_zero_of_closedBall_growth μ hs hBall⟩
    rw [hSub.measure_zero μ]
    exact zero_le _
  · have hSub : U ⊆ closedBall x (diam U) := fun y hy => dist_le_diam_of_mem' hTop hy hx
    exact (measure_mono hSub).trans (hRadius ▸ hBall x (diam U) hPos)

/-- The reciprocal ball-growth constant gives an exact lower bound for
Hausdorff content, without restrictions on the cover sets.

Math Workspace anchor: h-49e9f46179ba2e1a
-/
theorem hausdorffContent_lower_of_closedBall_growth {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hBall : ∀ (x : X) (r : ℝ), 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal A * (ENNReal.ofReal r)^s)
    (E : Set X) : μ E / ENNReal.ofReal A ≤ hausdorffContent s E := by
  have hBound : (ENNReal.ofReal A)⁻¹ • μ.toOuterMeasure ≤ hausdorffContent s := by
    apply OuterMeasure.mkMetric'.le_pre.2
    intro U _
    rw [OuterMeasure.smul_apply, smul_eq_mul, Measure.coe_toOuterMeasure]
    calc
      _ ≤ (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal A * ediam U ^ s) :=
        mul_le_mul_of_nonneg_left (measure_le_ediam_rpow_of_closedBall_growth μ hA hs hBall U) (zero_le _)
      _ = _ := ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top
  rw [div_eq_mul_inv, mul_comm]
  simpa only [OuterMeasure.smul_apply, smul_eq_mul, Measure.coe_toOuterMeasure] using hBound E

/-- A nonzero finite Borel measure concentrated on a Borel set with the given
closed-ball growth bound forces positive Hausdorff measure and the true dimension lower bound.

Math Workspace anchor: h-49e9f46179ba2e1a
-/
theorem ball_mass_distribution_content_measure_and_dim {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {E : Set X}
    (hE : MeasurableSet E) (hSupport : μ Eᶜ = 0) (hNonzero : μ ≠ 0)
    {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hBall : ∀ (x : X) (r : ℝ), 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal (A * r ^ s)) :
    μ E / ENNReal.ofReal A ≤ hausdorffContent s E ∧ 0 < μH[s] E ∧ ENNReal.ofReal s ≤ dimH E := by
  have hWhole : μ E = μ univ := by
    simpa only [hSupport, add_zero] using measure_add_measure_compl (μ := μ) hE
  have hMass : μ E ≠ 0 := hWhole.symm ▸ Measure.measure_univ_ne_zero.mpr hNonzero
  have hNormalized (x : X) (r : ℝ) (hr : 0 < r) :
      μ (closedBall x r) ≤ ENNReal.ofReal A * (ENNReal.ofReal r)^s := by
    simpa only [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_rpow_of_nonneg hr.le hs.le] using hBall x r hr
  have hC := hausdorffContent_lower_of_closedBall_growth μ hA hs hNormalized E
  have hPos : 0 < μH[s] E := (ENNReal.div_pos hMass ENNReal.ofReal_ne_top).trans_le
    (hC.trans (hausdorffContent_le_hausdorffMeasure s E))
  exact ⟨hC, hPos, le_dimH_of_hausdorffMeasure_ne_zero (d := s.toNNReal) (by
    simpa only [Real.coe_toNNReal s hs.le] using hPos.ne')⟩

end MathLibrary.GeometricMeasureTheory
