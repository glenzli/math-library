import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Bounded

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem continuous_euclidean_pair {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (WithLp.toLp 2 ![f x, g x] : Plane)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

/-- After dilating either cusp branch, its speed-weighted parameter integral converges to the test
integral along the positive horizontal ray. -/
theorem tendsto_cusp_branch_parameter_test (σ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : Continuous φ) (hSupport : HasCompactSupport φ) :
    Tendsto
      (fun r : ℝ => ∫ u in Icc (0 : ℝ) r⁻¹,
        φ (WithLp.toLp 2 ![u, σ * (Real.sqrt r * (u * Real.sqrt u))]) *
          Real.sqrt (1 + (9 / 4) * (r * u)))
      (𝓝[>] 0) (𝓝 (∫ u in Ici (0 : ℝ), φ (WithLp.toLp 2 ![u, 0]))) := by
  obtain ⟨C, hC, hBall⟩ := hSupport.isBounded.subset_ball_lt 0 (0 : Plane)
  have hZero {u v : ℝ} (hu : C ≤ u) : φ (WithLp.toLp 2 ![u, v]) = 0 := by
    by_contra hNonzero
    have hNorm := PiLp.norm_apply_le (WithLp.toLp 2 ![u, v] : Plane) (0 : Fin 2)
    change ‖u‖ ≤ ‖(WithLp.toLp 2 ![u, v] : Plane)‖ at hNorm
    rw [Real.norm_of_nonneg (hC.le.trans hu)] at hNorm
    have hLt := hBall (subset_closure hNonzero)
    rw [mem_ball, dist_zero_right] at hLt
    exact (not_lt_of_ge (hu.trans hNorm)) hLt
  let F (r u : ℝ) := φ (WithLp.toLp 2 ![u, σ * (Real.sqrt r * (u * Real.sqrt u))]) *
    Real.sqrt (1 + (9 / 4) * (r * u))
  let G (u : ℝ) := φ (WithLp.toLp 2 ![u, 0])
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hSupport
  have hMNonneg : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  have hrTo : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hFixed : Tendsto (fun r => ∫ u in Icc 0 C, F r u) (𝓝[>] 0) (𝓝 (∫ u in Icc 0 C, G u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => M * Real.sqrt (1 + (9 / 4) * C)) ?_ ?_ ?_ ?_
    · apply Eventually.of_forall
      intro r
      have hCoordinates : Continuous (fun u : ℝ =>
          (WithLp.toLp 2 ![u, σ * (Real.sqrt r * (u * Real.sqrt u))] : Plane)) :=
        continuous_euclidean_pair continuous_id (by fun_prop)
      have hWeight : Continuous (fun u : ℝ => Real.sqrt (1 + (9 / 4) * (r * u))) := by fun_prop
      exact ((hφ.comp hCoordinates).mul hWeight).aestronglyMeasurable
    · filter_upwards [hrTo.eventually_lt_const zero_lt_one] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hru : r * u ≤ C := calc
        r * u ≤ 1 * u := mul_le_mul_of_nonneg_right hr.le hu.1
        _ = u := one_mul u
        _ ≤ C := hu.2
      have hWeight : Real.sqrt (1 + (9 / 4) * (r * u)) ≤ Real.sqrt (1 + (9 / 4) * C) :=
        Real.sqrt_le_sqrt (by linarith only [hru])
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (hM _) hWeight (Real.sqrt_nonneg _) hMNonneg
    · exact integrableOn_const (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ))).ne
    · apply Eventually.of_forall
      intro u
      have hCoordinates : Continuous (fun r : ℝ =>
          (WithLp.toLp 2 ![u, σ * (Real.sqrt r * (u * Real.sqrt u))] : Plane)) :=
        continuous_euclidean_pair continuous_const (by fun_prop)
      have hWeight : Continuous (fun r : ℝ => Real.sqrt (1 + (9 / 4) * (r * u))) := by fun_prop
      have hCont : Continuous (fun r => F r u) := (hφ.comp hCoordinates).mul hWeight
      simpa only [F, G, Real.sqrt_zero, zero_mul, mul_zero, add_zero, Real.sqrt_one, mul_one]
        using (hCont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hLimit : (∫ u in Ici 0, G u) = ∫ u in Icc 0 C, G u := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ici (fun _ hu => hu.1)
    intro u hu
    exact hZero (le_of_not_ge fun h => hu.2 ⟨hu.1, h⟩)
  change Tendsto (fun r => ∫ u in Icc 0 r⁻¹, F r u) (𝓝[>] 0) (𝓝 (∫ u in Ici 0, G u))
  rw [hLimit]
  refine hFixed.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hrTo.eventually_lt_const (inv_pos.mpr hC)] with r hr hSmall
  have hUpper : C ≤ r⁻¹ := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hC) hr).2 hSmall.le
  symm
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc (Icc_subset_Icc_right hUpper)
  intro u hu
  have hOutside : C ≤ u := le_of_not_ge fun h => hu.2 ⟨hu.1.1, h⟩
  exact mul_eq_zero_of_left (hZero hOutside) _

end MathLibrary.GeometricMeasureTheory
