import MathLibrary.MathematicalRheology.TwoBranchSampling
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Common observations for one and two nearby relaxation branches -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped Topology

/-- Splitting one weighted node preserves the first two samples. The following
two changes are the explicit quadratic expressions from the exercise.

Math Workspace anchor: h-6526001ffb357730
-/
theorem split_branch_sample_differences (g z δ : ℝ) :
    twoBranchSample g (z - δ) g (z + δ) 0 = 2 * g ∧
    twoBranchSample g (z - δ) g (z + δ) 1 = (2 * g) * z ∧
    twoBranchSample g (z - δ) g (z + δ) 2 - (2 * g) * z ^ 2 = 2 * g * δ ^ 2 ∧
    twoBranchSample g (z - δ) g (z + δ) 3 - (2 * g) * z ^ 3 = 6 * g * z * δ ^ 2 := by
  unfold twoBranchSample
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- For any finite sampling window and positive error tolerance, one branch and
two distinct nearby branches have a common list of allowed observations.

Math Workspace anchor: h-6526001ffb357730
-/
theorem split_branches_common_observations (K : ℕ) {g z ε : ℝ}
    (hg : 0 < g) (hz : 0 < z) (hz₁ : z < 1) (hε : 0 < ε) :
    0 < 2 * g ∧ ∃ δ > 0,
      0 < z - δ ∧ z - δ < z + δ ∧ z + δ < 1 ∧
      ∃ observations : Fin (K + 1) → ℝ, ∀ i,
        |observations i - (2 * g) * z ^ (i : ℕ)| ≤ ε ∧
        |observations i - twoBranchSample g (z - δ) g (z + δ) i| ≤ ε := by
  let gap (i : Fin (K + 1)) (δ : ℝ) :=
    twoBranchSample g (z - δ) g (z + δ) i - (2 * g) * z ^ (i : ℕ)
  have hZero (i : Fin (K + 1)) : gap i 0 = 0 := by
    simp only [gap, twoBranchSample, sub_zero, add_zero]
    ring
  have hContinuous (i : Fin (K + 1)) : Continuous (gap i) := by
    unfold gap twoBranchSample
    exact ((continuous_const.mul ((continuous_const.sub continuous_id).pow _)).add
      (continuous_const.mul ((continuous_const.add continuous_id).pow _))).sub continuous_const
  have hClose : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, |gap i δ| < 2 * ε := by
    refine eventually_all.mpr ?_
    intro i
    have hAt : ContinuousAt (gap i) 0 := (hContinuous i).continuousAt
    have h := Metric.tendsto_nhds.mp hAt (2 * ε) (by linarith)
    simpa only [hZero, Real.dist_eq, sub_zero] using h
  have hBelowZ : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < z := Iio_mem_nhds hz
  have hBelowOne : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 - z := Iio_mem_nhds (sub_pos.mpr hz₁)
  have hNear : {δ : ℝ | δ < z ∧ δ < 1 - z ∧ ∀ i, |gap i δ| < 2 * ε} ∈ 𝓝 0 :=
    hBelowZ.and (hBelowOne.and hClose)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδmem : δ ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ] using half_lt_self hr
  obtain ⟨hLower, hUpper, hError⟩ := hball hδmem
  refine ⟨by linarith, δ, hδ, sub_pos.mpr hLower, by linarith, by linarith, ?_⟩
  refine ⟨fun i => (twoBranchSample g (z - δ) g (z + δ) i + (2 * g) * z ^ (i : ℕ)) / 2, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := abs_lt.mp (hError i)
  dsimp only [gap] at hl hu
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end MathLibrary.MathematicalRheology
