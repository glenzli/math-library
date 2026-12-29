import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPerimeter.BVVectorTestDuality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A smooth compactly supported vector field agreeing with the genuine outer normal
on every centered circle of radius between `r` and `R`. -/
theorem exists_nested_disks_radial_test {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ F : Plane → Plane, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x, ‖F x‖ ≤ 1) ∧ ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → F x = ‖x‖⁻¹ • x := by
  let inner : ContDiffBump (0 : Plane) := ⟨r / 2, r, by positivity, by linarith⟩
  let outer : ContDiffBump (0 : Plane) := ⟨R, R + 1, hr.trans_le hrR, lt_add_one R⟩
  let gain (x : Plane) : ℝ := outer x * (1 - inner x)
  let normal (x : Plane) : Plane := ‖x‖⁻¹ • x
  let F (x : Plane) := gain x • normal x
  have hGain : ContDiff ℝ ∞ gain := (outer.contDiff : ContDiff ℝ ∞ (outer : Plane → ℝ)).mul
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : Plane => (1 : ℝ))).sub inner.contDiff)
  have hSmooth : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      refine (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Plane => (0 : Plane)) 0).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : Plane) inner.rIn_pos] with y hy
      have hyI := inner.one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [F, gain, hyI]
    · exact hGain.contDiffAt.smul (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)
  have hCompact : HasCompactSupport F := by
    have heq : ((outer : Plane → ℝ) • fun x => (1 - inner x) • normal x) = F := by
      funext x
      change outer x • ((1 - inner x) • normal x) = (outer x * (1 - inner x)) • normal x
      exact smul_smul _ _ _
    rw [← heq]
    exact outer.hasCompactSupport.smul_right
  refine ⟨F, hSmooth, hCompact, ?_, ?_⟩
  · intro x
    have hn : ‖normal x‖ ≤ 1 := by
      by_cases hx : x = 0
      · simp [normal, hx]
      · change ‖‖x‖⁻¹ • x‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hg0 : 0 ≤ gain x := mul_nonneg outer.nonneg (sub_nonneg.mpr inner.le_one)
    have hg1 : gain x ≤ 1 := mul_le_one₀ outer.le_one (sub_nonneg.mpr inner.le_one) (by linarith [inner.nonneg (x := x)])
    change ‖gain x • normal x‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg0]
    exact mul_le_one₀ hg1 (norm_nonneg _) hn
  · intro x hx hR
    have hi : inner x = 0 := inner.zero_of_le_dist (by simpa using hx)
    have ho : outer x = 1 := outer.one_of_mem_closedBall (by simpa using hR)
    simp [F, gain, hi, ho, normal]

end MathLibrary.GeometricMeasureTheory
