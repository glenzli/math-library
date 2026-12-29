import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.NestedDisksLayerIntegrals
import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.NestedDisksRadialTest
import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.PlanarDiskDivergence

noncomputable section

open MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Plane" => 𝔼[2]
local notation "disk" R => ball (0 : Plane) R
local notation "γ" => unit_circle_parametrization

/-- Distributional total variation, defined by testing the original Lebesgue
density against divergences of compactly supported unit-bounded vector fields. -/
def euclideanDistributionalVariation {d : ℕ} (u : 𝔼[d] → ℝ) : ℝ≥0∞ :=
  ⨆ φ : {φ : 𝔼[d] → 𝔼[d] // BVVectorTestAdmissible φ},
    ENNReal.ofReal (∫ x, u x * bvEuclideanDivergence φ.val x)

private theorem disk_unit_parameter_norm (t : ℝ) : ‖γ t‖ = 1 := by
  have h : ‖γ t‖ ^ 2 = Real.cos t ^ 2 + Real.sin t ^ 2 := by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq (γ t)
  rw [add_comm, Real.sin_sq_add_cos_sq] at h
  simpa [Real.sqrt_sq (norm_nonneg (γ t))] using congrArg Real.sqrt h

private theorem disk_boundary_norm {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : ‖R • γ t‖ = R := by
  rw [norm_smul, Real.norm_of_nonneg hR, disk_unit_parameter_norm, mul_one]

private theorem disk_flux_le {R : ℝ} (hR : 0 < R) {φ : Plane → Plane}
    (hφ : BVVectorTestAdmissible φ) :
    (∫ x in disk R, bvEuclideanDivergence φ x) ≤ 2 * Real.pi * R := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t =>
    (threeHalfCircle_hasDerivAt t).continuousAt
  have hC : Continuous (fun t => ⟪φ (R • γ t), γ t⟫_ℝ) :=
    (hφ.1.continuous.comp (continuous_const.smul hγ)).inner hγ
  have hT : 0 ≤ 2 * Real.pi := by positivity
  have hi : (∫ t in 0..(2 * Real.pi), ⟪φ (R • γ t), γ t⟫_ℝ) ≤ ∫ _t in 0..(2 * Real.pi), (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on hT (hC.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro t _
    refine (real_inner_le_norm _ _).trans ?_
    rw [disk_unit_parameter_norm, mul_one]
    exact hφ.2.2 _
  rw [planar_disk_integral_divergence hR hφ.1]
  calc
    _ ≤ R * (∫ _t in 0..(2 * Real.pi), (1 : ℝ)) := mul_le_mul_of_nonneg_left hi hR.le
    _ = _ := by simp [mul_comm]

private theorem disk_flux_eq_on_normal {R : ℝ} (hR : 0 < R) {φ : Plane → Plane}
    (hφ : ContDiff ℝ 1 φ) (hNormal : ∀ x, ‖x‖ = R → φ x = ‖x‖⁻¹ • x) :
    (∫ x in disk R, bvEuclideanDivergence φ x) = 2 * Real.pi * R := by
  have hFlux (t : ℝ) : ⟪φ (R • γ t), γ t⟫_ℝ = 1 := by
    rw [hNormal _ (disk_boundary_norm hR.le t), disk_boundary_norm hR.le t, smul_smul,
      inv_mul_cancel₀ hR.ne', one_smul, real_inner_self_eq_norm_sq, disk_unit_parameter_norm, one_pow]
  rw [planar_disk_integral_divergence hR hφ]
  simp [hFlux, mul_comm]

/-- The perimeter of a true disk, measured by the distributional supremum. -/
theorem bv_euclidean_perimeter_centered_disk {R : ℝ} (hR : 0 < R) :
    bvEuclideanPerimeter (disk R) = ENNReal.ofReal (2 * Real.pi * R) := by
  apply le_antisymm
  · apply iSup_le
    intro φ
    exact ENNReal.ofReal_le_ofReal (disk_flux_le hR φ.property)
  · obtain ⟨φ, hφ, hs, hu, hn⟩ := exists_nested_disks_radial_test hR (le_refl R)
    have hC : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    let v : {v : Plane → Plane // BVVectorTestAdmissible v} := ⟨φ, hC, hs, hu⟩
    have heq := disk_flux_eq_on_normal hR hC (fun x hx => hn x hx.ge hx.le)
    exact heq ▸ le_iSup (fun ψ : {v : Plane → Plane // BVVectorTestAdmissible v} =>
      ENNReal.ofReal (∫ x in disk R, bvEuclideanDivergence ψ.val x)) v

private theorem disk_divergence_integrableOn (R : ℝ) {φ : Plane → Plane} (hφ : ContDiff ℝ 1 φ) :
    IntegrableOn (bvEuclideanDivergence φ) (disk R) := by
  have h : Continuous (bvEuclideanDivergence φ) := by
    simp only [funext (bv_euclidean_divergence_eq_sum φ)]
    exact continuous_finset_sum _ fun i _ => continuous_const.inner
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private theorem nested_disks_divergence_split (r R : ℝ) {φ : Plane → Plane} (hφ : ContDiff ℝ 1 φ) :
    (∫ x, nestedDisksFunction r R x * bvEuclideanDivergence φ x) =
      (∫ x in disk R, bvEuclideanDivergence φ x) + (∫ x in disk r, bvEuclideanDivergence φ x) := by
  have hp : (fun x => nestedDisksFunction r R x * bvEuclideanDivergence φ x) =
      fun x => (disk R).indicator (bvEuclideanDivergence φ) x +
        (disk r).indicator (bvEuclideanDivergence φ) x := by
    funext x
    by_cases hR : x ∈ disk R <;> by_cases hr : x ∈ disk r <;>
      simp [nestedDisksFunction, hR, hr, add_mul]
  rw [hp, integral_add, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
  · exact (disk_divergence_integrableOn R hφ).integrable_indicator measurableSet_ball
  · exact (disk_divergence_integrableOn r hφ).integrable_indicator measurableSet_ball

/-- The true sum of the two jumps is the distributional total variation. The
same smooth normal field attains the two disk bounds simultaneously. -/
theorem nested_disks_distributional_variation {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    euclideanDistributionalVariation (nestedDisksFunction r R) =
      ENNReal.ofReal (2 * Real.pi * (R + r)) := by
  have hR := hr.trans_le hrR
  apply le_antisymm
  · apply iSup_le
    intro φ
    apply ENNReal.ofReal_le_ofReal
    rw [nested_disks_divergence_split r R φ.property.1]
    linarith [disk_flux_le hR φ.property, disk_flux_le hr φ.property]
  · obtain ⟨φ, hφ, hs, hu, hn⟩ := exists_nested_disks_radial_test hr hrR
    have hC : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    let v : {v : Plane → Plane // BVVectorTestAdmissible v} := ⟨φ, hC, hs, hu⟩
    have heq₁ := disk_flux_eq_on_normal hR hC (fun x hx => hn x (hx ▸ hrR) hx.le)
    have heq₂ := disk_flux_eq_on_normal hr hC (fun x hx => hn x hx.ge (hx.symm ▸ hrR))
    have heq : (∫ x, nestedDisksFunction r R x * bvEuclideanDivergence φ x) = 2 * Real.pi * (R + r) := by
      rw [nested_disks_divergence_split r R hC, heq₁, heq₂]
      ring
    exact heq ▸ le_iSup (fun ψ : {v : Plane → Plane // BVVectorTestAdmissible v} =>
      ENNReal.ofReal (∫ x, nestedDisksFunction r R x * bvEuclideanDivergence ψ.val x)) v

/-- Every nonempty nonnegative level attains the planar perimeter bound. -/
theorem nested_disks_nonempty_layer_sharp {r R t : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ht : 0 ≤ t) (h₂ : t < 2) :
    (bvEuclideanPerimeter (nestedDisksSuperlevel r R t)).toReal =
      (2 * Real.sqrt Real.pi) * Real.sqrt ((volume : Measure Plane).real (nestedDisksSuperlevel r R t)) := by
  have h {a : ℝ} (ha : 0 < a) : (bvEuclideanPerimeter (disk a)).toReal =
      (2 * Real.sqrt Real.pi) * Real.sqrt ((volume : Measure Plane).real (disk a)) := by
    rw [bv_euclidean_perimeter_centered_disk ha, ENNReal.toReal_ofReal (by positivity),
      nested_disks_ball_volume_real ha.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha.le]
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [nested_disks_superlevel_eq hrR ht, if_pos h₂]
  split_ifs
  · exact h (hr.trans_le hrR)
  · exact h hr

/-- The coarea identity for these actual levels and the distributional test
supremum of the original function.

Math Workspace anchor: h-e81b67dffce701df
-/
theorem nested_disks_layer_perimeter_integral {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ t in Ioi (0 : ℝ), (bvEuclideanPerimeter (nestedDisksSuperlevel r R t)).toReal) =
      (euclideanDistributionalVariation (nestedDisksFunction r R)).toReal := by
  have hR := hr.trans_le hrR
  have heq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      (bvEuclideanPerimeter (nestedDisksSuperlevel r R t)).toReal =
        (2 * Real.sqrt Real.pi) * Real.sqrt ((volume : Measure Plane).real (nestedDisksSuperlevel r R t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 : 0 ≤ t := (mem_Ioi.mp ht).le
    by_cases h₂ : t < 2
    · exact nested_disks_nonempty_layer_sharp hr hrR h0 h₂
    · rw [nested_disks_superlevel_eq hrR h0, if_neg h₂, if_neg (not_lt_of_ge (by linarith : 1 ≤ t))]
      simp [bvEuclideanPerimeter]
  rw [integral_congr_ae heq, integral_const_mul, nested_disks_layer_area_integral hr.le hrR,
    nested_disks_distributional_variation hr hrR, ENNReal.toReal_ofReal (by positivity)]
  linear_combination (2 * (R + r)) * Real.sq_sqrt Real.pi_pos.le

/-- The two actual layers both attain isoperimetry, but the `L²` norm is strictly
less than total variation divided by the sharp planar constant.

Math Workspace anchor: h-fb1e1315989a8b01
-/
theorem nested_disks_bv_sharp_layer_gap {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    let A := ∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real (nestedDisksSuperlevel r R t))
    let V := (euclideanDistributionalVariation (nestedDisksFunction r R)).toReal
    let B := (eLpNorm (nestedDisksFunction r R) 2 volume).toReal
    A = V / (2 * Real.sqrt Real.pi) ∧ A ^ 2 - B ^ 2 = 2 * Real.pi * r * (R - r) ∧ B < A := by
  dsimp only
  refine ⟨?_, nested_disks_layer_gap hr hrR⟩
  have hR := hr.trans hrR
  rw [nested_disks_layer_area_integral hr.le hrR.le, nested_disks_distributional_variation hr hrR.le,
    ENNReal.toReal_ofReal (by positivity)]
  have hPos := Real.sqrt_pos.2 Real.pi_pos
  apply (eq_div_iff (by positivity : 2 * Real.sqrt Real.pi ≠ 0)).2
  linear_combination (2 * (R + r)) * Real.sq_sqrt Real.pi_pos.le

end MathLibrary.GeometricMeasureTheory
