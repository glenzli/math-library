import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set
open scoped ENNReal Gradient Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Squared positive part of the displacement from the end of the plateau.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
noncomputable def plateauHeight (u : ℝ) : ℝ := (max (u - 1) 0) ^ 2

/-- The actual Euclidean domain of the example is the open rectangle.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
def plateauDomain : Set 𝔼[2] :=
  (fun z : 𝔼[2] => (z 0, z 1)) ⁻¹' (Ioo (0 : ℝ) 3 ×ˢ Ioo 0 1)

/-- The surface height is independent of the vertical coordinate of its
Euclidean parameter.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
noncomputable def plateauMap (z : 𝔼[2]) : ℝ := plateauHeight (z 0)

/-- The squared positive part agrees with the two prescribed branches,
including the common value at their join.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauMap_piecewise (z : 𝔼[2]) :
    plateauMap z = if z 0 ≤ 1 then 0 else (z 0 - 1) ^ 2 := by
  by_cases h : z 0 ≤ 1
  · simp [plateauMap, plateauHeight, h]
  · simp [plateauMap, plateauHeight, h, max_eq_left (sub_nonneg.2 (le_of_not_ge h))]

/-- The actual scalar derivative extends continuously across the plateau join.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauHeight_hasDerivAt (u : ℝ) :
    HasDerivAt plateauHeight (2 * max (u - 1) 0) u := by
  rcases lt_trichotomy u 1 with hu | rfl | hu
  · have hEq : plateauHeight =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      simp [plateauHeight, (mem_Iio.1 hx).le]
    rw [max_eq_right (sub_nonpos.2 hu.le), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hEq
  · have hSlope : slope plateauHeight 1 = fun v => max (v - 1) 0 := by
      funext v
      by_cases h : v ≤ 1
      · simp [slope_def_field, plateauHeight, max_eq_right (sub_nonpos.2 h)]
      · have hp : 0 < v - 1 := sub_pos.2 (lt_of_not_ge h)
        simp [slope_def_field, plateauHeight, max_eq_left hp.le, pow_two, hp.ne']
    have hCont : Continuous (fun v : ℝ => max (v - 1) 0) := by fun_prop
    rw [show 2 * max ((1 : ℝ) - 1) 0 = 0 by norm_num, hasDerivAt_iff_tendsto_slope, hSlope]
    simpa using (hCont.tendsto 1).mono_left nhdsWithin_le_nhds
  · have hEq : plateauHeight =ᶠ[𝓝 u] (fun x => (x - 1) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      simp [plateauHeight, max_eq_left (sub_nonneg.2 (mem_Ioi.1 hx).le)]
    rw [max_eq_left (sub_nonneg.2 hu.le)]
    exact (by simpa using ((hasDerivAt_id u).sub_const 1).pow 2 :
      HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (u - 1)) u).congr_of_eventuallyEq hEq

private theorem plateauHeight_contDiff : ContDiff ℝ 1 plateauHeight := by
  apply contDiff_one_iff_deriv.2
  refine ⟨fun u => (plateauHeight_hasDerivAt u).differentiableAt, ?_⟩
  rw [show deriv plateauHeight = (fun u => 2 * max (u - 1) 0) from
    funext fun u => (plateauHeight_hasDerivAt u).deriv]
  fun_prop

/-- The joining derivative is continuous, so the Euclidean function is
`C¹` on the open rectangle.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauMap_contDiff : ContDiff ℝ 1 plateauMap :=
  plateauHeight_contDiff.comp (contDiff_piLp_apply 2)

/-- The two components of the actual Riesz gradient are the continuous
one-dimensional derivative and zero.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauMap_gradient (z : 𝔼[2]) :
    ∇ plateauMap z = PiLp.single 2 (0 : Fin 2) (2 * max (z 0 - 1) 0) := by
  have hd := (plateauHeight_hasDerivAt (z 0)).comp_hasFDerivAt z
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z (0 : Fin 2))
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.2
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro w
  simpa [InnerProductSpace.toDual_apply_apply, smul_eq_mul] using
    EuclideanSpace.inner_single_left (0 : Fin 2) (2 * max (z 0 - 1) 0) w

/-- The exact Euclidean gradient length, also valid at the join.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauMap_norm_gradient (z : 𝔼[2]) :
    ‖∇ plateauMap z‖ = 2 * max (z 0 - 1) 0 := by
  rw [plateauMap_gradient, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]

theorem plateauHeight_nonneg (x : ℝ) : 0 ≤ plateauHeight x := sq_nonneg _

theorem plateauHeight_eq_zero_iff (x : ℝ) : plateauHeight x = 0 ↔ x ≤ 1 := by
  simp [plateauHeight]

theorem plateauHeight_eq_positive_iff {x t : ℝ} (ht : 0 < t) :
    plateauHeight x = t ↔ x = 1 + Real.sqrt t := by
  have hs := Real.sqrt_pos.2 ht
  by_cases hx : x ≤ 1
  · have hne : x ≠ 1 + Real.sqrt t := by linarith
    simp [plateauHeight, max_eq_right (sub_nonpos.2 hx), ht.ne, hne]
  · have hp : 0 ≤ x - 1 := sub_nonneg.2 (le_of_not_ge hx)
    rw [plateauHeight, max_eq_left hp]
    constructor
    · intro h
      have hSqrt := Real.sqrt_sq hp
      rw [h] at hSqrt
      linarith
    · intro h
      rw [h, show 1 + Real.sqrt t - 1 = Real.sqrt t by ring, Real.sq_sqrt ht.le]

end MathLibrary.GeometricMeasureTheory
