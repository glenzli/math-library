import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportGap

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
Directions in the closed unit ball for which the support value is finite.
Math Workspace anchor: h-e602edfcf10c8599
-/
def finiteSupportBallDirections (C : Set E) : Set E :=
  {u | ‖u‖ ≤ 1 ∧ innerSupportValue C u < ⊤}

/--
For every point, the greatest support gap over finite-support unit-ball directions is its
distance to the nonempty closed convex set.
Math Workspace anchor: h-e602edfcf10c8599
-/
theorem infDist_isGreatest_supportGap [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (z : E) :
    IsGreatest (supportGap C z '' finiteSupportBallDirections C) (Metric.infDist z C) := by
  let p := convexProjection hne hclosed hconvex z
  have hp : IsNearestPoint C z p := convexProjection_isNearest hne hclosed hconvex z
  constructor
  · by_cases hz : z ∈ C
    · have hzero : innerSupportValue C (0 : E) = 0 := by
        rw [innerSupportValue, map_zero]
        exact supportValue_zero hne
      refine ⟨0, ⟨by simp, hzero.trans_lt EReal.zero_lt_top⟩, ?_⟩
      rw [supportGap, hzero, inner_zero_left, EReal.toReal_zero, sub_zero,
        Metric.infDist_zero_of_mem hz]
    · obtain ⟨⟨hunit, hfinite⟩, hgap, _⟩ := supportGap_maximizer hne hclosed hconvex hz
      exact ⟨(Metric.infDist z C)⁻¹ • (z - p), ⟨hunit.le, hfinite⟩, hgap⟩
  · rintro _ ⟨u, ⟨hu, hfinite⟩, rfl⟩
    have hcoe : ((innerSupportValue C u).toReal : EReal) = innerSupportValue C u :=
      EReal.coe_toReal hfinite.ne (supportValue_ne_bot hne _)
    have hlevel : ⟪u, p⟫ ≤ (innerSupportValue C u).toReal :=
      EReal.coe_le_coe_iff.mp
        ((le_supportValue (innerSL ℝ u).toLinearMap hp.1).trans_eq hcoe.symm)
    calc
      supportGap C z u ≤ ⟪u, z - p⟫ := by
        rw [supportGap, inner_sub_right]
        exact sub_le_sub_left hlevel _
      _ ≤ ‖u‖ * ‖z - p‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖z - p‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = Metric.infDist z C := by rw [one_mul, hp.2]

/--
Each unit direction attains support value one on the closed unit ball at the origin.
Math Workspace anchor: h-e602edfcf10c8599
-/
theorem innerSupportValue_closedBall_zero_unit {u : E} (hu : ‖u‖ = 1) :
    innerSupportValue (Metric.closedBall (0 : E) 1) u = (1 : EReal) := by
  apply supportValue_eq_of_isGreatest
  constructor
  · refine ⟨u, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hu]
    · change ⟪u, u⟫ = 1
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
  · rintro _ ⟨x, hx, rfl⟩
    have hxnorm : ‖x‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change ⟪u, x⟫ ≤ 1
    exact (real_inner_le_norm u x).trans (by simpa only [hu, one_mul] using hxnorm)

/--
At the center of the closed Euclidean unit disk the unit-direction maximum is minus one,
while the distance to the disk is zero.
Math Workspace anchor: h-e602edfcf10c8599
-/
theorem unit_disk_center_supportGap :
    let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) C = 0 ∧
      IsGreatest (supportGap C 0 '' finiteSupportUnitDirections C) (-1) ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → supportGap C 0 u = -1 := by
  let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hgap (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) : supportGap C 0 u = -1 := by
    have hsupport : innerSupportValue C u = (1 : EReal) := innerSupportValue_closedBall_zero_unit hu
    rw [supportGap, hsupport, inner_zero_right, EReal.toReal_one, zero_sub]
  refine ⟨Metric.infDist_zero_of_mem (Metric.mem_closedBall_self zero_le_one), ?_, hgap⟩
  constructor
  · let u := planePoint 1 0
    have hu : ‖u‖ = 1 := by norm_num [u, planePoint_norm]
    exact ⟨u, ⟨hu, (innerSupportValue_closedBall_zero_unit hu).trans_lt (EReal.coe_lt_top 1)⟩,
      hgap u hu⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hgap u hu.1).le

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
