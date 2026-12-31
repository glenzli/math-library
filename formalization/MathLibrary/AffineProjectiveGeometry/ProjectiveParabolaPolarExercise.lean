import MathLibrary.AffineProjectiveGeometry.ProjectiveConicPolarity
import MathLibrary.AffineProjectiveGeometry.ProjectiveParabolaTangents

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveParabolaPolarExercise

open ProjectiveConicDefinition ProjectiveConicTangents ProjectivePlaneDuality ProjectiveDualJoins
open ProjectiveConicPolarDefinition ProjectiveConicPolarity ProjectiveParabolaTangents
open scoped Matrix

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
attribute [local simp] Matrix.cons_val_two

private abbrev intersectionVector : Coordinates := ![1, 2, 0]

private theorem intersectionVector_ne_zero : intersectionVector ≠ 0 := by
  intro h
  have h₀ := congrFun h (0 : Fin 3)
  change (1 : ℝ) = 0 at h₀
  norm_num at h₀

/-- The tangents at `[1:1:1]` and `[0:1:0]` meet at the stated point `[1:2:0]`. -/
def intersectionPoint : Projectivization ℝ Coordinates :=
  Projectivization.mk ℝ intersectionVector intersectionVector_ne_zero

private abbrev finiteTangent := tangentLine parabola parabola_nondegenerate (finitePoint 1)
private abbrev infinityTangent := tangentLine parabola parabola_nondegenerate infinityPoint

/-- Both lines satisfy the double-root definition of tangency at their specified points. -/
theorem stated_lines_are_tangents :
    IsTangent parabola (finitePoint 1) finiteTangent ∧ IsTangent parabola infinityPoint infinityTangent :=
  ⟨(tangent_iff_eq_tangentLine parabola parabola_nondegenerate (finitePoint_mem_conic 1) _).mpr rfl,
    (tangent_iff_eq_tangentLine parabola parabola_nondegenerate infinityPoint_mem_conic _).mpr rfl⟩

/-- The two tangent equations are `2x-y-z=0` and `z=0`. -/
theorem tangent_equations {r : Coordinates} (hr : r ≠ 0) :
    (Incident (Projectivization.mk ℝ r hr) finiteTangent ↔ 2 * r 0 - r 1 - r 2 = 0) ∧
    (Incident (Projectivization.mk ℝ r hr) infinityTangent ↔ r 2 = 0) := by
  refine ⟨?_, infinity_tangent_equation hr⟩
  simpa only [mul_one, one_mul, one_pow] using finite_tangent_equation 1 hr

private theorem common_tangents_mk_iff {r : Coordinates} (hr : r ≠ 0) :
    (Incident (Projectivization.mk ℝ r hr) finiteTangent ∧
      Incident (Projectivization.mk ℝ r hr) infinityTangent) ↔
      Projectivization.mk ℝ r hr = intersectionPoint := by
  constructor
  · rintro ⟨hP, hI⟩
    have hz := (tangent_equations hr).2.mp hI
    have he := (tangent_equations hr).1.mp hP
    have hy : r 1 = 2 * r 0 := by linarith only [he, hz]
    rw [intersectionPoint, Projectivization.mk_eq_mk_iff']
    refine ⟨r 0, ?_⟩
    funext i
    fin_cases i
    · change r 0 * 1 = r 0
      rw [mul_one]
    · change r 0 * 2 = r 1
      rw [hy, mul_comm]
    · change r 0 * 0 = r 2
      rw [mul_zero, hz]
  · intro h
    rw [h]
    exact ⟨(tangent_equations intersectionVector_ne_zero).1.mpr (by norm_num),
      (tangent_equations intersectionVector_ne_zero).2.mpr rfl⟩

/-- Math Workspace anchor: h-4d3e25262bc2559f. The two specified tangents have exactly the named
projective intersection. -/
theorem common_tangents_iff (R : Projectivization ℝ Coordinates) :
    (Incident R finiteTangent ∧ Incident R infinityTangent) ↔ R = intersectionPoint := by
  simpa only [Projectivization.mk_rep] using common_tangents_mk_iff R.rep_nonzero

/-- Substituting `[1:2:0]` into the polar equation gives `x=z`. -/
theorem intersectionPoint_polar_equation {r : Coordinates} (hr : r ≠ 0) :
    Incident (Projectivization.mk ℝ r hr) (polarLine parabola parabola_nondegenerate intersectionPoint) ↔
      r 0 = r 2 := by
  rw [polarLine, intersectionPoint, mk_incident_tangentLine_iff]
  have h := parabola_pairing intersectionVector r
  change 2 * QuadraticMap.associated parabola.val intersectionVector r =
    2 * 1 * r 0 - 2 * r 2 - 0 * r 1 at h
  simp only [mul_one, zero_mul, sub_zero] at h
  constructor <;> intro hz <;> linarith only [hz, h]

private theorem finitePoint_ne_infinityPoint : finitePoint 1 ≠ infinityPoint := by
  rw [finitePoint, chartPoint, infinityPoint]
  intro he
  obtain ⟨c, h⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp he
  have h₂ := congrFun h (2 : Fin 3)
  change c * 0 = 1 at h₂
  norm_num at h₂

/-- Math Workspace anchor: h-067cfa94c9e97cd8. The polar of the intersection point is the join of
the two original tangency points. -/
theorem intersectionPoint_polar_eq_join :
    polarLine parabola parabola_nondegenerate intersectionPoint =
      joinLine (finitePoint 1) infinityPoint finitePoint_ne_infinityPoint := by
  obtain ⟨hP, hI⟩ := (common_tangents_iff intersectionPoint).mpr rfl
  exact eq_joinLine_of_incident finitePoint_ne_infinityPoint _
    ((polar_incidence_reciprocal parabola parabola_nondegenerate (finitePoint 1) intersectionPoint).mp hP)
    ((polar_incidence_reciprocal parabola parabola_nondegenerate infinityPoint intersectionPoint).mp hI)

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveParabolaPolarExercise
