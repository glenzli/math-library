import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.AffineProjectiveGeometry.AffineLinesAndPlanes

noncomputable section

/-- The real coordinate space used by the two exercises. -/
abbrev Space3 := ℝ × ℝ × ℝ

section DependentParameters

/-- The common displacement vector of the two parameters. -/
def parameterDirection : Space3 := (1, -1, 3)

/-- The affine line with the base point and direction of exercise 1.1. -/
def parameterLine : AffineSubspace ℝ Space3 :=
  AffineSubspace.mk' (1, 2, 0) (ℝ ∙ parameterDirection)

/-- The two real parameters enter the point only through `s + 2 * t`. -/
theorem parameter_point_eq (s t : ℝ) :
    ((1 + s + 2 * t, 2 - s - 2 * t, 3 * s + 6 * t) : Space3) =
      (s + 2 * t) • parameterDirection + (1, 2, 0) := by
  ext <;> simp [parameterDirection, smul_eq_mul] <;> ring

/-- Math Workspace anchor: h-3c563c54095f2d8c. The given two-parameter set is the affine line. -/
theorem parameter_set_eq_line :
    {p : Space3 | ∃ s t : ℝ, p = (1 + s + 2 * t, 2 - s - 2 * t, 3 * s + 6 * t)} =
      (parameterLine : Set Space3) := by
  ext p
  change (∃ s t : ℝ, p = (1 + s + 2 * t, 2 - s - 2 * t, 3 * s + 6 * t)) ↔ p ∈ parameterLine
  rw [parameterLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s + 2 * t, ?_⟩
    rw [parameter_point_eq, vsub_eq_sub, add_sub_cancel_right]
  · rintro ⟨a, ha⟩
    refine ⟨a, 0, ?_⟩
    calc
      p = a • parameterDirection + (1, 2, 0) := by
        rw [ha, vsub_eq_sub, sub_add_cancel]
      _ = _ := by rw [parameter_point_eq, mul_zero, add_zero]

/-- Both parameters contribute only a multiple of the same vector. -/
theorem parameterLine_direction : parameterLine.direction = ℝ ∙ parameterDirection :=
  AffineSubspace.direction_mk' _ _

/-- The nonzero common displacement vector gives direction dimension one. -/
theorem parameterLine_finrank : Module.finrank ℝ parameterLine.direction = 1 := by
  rw [parameterLine_direction]
  apply finrank_span_singleton
  intro h
  have h₁ := congrArg (fun p : Space3 => p.1) h
  norm_num [parameterDirection] at h₁

/-- The candidate `q` is on the line. -/
theorem q_mem_parameterLine : ((3, 0, 6) : Space3) ∈ parameterLine := by
  change ((3, 0, 6) : Space3) ∈ (parameterLine : Set Space3)
  rw [← parameter_set_eq_line]
  exact ⟨2, 0, by norm_num⟩

/-- The candidate `r` fails the third-coordinate equation for the same displacement. -/
theorem r_notMem_parameterLine : ((3, 0, 5) : Space3) ∉ parameterLine := by
  change ((3, 0, 5) : Space3) ∉ (parameterLine : Set Space3)
  rw [← parameter_set_eq_line]
  rintro ⟨s, t, h⟩
  have h₁ := congrArg (fun p : Space3 => p.1) h
  have h₃ := congrArg (fun p : Space3 => p.2.2) h
  simp only at h₁ h₃
  linarith

/-- Rebase the same affine line at `q`. -/
theorem parameterLine_rebase : parameterLine = AffineSubspace.mk' (3, 0, 6) (ℝ ∙ parameterDirection) := by
  rw [← parameterLine_direction]
  exact (AffineSubspace.mk'_eq q_mem_parameterLine).symm

end DependentParameters

section ParameterizedPlanes

/-- Math Workspace anchor: h-cbdfbf907d493965. The homogeneous linear form for a plane. -/
def planeForm (t : ℝ) : Space3 →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    t • (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp]
theorem planeForm_apply (t : ℝ) (p : Space3) : planeForm t p = p.1 + p.2.1 + t * p.2.2 := rfl

/-- The plane `x + y = 1`. -/
def firstPlane : AffineSubspace ℝ Space3 := AffineSubspace.mk' (1, 0, 0) (planeForm 0).ker

/-- The plane `x + y + t*z = 2`. -/
def secondPlane (t : ℝ) : AffineSubspace ℝ Space3 := AffineSubspace.mk' (2, 0, 0) (planeForm t).ker

/-- The first affine subspace is exactly the stated equation's solution set. -/
theorem mem_firstPlane (p : Space3) : p ∈ firstPlane ↔ p.1 + p.2.1 = 1 := by
  rw [firstPlane, AffineSubspace.mem_mk', LinearMap.mem_ker, planeForm_apply, vsub_eq_sub]
  change p.1 - 1 + (p.2.1 - 0) + 0 * (p.2.2 - 0) = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- Each member of the family is exactly the stated equation's solution set. -/
theorem mem_secondPlane (t : ℝ) (p : Space3) : p ∈ secondPlane t ↔ p.1 + p.2.1 + t * p.2.2 = 2 := by
  rw [secondPlane, AffineSubspace.mem_mk', LinearMap.mem_ker, planeForm_apply, vsub_eq_sub]
  change p.1 - 2 + (p.2.1 - 0) + t * (p.2.2 - 0) = 0 ↔ _
  simp only [sub_zero]
  constructor <;> intro h <;> linarith

/-- Subtraction from the first base point leaves its homogeneous equation. -/
theorem firstPlane_direction : firstPlane.direction = (planeForm 0).ker :=
  AffineSubspace.direction_mk' _ _

/-- Subtraction from the second base point leaves its homogeneous equation. -/
theorem secondPlane_direction (t : ℝ) : (secondPlane t).direction = (planeForm t).ker :=
  AffineSubspace.direction_mk' _ _

/-- The two planes have equal directions exactly for parameter zero. -/
theorem parallel_iff (t : ℝ) : firstPlane.direction = (secondPlane t).direction ↔ t = 0 := by
  rw [firstPlane_direction, secondPlane_direction]
  constructor
  · intro h
    have hz : ((0, 0, 1) : Space3) ∈ (planeForm 0).ker := by norm_num [LinearMap.mem_ker]
    rw [h, LinearMap.mem_ker, planeForm_apply] at hz
    simpa using hz
  · rintro rfl
    rfl

/-- Parallel planes at parameter zero have no common point. -/
theorem intersection_zero : firstPlane ⊓ secondPlane 0 = ⊥ := by
  apply (AffineSubspace.coe_eq_bot_iff _).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ha, hb⟩ := (AffineSubspace.mem_inf_iff p firstPlane (secondPlane 0)).mp hp
  have h₁ := (mem_firstPlane p).mp ha
  have h₂ := (mem_secondPlane 0 p).mp hb
  linarith

/-- The common direction for the nonparallel intersections. -/
def intersectionVector : Space3 := (-1, 1, 0)

/-- When the parameter is nonzero the homogeneous equations cut out the stated direction. -/
theorem intersect_directions {t : ℝ} (ht : t ≠ 0) :
    firstPlane.direction ⊓ (secondPlane t).direction = ℝ ∙ intersectionVector := by
  rw [firstPlane_direction, secondPlane_direction]
  ext p
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, Submodule.mem_span_singleton]
  simp only [planeForm_apply, zero_mul, add_zero]
  constructor
  · rintro ⟨hu, hv⟩
    have htz : t * p.2.2 = 0 := by linarith
    have hz := (mul_eq_zero.mp htz).resolve_left ht
    refine ⟨p.2.1, ?_⟩
    apply Prod.ext
    · change p.2.1 * (-1) = p.1
      linarith
    · apply Prod.ext
      · change p.2.1 * 1 = p.2.1
        simp
      · change p.2.1 * 0 = p.2.2
        simp [hz]
  · rintro ⟨a, rfl⟩
    simp [intersectionVector, smul_eq_mul]

/-- The intersection base point for a nonzero parameter. -/
def intersectionPoint (t : ℝ) : Space3 := (1, 0, 1 / t)

/-- The full intersection for each nonzero parameter is the stated affine line. -/
theorem intersection_nonzero {t : ℝ} (ht : t ≠ 0) :
    firstPlane ⊓ secondPlane t = AffineSubspace.mk' (intersectionPoint t) (ℝ ∙ intersectionVector) := by
  have hr : intersectionPoint t ∈ firstPlane ⊓ secondPlane t := by
    rw [AffineSubspace.mem_inf_iff, mem_firstPlane, mem_secondPlane]
    constructor
    · norm_num [intersectionPoint]
    · change 1 + 0 + t * (1 / t) = 2
      field_simp [ht]
      ring
  have hd : (firstPlane ⊓ secondPlane t).direction = ℝ ∙ intersectionVector :=
    (AffineSubspace.direction_inf_of_mem_inf hr).trans (intersect_directions ht)
  rw [← hd]
  exact (AffineSubspace.mk'_eq hr).symm

/-- Each nonempty intersection has affine dimension one. -/
theorem intersection_finrank {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℝ (firstPlane ⊓ secondPlane t).direction = 1 := by
  rw [intersection_nonzero ht, AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  have h₂ := congrArg (fun p : Space3 => p.2.1) h
  norm_num [intersectionVector] at h₂

end ParameterizedPlanes

end

end MathLibrary.AffineProjectiveGeometry.AffineLinesAndPlanes
