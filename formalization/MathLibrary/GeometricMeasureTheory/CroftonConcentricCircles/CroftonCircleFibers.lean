import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.Set.Card

namespace MathLibrary.GeometricMeasureTheory

open Function Metric Set WithLp
open scoped ENNReal InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The positively oriented perpendicular to the given Euclidean normal. -/
def crofton_perpendicular (u : Plane) : Plane := toLp 2 ![-u 1, u 0]

@[simp] theorem crofton_perpendicular_zero (u : Plane) : crofton_perpendicular u 0 = -u 1 := rfl

@[simp] theorem crofton_perpendicular_one (u : Plane) : crofton_perpendicular u 1 = u 0 := rfl

private theorem crofton_normal_squares {u : Plane} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [Fin.sum_univ_two, hu, one_pow] at h
  exact h.symm

private theorem crofton_axes_dot_products {u : Plane} (hu : ‖u‖ = 1) :
    crofton_projection u u = 1 ∧ crofton_projection u (crofton_perpendicular u) = 0 ∧
      crofton_projection (crofton_perpendicular u) (crofton_perpendicular u) = 1 := by
  simp only [crofton_projection_coordinates, crofton_perpendicular_zero, crofton_perpendicular_one]
  have h := crofton_normal_squares hu
  exact ⟨by nlinarith only [h], by ring, by nlinarith only [h]⟩

/-- The actual normal and perpendicular recover every planar vector from its
orthogonal scalar coordinates. -/
theorem crofton_axis_expansion {u : Plane} (hu : ‖u‖ = 1) (x : Plane) :
    x = crofton_projection u x • u + crofton_projection (crofton_perpendicular u) x • crofton_perpendicular u := by
  rw [crofton_projection_coordinates u x, crofton_projection_coordinates (crofton_perpendicular u) x]
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 = (u 0 * x 0 + u 1 * x 1) * u 0 +
      (-u 1 * x 0 + u 0 * x 1) * (-u 1)
    calc
      _ = x 0 * (u 0 ^ 2 + u 1 ^ 2) := by rw [crofton_normal_squares hu, mul_one]
      _ = _ := by ring
  · change x 1 = (u 0 * x 0 + u 1 * x 1) * u 1 +
      (-u 1 * x 0 + u 0 * x 1) * u 0
    calc
      _ = x 1 * (u 0 ^ 2 + u 1 ^ 2) := by rw [crofton_normal_squares hu, mul_one]
      _ = _ := by ring

private theorem crofton_axis_norm_sq {u : Plane} (hu : ‖u‖ = 1) (t s : ℝ) :
    ‖t • u + s • crofton_perpendicular u‖ ^ 2 = t ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (t * u 0 + s * (-u 1)) ^ 2 + (t * u 1 + s * u 0) ^ 2 = _
  calc
    _ = (t ^ 2 + s ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
    _ = _ := by rw [crofton_normal_squares hu, mul_one]

/-- A genuine Euclidean line parametrized in the direction perpendicular
to the unit normal, with the offset measured from the circle center. -/
noncomputable def crofton_circle_line (c u : Plane) (t s : ℝ) : Plane :=
  c + (t - crofton_projection u c) • u + s • crofton_perpendicular u

private theorem crofton_circle_line_projection {u : Plane} (hu : ‖u‖ = 1) (c : Plane) (t s : ℝ) :
    crofton_projection u (crofton_circle_line c u t s) = t := by
  change inner ℝ u (c + (t - crofton_projection u c) • u + s • crofton_perpendicular u) = t
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change crofton_projection u c + (t - crofton_projection u c) * crofton_projection u u +
    s * crofton_projection u (crofton_perpendicular u) = t
  rw [(crofton_axes_dot_products hu).1, (crofton_axes_dot_products hu).2.1]
  ring

private theorem crofton_circle_line_injective {u : Plane} (hu : ‖u‖ = 1) (c : Plane) (t : ℝ) :
    Injective (crofton_circle_line c u t) := by
  have hNonzero : crofton_perpendicular u ≠ 0 := by
    intro h
    have hx := (crofton_axes_dot_products hu).2.2
    rw [h, crofton_projection, inner_zero_right] at hx
    exact zero_ne_one hx
  intro a b h
  exact smul_left_injective ℝ hNonzero (add_left_cancel h)

/-- The physical fiber of a circle is exactly the image of the real solutions
of the remaining squared perpendicular coordinate.

Math Workspace anchor: h-93ffde1ad0c4d24c
-/
theorem crofton_circle_fiber_eq {u : Plane} (hu : ‖u‖ = 1) (c : Plane) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    crofton_line_fiber (sphere c a) u t =
      crofton_circle_line c u t '' {s : ℝ | s ^ 2 = a ^ 2 - (t - crofton_projection u c) ^ 2} := by
  ext x
  let τ := t - crofton_projection u c
  constructor
  · intro hx
    have hNorm : ‖x - c‖ = a := by simpa only [mem_sphere, dist_eq_norm] using hx.1
    have hLevel : crofton_projection u x = t := hx.2
    have hProjection' : crofton_projection u (x - c) = τ := by
      change inner ℝ u (x - c) = _
      rw [inner_sub_right]
      change crofton_projection u x - crofton_projection u c = _
      rw [hLevel]
    let s := crofton_projection (crofton_perpendicular u) (x - c)
    have hVector : x - c = τ • u + s • crofton_perpendicular u := by
      simpa only [hProjection', s] using crofton_axis_expansion hu (x - c)
    have hSquare : (a : ℝ) ^ 2 = τ ^ 2 + s ^ 2 := by
      rw [← hNorm, hVector, crofton_axis_norm_sq hu]
    refine ⟨s, ?_, ?_⟩
    · change s ^ 2 = a ^ 2 - τ ^ 2
      linarith
    · change c + τ • u + s • crofton_perpendicular u = x
      rw [add_assoc, ← hVector]
      abel
  · rintro ⟨s, hs, rfl⟩
    have hs' : s ^ 2 = a ^ 2 - τ ^ 2 := hs
    have hNorm : ‖crofton_circle_line c u t s - c‖ = a := by
      apply (sq_eq_sq₀ (norm_nonneg _) ha).1
      have hDifference : crofton_circle_line c u t s - c = τ • u + s • crofton_perpendicular u := by
        change c + τ • u + s • crofton_perpendicular u - c = _
        abel
      rw [hDifference, crofton_axis_norm_sq hu, hs']
      ring
    exact ⟨mem_sphere.2 (by rwa [dist_eq_norm]), crofton_circle_line_projection hu c t s⟩

/-- The actual circle fiber has two, one, or zero points, according as the
absolute centered offset is below, equal to, or above its radius.

Math Workspace anchor: h-93ffde1ad0c4d24c
-/
theorem crofton_circle_count {u : Plane} (hu : ‖u‖ = 1) (c : Plane) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    crofton_count (sphere c a) u t =
      if |t - crofton_projection u c| < a then 2 else if |t - crofton_projection u c| = a then 1 else 0 := by
  let τ := t - crofton_projection u c
  let roots : Set ℝ := {s | s ^ 2 = a ^ 2 - τ ^ 2}
  rw [crofton_count, crofton_circle_fiber_eq hu c ha t, (crofton_circle_line_injective hu c t).encard_image]
  change roots.encard.toENNReal = if |τ| < a then 2 else if |τ| = a then 1 else 0
  by_cases hInside : |τ| < a
  · have hSq : τ ^ 2 < a ^ 2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg τ) ha).2 hInside
    have hDiscriminant : 0 < a ^ 2 - τ ^ 2 := sub_pos.2 hSq
    have hRoots : roots = {Real.sqrt (a ^ 2 - τ ^ 2), -Real.sqrt (a ^ 2 - τ ^ 2)} := by
      ext s
      change (s ^ 2 = a ^ 2 - τ ^ 2) ↔ _
      rw [mem_insert_iff, mem_singleton_iff, ← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt hDiscriminant.le]
    have hDistinct : Real.sqrt (a ^ 2 - τ ^ 2) ≠ -Real.sqrt (a ^ 2 - τ ^ 2) := by
      have := Real.sqrt_pos.2 hDiscriminant
      linarith
    rw [if_pos hInside, hRoots, encard_pair hDistinct]
    norm_num
  · rw [if_neg hInside]
    by_cases hTangent : |τ| = a
    · have hSq : τ ^ 2 = a ^ 2 := by
        have hh : |τ| ^ (2 : ℕ) = a ^ (2 : ℕ) := congrArg (fun s : ℝ => s ^ (2 : ℕ)) hTangent
        rwa [sq_abs] at hh
      have hRoots : roots = {0} := by
        ext s
        change (s ^ 2 = a ^ 2 - τ ^ 2) ↔ _
        simp [hSq]
      rw [if_pos hTangent, hRoots, encard_singleton]
      norm_num
    · have hOutside : a < |τ| := lt_of_le_of_ne (le_of_not_gt hInside) (Ne.symm hTangent)
      have hSq : a ^ 2 < τ ^ 2 := by
        simpa only [sq_abs] using (sq_lt_sq₀ ha (abs_nonneg τ)).2 hOutside
      have hRoots : roots = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro s hs
        have hEq : s ^ 2 = a ^ 2 - τ ^ 2 := hs
        linarith [sq_nonneg s]
      rw [if_neg hTangent, hRoots, encard_empty]
      norm_num

end MathLibrary.GeometricMeasureTheory
