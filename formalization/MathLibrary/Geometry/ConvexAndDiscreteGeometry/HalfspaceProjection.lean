import MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionSeparation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The closed halfspace with upper bound `b` in direction `a`.
Math Workspace anchor: h-7307f22ed4986712
-/
def innerHalfspace (a : E) (b : ℝ) : Set E := {y | ⟪a, y⟫ ≤ b}

/--
A sublevel set of the continuous normal functional is closed.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem isClosed_innerHalfspace (a : E) (b : ℝ) : IsClosed (innerHalfspace a b) :=
  isClosed_le (innerSL ℝ a).continuous continuous_const

/--
The upper halfspace is convex by linearity of the normal functional.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem convex_innerHalfspace (a : E) (b : ℝ) : Convex ℝ (innerHalfspace a b) :=
  (convex_Iic b).linear_preimage (innerSL ℝ a).toLinearMap

/--
The boundary point on the line through the origin in direction `a` has evaluation `b`.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem innerHalfspace_boundary {a : E} (ha : a ≠ 0) (b : ℝ) :
    ⟪a, (b / ‖a‖ ^ 2) • a⟫ = b := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ _ (pow_pos (norm_pos_iff.mpr ha) 2).ne'

/--
A nonzero direction gives a nonempty upper halfspace.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem innerHalfspace_nonempty {a : E} (ha : a ≠ 0) (b : ℝ) : (innerHalfspace a b).Nonempty :=
  ⟨_, (innerHalfspace_boundary ha b).le⟩

/--
A zero normal yields the whole space or the empty set according to the level.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem innerHalfspace_zero (b : ℝ) : innerHalfspace (0 : E) b = if 0 ≤ b then univ else ∅ := by
  ext y
  by_cases hb : 0 ≤ b <;> simp [innerHalfspace, hb]

/--
The support value in the halfspace's own nonzero direction is its boundary level.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem innerSupportValue_innerHalfspace {a : E} (ha : a ≠ 0) (b : ℝ) :
    innerSupportValue (innerHalfspace a b) a = (b : EReal) := by
  apply supportValue_eq_of_isGreatest
  constructor
  · exact ⟨_, (innerHalfspace_boundary ha b).le, innerHalfspace_boundary ha b⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy

/--
Projection onto a halfspace subtracts the nonnegative excess along the normal.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem convexProjection_innerHalfspace [ProperSpace E] {a : E} (ha : a ≠ 0) (b : ℝ) (x : E) :
    convexProjection (innerHalfspace_nonempty ha b) (isClosed_innerHalfspace a b)
      (convex_innerHalfspace a b) x =
    x - ((max 0 (⟪a, x⟫ - b)) / ‖a‖ ^ 2) • a := by
  by_cases hx : ⟪a, x⟫ ≤ b
  · rw [convexProjection_of_mem (innerHalfspace_nonempty ha b) (isClosed_innerHalfspace a b)
        (convex_innerHalfspace a b) (show x ∈ innerHalfspace a b from hx)]
    simp [max_eq_left (sub_nonpos.mpr hx)]
  · have hpos := pow_pos (norm_pos_iff.mpr ha) 2
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hx))]
    let t := (⟪a, x⟫ - b) / ‖a‖ ^ 2
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) hpos.le
    have hp : ⟪a, x - t • a⟫ = b := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      change ⟪a, x⟫ - ((⟪a, x⟫ - b) / ‖a‖ ^ 2) * ‖a‖ ^ 2 = b
      rw [div_mul_cancel₀ _ hpos.ne', sub_sub_cancel]
    refine (convexProjection_eq_iff_inner_nonpos (innerHalfspace_nonempty ha b)
      (isClosed_innerHalfspace a b) (convex_innerHalfspace a b)).mpr ⟨hp.le, ?_⟩
    intro y hy
    change ⟪x - (x - t • a), y - (x - t • a)⟫ ≤ 0
    rw [sub_sub_cancel, real_inner_smul_left, inner_sub_right, hp]
    exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hy)

/--
Distance to the halfspace is the excess of the normal evaluation divided by the normal norm.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem infDist_innerHalfspace [ProperSpace E] {a : E} (ha : a ≠ 0) (b : ℝ) (x : E) :
    Metric.infDist x (innerHalfspace a b) = max 0 (⟪a, x⟫ - b) / ‖a‖ := by
  have hn := norm_pos_iff.mpr ha
  have hp := (convexProjection_isNearest (innerHalfspace_nonempty ha b)
    (isClosed_innerHalfspace a b) (convex_innerHalfspace a b) x).2
  rw [convexProjection_innerHalfspace ha b x] at hp
  rw [← hp, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (le_max_left _ _) (sq_nonneg _))]
  field_simp [hn.ne']

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
