import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

/--
The sharp halfspace family consists of the coordinate inequalities and the sum inequality.
The index none denotes the sum inequality.
Math Workspace anchor: h-0998a08b13b3c925
-/
def sharpHellyHalfspaces (d : ℕ) : Option (Fin d) → Set (EuclideanSpace ℝ (Fin d))
  | none => innerHalfspace (∑ i : Fin d, EuclideanSpace.single i 1) (-1)
  | some i => innerHalfspace (EuclideanSpace.single i (-1)) 0

private theorem inner_coordinate_single {d : ℕ} (i : Fin d) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ⟪EuclideanSpace.single i a, x⟫ = a * x i := by
  exact EuclideanSpace.inner_single_left (𝕜 := ℝ) i a x

/--
The halfspace indexed by none imposes the upper bound −1 on the coordinate sum.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem mem_sharpHellyHalfspaces_sum {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ sharpHellyHalfspaces d none ↔ (∑ i, x i) ≤ -1 := by
  change ⟪(∑ i : Fin d, EuclideanSpace.single i 1), x⟫ ≤ -1 ↔ _
  simp only [sum_inner, inner_coordinate_single, one_mul]

/--
The indexed coordinate halfspace imposes nonnegativity on that coordinate.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem mem_sharpHellyHalfspaces_coordinate {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) :
    x ∈ sharpHellyHalfspaces d (some i) ↔ 0 ≤ x i := by
  change ⟪EuclideanSpace.single i (-1), x⟫ ≤ 0 ↔ _
  rw [inner_coordinate_single, neg_one_mul, neg_nonpos]

/--
In positive dimension every member is a closed convex halfspace with a nonzero normal.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem sharpHellyHalfspaces_properties {d : ℕ} (hd : 0 < d) (j : Option (Fin d)) :
    (∃ (u : EuclideanSpace ℝ (Fin d)) (a : ℝ), u ≠ 0 ∧ sharpHellyHalfspaces d j = innerHalfspace u a) ∧
      IsClosed (sharpHellyHalfspaces d j) ∧ Convex ℝ (sharpHellyHalfspaces d j) := by
  cases j with
  | none =>
    let i : Fin d := ⟨0, hd⟩
    let u : EuclideanSpace ℝ (Fin d) := ∑ k : Fin d, EuclideanSpace.single k 1
    have hi : u i = 1 := by
      change (WithLp.ofLp (∑ k : Fin d, EuclideanSpace.single k (1 : ℝ))) i = 1
      rw [WithLp.ofLp_sum]
      simp [Finset.sum_apply]
    have hu : u ≠ 0 := by
      intro heq
      simp [heq] at hi
    exact ⟨⟨u, -1, hu, rfl⟩, isClosed_innerHalfspace u _, convex_innerHalfspace u _⟩
  | some i =>
    let u := EuclideanSpace.single i (-1 : ℝ)
    have hu : u ≠ 0 := by simp [u]
    exact ⟨⟨u, 0, hu, rfl⟩, isClosed_innerHalfspace u _, convex_innerHalfspace u _⟩

/--
Deleting the sum inequality makes the origin feasible.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem sharpHellyHalfspaces_origin {d : ℕ} (i : Fin d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ sharpHellyHalfspaces d (some i) :=
  (mem_sharpHellyHalfspaces_coordinate i).mpr le_rfl

/--
Deleting the coordinate inequality at i makes the negative coordinate basis vector feasible.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem sharpHellyHalfspaces_negative_basis {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (-1 : ℝ) ∈ sharpHellyHalfspaces d none ∧
      ∀ j : Fin d, j ≠ i → EuclideanSpace.single i (-1 : ℝ) ∈ sharpHellyHalfspaces d (some j) := by
  constructor
  · rw [mem_sharpHellyHalfspaces_sum]
    simp [PiLp.single_apply]
  · intro j hj
    rw [mem_sharpHellyHalfspaces_coordinate]
    simp [hj]

/--
The d + 1 inequalities have empty intersection, while every proper subfamily is feasible.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem sharpHellyHalfspaces_sharp (d : ℕ) :
    (⋂ j, sharpHellyHalfspaces d j) = ∅ ∧
      ∀ s : Set (Option (Fin d)), s ≠ univ → (⋂ j ∈ s, sharpHellyHalfspaces d j).Nonempty := by
  refine ⟨?_, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hsum := mem_sharpHellyHalfspaces_sum.mp (mem_iInter.mp hx none)
    have hnonneg (i : Fin d) : 0 ≤ x i :=
      (mem_sharpHellyHalfspaces_coordinate i).mp (mem_iInter.mp hx (some i))
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hnonneg i]
  · intro s hs
    have hex : ∃ j, j ∉ s := by
      by_contra! h
      exact hs (eq_univ_iff_forall.mpr h)
    obtain ⟨j, hj⟩ := hex
    cases j with
    | none =>
      refine ⟨0, mem_iInter₂.mpr ?_⟩
      intro k hk
      cases k with
      | none => exact (hj hk).elim
      | some i => exact sharpHellyHalfspaces_origin i
    | some i =>
      obtain ⟨hsum, hother⟩ := sharpHellyHalfspaces_negative_basis i
      refine ⟨EuclideanSpace.single i (-1), mem_iInter₂.mpr ?_⟩
      intro k hk
      cases k with
      | none => exact hsum
      | some j => exact hother j fun heq => hj (congrArg some heq ▸ hk)

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
