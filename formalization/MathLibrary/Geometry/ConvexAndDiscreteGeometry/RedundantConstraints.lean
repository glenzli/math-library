import MathLibrary.Geometry.ConvexAndDiscreteGeometry.Polyhedra

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
A row is redundant relative to a constraint table when removing it leaves the feasible set equal.
Math Workspace anchor: h-1882f5731aac6042
-/
def IsRedundantRow [DecidableEq ι] (rows : Finset ι) (a : ι → E) (b : ι → ℝ) (i : ι) : Prop :=
  polyhedron (rows.erase i) a b = polyhedron rows a b

/--
Every point feasible for a table is feasible for each subtable.
Math Workspace anchor: h-1882f5731aac6042
-/
theorem polyhedron_subset_of_rows_subset {s t : Finset ι} {a : ι → E} {b : ι → ℝ} (h : s ⊆ t) :
    polyhedron t a b ⊆ polyhedron s a b :=
  fun _ hx => mem_polyhedron.mpr fun i hi => mem_polyhedron.mp hx i (h hi)

/--
The feasible set is the deleted-row feasible set intersected with the deleted row's halfspace.
Math Workspace anchor: h-1882f5731aac6042
-/
theorem polyhedron_eq_erase_inter [DecidableEq ι] {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {i : ι} (hi : i ∈ rows) :
    polyhedron rows a b = polyhedron (rows.erase i) a b ∩ innerHalfspace (a i) (b i) := by
  ext x
  constructor
  · intro hx
    exact ⟨polyhedron_subset_of_rows_subset (Finset.erase_subset i rows) hx, mem_polyhedron.mp hx i hi⟩
  · rintro ⟨hx, hi'⟩
    apply mem_polyhedron.mpr
    intro j hj
    obtain rfl | hji := eq_or_ne j i
    · exact hi'
    · exact mem_polyhedron.mp hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)

/--
Deleting a row preserves the feasible set exactly when all remaining feasible points satisfy it.
Math Workspace anchor: h-13c6fa71ef40b12d
-/
theorem redundantRow_iff_after_erasing [DecidableEq ι] {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {i : ι} (hi : i ∈ rows) :
    IsRedundantRow rows a b i ↔ polyhedron (rows.erase i) a b ⊆ innerHalfspace (a i) (b i) := by
  constructor
  · intro h x hx
    exact mem_polyhedron.mp (h ▸ hx) i hi
  · intro h
    apply subset_antisymm
    · intro x hx
      rw [polyhedron_eq_erase_inter hi]
      exact ⟨hx, h hx⟩
    · exact polyhedron_subset_of_rows_subset (Finset.erase_subset i rows)

/--
If the remaining rows have no feasible point, deleting the tested row leaves the set unchanged.
Math Workspace anchor: h-13c6fa71ef40b12d
-/
theorem redundantRow_of_deleted_empty [DecidableEq ι] {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {i : ι} (hi : i ∈ rows) (h : polyhedron (rows.erase i) a b = ∅) : IsRedundantRow rows a b i := by
  apply (redundantRow_iff_after_erasing hi).mpr
  rw [h]
  exact empty_subset _

/--
The deleted-row test asks whether the extended-real supremum of that row is at most its bound.
Math Workspace anchor: h-13c6fa71ef40b12d
-/
theorem redundantRow_iff_supportValue_le [DecidableEq ι] {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {i : ι} (hi : i ∈ rows) :
    IsRedundantRow rows a b i ↔ innerSupportValue (polyhedron (rows.erase i) a b) (a i) ≤ (b i : EReal) :=
  (redundantRow_iff_after_erasing hi).trans
    (supportValue_le_coe_iff (S := polyhedron (rows.erase i) a b)
      (f := (innerSL ℝ (a i)).toLinearMap) (c := b i)).symm

/--
A nonnegative combination of the remaining rows can certify that a row is redundant.
Math Workspace anchor: h-13c6fa71ef40b12d
-/
theorem redundantRow_of_nonnegative_combination [DecidableEq ι] {rows : Finset ι} {a : ι → E}
    {b : ι → ℝ} {i : ι} (hi : i ∈ rows) (w : ι → ℝ) (hw : ∀ j ∈ rows.erase i, 0 ≤ w j)
    (ha : a i = ∑ j ∈ rows.erase i, w j • a j) (hb : (∑ j ∈ rows.erase i, w j * b j) ≤ b i) :
    IsRedundantRow rows a b i := by
  apply (redundantRow_iff_after_erasing hi).mpr
  intro x hx
  change ⟪a i, x⟫ ≤ b i
  calc
    _ = ∑ j ∈ rows.erase i, w j * ⟪a j, x⟫ := by rw [ha, sum_inner]; simp only [real_inner_smul_left]
    _ ≤ ∑ j ∈ rows.erase i, w j * b j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mem_polyhedron.mp hx j hj) (hw j hj)
    _ ≤ _ := hb

/--
A point that becomes feasible and violates the erased row witnesses nonredundancy.
Math Workspace anchor: h-13c6fa71ef40b12d
-/
theorem not_redundantRow_of_witness [DecidableEq ι] {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {i : ι} {x : E} (hi : i ∈ rows) (hx : x ∈ polyhedron (rows.erase i) a b) (hviolate : b i < ⟪a i, x⟫) :
    ¬ IsRedundantRow rows a b i :=
  fun h => hviolate.not_ge ((redundantRow_iff_after_erasing hi).mp h hx)

/--
A row can be dropped when an equivalent subtable survives the deletion.
Math Workspace anchor: h-13c6fa71ef40b12d
-/
theorem redundantRow_of_subtable_eq [DecidableEq ι] {rows s : Finset ι} {a : ι → E} {b : ι → ℝ}
    {i : ι} (hsubset : s ⊆ rows.erase i) (hs : polyhedron s a b = polyhedron rows a b) :
    IsRedundantRow rows a b i := by
  apply subset_antisymm
  · rw [← hs]
    exact polyhedron_subset_of_rows_subset hsubset
  · exact polyhedron_subset_of_rows_subset (Finset.erase_subset i rows)

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
