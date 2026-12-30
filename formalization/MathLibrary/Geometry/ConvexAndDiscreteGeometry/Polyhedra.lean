import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceProjection

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
A finite table of normal vectors and levels determines a polyhedron by intersection.
Math Workspace anchor: h-9841e78fac0e7d0b
-/
def polyhedron (rows : Finset ι) (a : ι → E) (b : ι → ℝ) : Set E :=
  ⋂ i ∈ rows, innerHalfspace (a i) (b i)

/--
A point is feasible exactly when it satisfies each row of the table.
Math Workspace anchor: h-9841e78fac0e7d0b
-/
theorem mem_polyhedron {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {x : E} :
    x ∈ polyhedron rows a b ↔ ∀ i ∈ rows, ⟪a i, x⟫ ≤ b i := by
  simp [polyhedron, innerHalfspace]

/--
A finite intersection of the given closed halfspaces is closed.
Math Workspace anchor: h-9841e78fac0e7d0b
-/
theorem isClosed_polyhedron (rows : Finset ι) (a : ι → E) (b : ι → ℝ) :
    IsClosed (polyhedron rows a b) :=
  isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_innerHalfspace (a i) (b i)

/--
The feasible set of a finite halfspace table is convex.
Math Workspace anchor: h-9841e78fac0e7d0b
-/
theorem convex_polyhedron (rows : Finset ι) (a : ι → E) (b : ι → ℝ) :
    Convex ℝ (polyhedron rows a b) :=
  convex_iInter₂ fun i _ => convex_innerHalfspace (a i) (b i)

/--
Every point satisfies the empty constraint table.
Math Workspace anchor: h-9841e78fac0e7d0b
-/
theorem polyhedron_empty_table (a : ι → E) (b : ι → ℝ) : polyhedron ∅ a b = univ := by
  ext x
  simp [mem_polyhedron]

/--
A zero-normal row with nonnegative right-hand side can be removed.
Math Workspace anchor: h-9841e78fac0e7d0b
-/
theorem polyhedron_erase_zero_row [DecidableEq ι] (rows : Finset ι) {a : ι → E} {b : ι → ℝ}
    {i : ι} (ha : a i = 0) (hb : 0 ≤ b i) :
    polyhedron (rows.erase i) a b = polyhedron rows a b := by
  ext x
  simp only [mem_polyhedron]
  refine ⟨?_, fun h j hj => h j (Finset.mem_of_mem_erase hj)⟩
  intro h j hj
  obtain rfl | hji := eq_or_ne j i
  · simpa only [ha, inner_zero_left] using hb
  · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)

/--
A zero-normal row with negative right-hand side makes the polyhedron empty.
Math Workspace anchor: h-9841e78fac0e7d0b
-/
theorem polyhedron_eq_empty_of_negative_zero_row {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {i : ι} (hi : i ∈ rows) (ha : a i = 0) (hb : b i < 0) : polyhedron rows a b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := mem_polyhedron.mp hx i hi
  rw [ha, inner_zero_left] at h
  exact hb.not_ge h

/--
The active constraints are the rows whose evaluations attain their levels.
Math Workspace anchor: h-b77a8e0d1550efab
-/
def activeRows (rows : Finset ι) (a : ι → E) (b : ι → ℝ) (p : E) : Finset ι := by
  classical
  exact rows.filter fun i => ⟪a i, p⟫ = b i

/--
Membership in the active table is precisely membership in the original table with equality.
Math Workspace anchor: h-b77a8e0d1550efab
-/
theorem mem_activeRows {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p : E} {i : ι} :
    i ∈ activeRows rows a b p ↔ i ∈ rows ∧ ⟪a i, p⟫ = b i := by
  classical
  exact Finset.mem_filter

/--
A direction is feasible when a positive closed interval of steps remains in the constraint set.
Math Workspace anchor: h-b77a8e0d1550efab
-/
def FeasibleDirection (P : Set E) (p d : E) : Prop :=
  ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) ε, p + t • d ∈ P

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
