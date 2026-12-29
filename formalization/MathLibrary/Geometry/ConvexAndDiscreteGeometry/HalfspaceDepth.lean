import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

/--
A finite family of points with nonnegative weights summing to one. The points
are indexed, so repeated locations retain their separate weights.
Math Workspace anchor: h-285b79bdf35a4d24
-/
structure WeightedPointFamily (ι E : Type*) [Fintype ι] where
  point : ι → E
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : (∑ i, weight i) = 1

namespace WeightedPointFamily

variable {ι E : Type*} [Fintype ι] (μ : WeightedPointFamily ι E)

/--
The weight of a set of indices.
Math Workspace anchor: h-285b79bdf35a4d24
-/
def indexWeight (s : Finset ι) : ℝ := ∑ i ∈ s, μ.weight i

/--
The weighted family has total mass one.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem indexWeight_univ : μ.indexWeight Finset.univ = 1 := μ.weight_sum

/--
Index weights increase under inclusion.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem indexWeight_mono {s t : Finset ι} (h : s ⊆ t) : μ.indexWeight s ≤ μ.indexWeight t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => μ.weight_nonneg i

/--
The weight of an index set and of its complement add to one.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem indexWeight_compl_add [DecidableEq ι] (s : Finset ι) :
    μ.indexWeight sᶜ + μ.indexWeight s = 1 := by
  simpa only [indexWeight, μ.weight_sum] using Finset.sum_compl_add_sum s μ.weight

/--
The indices whose points lie in a set.
Math Workspace anchor: h-285b79bdf35a4d24
-/
def indicesIn (H : Set E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => μ.point i ∈ H

/--
Membership in the selected index set is exactly point membership in the given set.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem mem_indicesIn {H : Set E} {i : ι} : i ∈ μ.indicesIn H ↔ μ.point i ∈ H := by
  classical
  simp [indicesIn]

/--
The mass of a set counts the weight of each index whose point belongs to the set.
Math Workspace anchor: h-285b79bdf35a4d24
-/
def massOf (H : Set E) : ℝ := μ.indexWeight (μ.indicesIn H)

/--
Mass is monotone under inclusion of sets.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem massOf_mono {H K : Set E} (h : H ⊆ K) : μ.massOf H ≤ μ.massOf K :=
  μ.indexWeight_mono fun _ hi => μ.mem_indicesIn.mpr (h (μ.mem_indicesIn.mp hi))

end WeightedPointFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The closed upper halfspace at the stated level.
Math Workspace anchor: h-285b79bdf35a4d24
-/
def upperHalfspace (a : E) (b : ℝ) : Set E := {x | b ≤ ⟪a, x⟫}

namespace WeightedPointFamily

variable {ι : Type*} [Fintype ι] (μ : WeightedPointFamily ι E)

/--
The possible masses of closed halfspaces containing x, using nonzero normals.
Math Workspace anchor: h-285b79bdf35a4d24
-/
def depthMasses (x : E) : Set ℝ :=
  {r | ∃ (a : E) (b : ℝ), a ≠ 0 ∧ b ≤ ⟪a, x⟫ ∧ r = μ.massOf (upperHalfspace a b)}

/--
The halfspace depth is the infimum of the possible containing halfspace masses.
Math Workspace anchor: h-285b79bdf35a4d24
-/
def halfspaceDepth (x : E) : ℝ := sInf (μ.depthMasses x)

/--
Finitely many possible index sets give finitely many halfspace masses.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem depthMasses_finite (x : E) : (μ.depthMasses x).Finite := by
  classical
  refine (Set.finite_range μ.indexWeight).subset ?_
  rintro _ ⟨a, b, _, _, rfl⟩
  exact ⟨μ.indicesIn (upperHalfspace a b), rfl⟩

/--
The infimum defining the depth is attained.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem halfspaceDepth_isLeast [Nontrivial E] (x : E) :
    IsLeast (μ.depthMasses x) (μ.halfspaceDepth x) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have hne : (μ.depthMasses x).Nonempty := ⟨_, a, ⟪a, x⟫, ha, le_rfl, rfl⟩
  obtain ⟨r, hr⟩ := (μ.depthMasses_finite x).isCompact.exists_isLeast hne
  rw [halfspaceDepth, hr.csInf_eq]
  exact hr

/--
Increasing the level to the evaluation at x preserves containment of x and
cannot increase the mass. Some minimizing halfspace has this boundary.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem depth_attained_at_boundary [Nontrivial E] (x : E) :
    ∃ a : E, a ≠ 0 ∧ μ.halfspaceDepth x = μ.massOf (upperHalfspace a ⟪a, x⟫) := by
  have h := μ.halfspaceDepth_isLeast x
  obtain ⟨a, b, ha, hb, heq⟩ := h.1
  have hsub : upperHalfspace a ⟪a, x⟫ ⊆ upperHalfspace a b := fun _ hy => hb.trans hy
  have hupper := (μ.massOf_mono hsub).trans_eq heq.symm
  have hlower := h.2 (show μ.massOf (upperHalfspace a ⟪a, x⟫) ∈ μ.depthMasses x from
    ⟨a, ⟪a, x⟫, ha, le_rfl, rfl⟩)
  exact ⟨a, ha, le_antisymm hlower hupper⟩

/--
Testing just the halfspaces with boundary through x gives the same least mass.
Math Workspace anchor: h-285b79bdf35a4d24
-/
theorem halfspaceDepth_isLeast_boundary [Nontrivial E] (x : E) :
    IsLeast {r | ∃ a : E, a ≠ 0 ∧ r = μ.massOf (upperHalfspace a ⟪a, x⟫)}
      (μ.halfspaceDepth x) := by
  refine ⟨μ.depth_attained_at_boundary x, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (μ.halfspaceDepth_isLeast x).2 ⟨a, ⟪a, x⟫, ha, le_rfl, rfl⟩

end WeightedPointFamily

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
