import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Clopen

/-! # The actual connected components of a pair of disjoint spheres -/

open Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- In the subtype of the union, the two closed sets are complementary open pieces.
A preconnected piece is therefore the whole relative component of any of its points. -/
private theorem component_of_disjoint_closed_union_left {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hDisjoint : Disjoint A B)
    (hPreconnected : IsPreconnected A) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = A := by
  let U : Set X := A ∪ B
  let left : Set U := ((↑) : U → X) ⁻¹' A
  have hComplement : leftᶜ = ((↑) : U → X) ⁻¹' B := by
    ext y
    change (¬ (y : X) ∈ A) ↔ (y : X) ∈ B
    constructor
    · intro h
      exact (show (y : X) ∈ A ∪ B from y.property).resolve_left h
    · intro hy h
      exact Set.disjoint_left.mp hDisjoint h hy
  have hClopen : IsClopen left := by
    constructor
    · exact hA.preimage continuous_subtype_val
    · rw [← isClosed_compl_iff, hComplement]
      exact hB.preimage continuous_subtype_val
  have hxU : x ∈ U := Or.inl hx
  refine Subset.antisymm ?_ (hPreconnected.subset_connectedComponentIn hx subset_union_left)
  change connectedComponentIn U x ⊆ A
  rw [connectedComponentIn_eq_image hxU]
  rintro y ⟨y', hy', rfl⟩
  exact hClopen.connectedComponent_subset (show (⟨x, hxU⟩ : U) ∈ left from hx) hy'

private theorem euclidean_three_rank_gt_one : 1 < Module.rank ℝ Space := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show (1 : ℕ) < 3 by decide)

/-- A point on the first sphere has that entire sphere as its component in the union. -/
theorem connectedComponentIn_disjoint_sphere_union_left {c₁ c₂ : Space} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hDisjoint : Disjoint (sphere c₁ R₁) (sphere c₂ R₂))
    {x : Space} (hx : x ∈ sphere c₁ R₁) :
    connectedComponentIn (sphere c₁ R₁ ∪ sphere c₂ R₂) x = sphere c₁ R₁ :=
  component_of_disjoint_closed_union_left isClosed_sphere isClosed_sphere hDisjoint
    (isConnected_sphere euclidean_three_rank_gt_one c₁ hR₁.le).isPreconnected hx

/-- A point on the second sphere has that entire sphere as its component in the union. -/
theorem connectedComponentIn_disjoint_sphere_union_right {c₁ c₂ : Space} {R₁ R₂ : ℝ}
    (hR₂ : 0 < R₂) (hDisjoint : Disjoint (sphere c₁ R₁) (sphere c₂ R₂))
    {x : Space} (hx : x ∈ sphere c₂ R₂) :
    connectedComponentIn (sphere c₁ R₁ ∪ sphere c₂ R₂) x = sphere c₂ R₂ := by
  rw [union_comm]
  exact connectedComponentIn_disjoint_sphere_union_left hR₂ hDisjoint.symm hx

/-- The set of connected components, obtained by ranging over actual points
of the union, is exactly the pair of original spheres. -/
theorem disjoint_sphere_union_components_eq_pair {c₁ c₂ : Space} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hDisjoint : Disjoint (sphere c₁ R₁) (sphere c₂ R₂)) :
    connectedComponentIn (sphere c₁ R₁ ∪ sphere c₂ R₂) '' (sphere c₁ R₁ ∪ sphere c₂ R₂) =
      {sphere c₁ R₁, sphere c₂ R₂} := by
  apply Subset.antisymm
  · rintro S ⟨x, hx, rfl⟩
    rcases hx with hx | hx
    · rw [connectedComponentIn_disjoint_sphere_union_left hR₁ hDisjoint hx]
      simp
    · rw [connectedComponentIn_disjoint_sphere_union_right hR₂ hDisjoint hx]
      simp
  · intro S hS
    rcases mem_insert_iff.mp hS with rfl | hS
    · obtain ⟨x, hx⟩ := (isConnected_sphere euclidean_three_rank_gt_one c₁ hR₁.le).nonempty
      exact ⟨x, Or.inl hx, connectedComponentIn_disjoint_sphere_union_left hR₁ hDisjoint hx⟩
    · rw [mem_singleton_iff] at hS
      subst S
      obtain ⟨x, hx⟩ := (isConnected_sphere euclidean_three_rank_gt_one c₂ hR₂.le).nonempty
      exact ⟨x, Or.inr hx, connectedComponentIn_disjoint_sphere_union_right hR₂ hDisjoint hx⟩

/-- A union of two disjoint positive-radius spheres in Euclidean 3-space
has exactly two relative connected components. -/
theorem disjoint_sphere_union_components_ncard {c₁ c₂ : Space} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hDisjoint : Disjoint (sphere c₁ R₁) (sphere c₂ R₂)) :
    (connectedComponentIn (sphere c₁ R₁ ∪ sphere c₂ R₂) '' (sphere c₁ R₁ ∪ sphere c₂ R₂)).ncard =
      2 := by
  rw [disjoint_sphere_union_components_eq_pair hR₁ hR₂ hDisjoint]
  apply Set.ncard_pair
  intro h
  obtain ⟨x, hx⟩ := (isConnected_sphere euclidean_three_rank_gt_one c₁ hR₁.le).nonempty
  exact Set.disjoint_left.mp hDisjoint hx (h ▸ hx)

end MathLibrary.GeometricMeasureTheory
