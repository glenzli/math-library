import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Group

/-!
# Compact topological groups and their subgroups have small invariant neighborhoods
-/

open Set Topology TopologicalSpace

namespace MathLibrary.Topology.CompactSINGroup

/-- Each open neighborhood of the identity contains an open neighborhood
of the identity invariant under every conjugation. -/
def SIN (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ W : Set G, IsOpen W → (1 : G) ∈ W →
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U ⊆ W ∧
      ∀ g : G, (fun x : G => g * x * g⁻¹) '' U = U

private theorem conj_image_eq_of_closed {G : Type*} [Group G] {U : Set G}
    (h : ∀ g x : G, x ∈ U → g * x * g⁻¹ ∈ U) (g : G) :
    (fun x : G => g * x * g⁻¹) '' U = U := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact h g x hx
  · intro x hx
    refine ⟨g⁻¹ * x * g, ?_, by group⟩
    simpa only [inv_inv] using h g⁻¹ x hx

/-- Math Workspace anchor: h-dceef8ddb8ccb6af
Every compact topological group is a SIN group. Hausdorffness is unnecessary. -/
theorem sin_of_compact {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] : SIN K := by
  intro W hW h1
  let N : Set (K × K) := (fun p : K × K => p.1 * p.2 * p.1⁻¹) ⁻¹' W
  have hN : IsOpen N := hW.preimage IsTopologicalGroup.continuous_conj_prod
  have hprod : univ ×ˢ ({1} : Set K) ⊆ N := by
    rintro ⟨g, x⟩ ⟨-, hx⟩
    have hx' : x = 1 := mem_singleton_iff.mp hx
    subst x
    simpa [N] using h1
  obtain ⟨O, V, -, hV, hO, h1V, hOV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hprod
  have hVV (g x : K) (hx : x ∈ V) : g * x * g⁻¹ ∈ W := by
    have hh : (g, x) ∈ N := hOV ⟨hO (mem_univ g), hx⟩
    exact hh
  let U : Set K := ⋃ g : K, (fun x : K => g * x * g⁻¹) '' V
  have hU : IsOpen U := by
    apply isOpen_iUnion
    intro g
    exact ((isOpenMap_mul_right g⁻¹).comp (isOpenMap_mul_left g)) V hV
  refine ⟨U, hU, ?_, ?_, conj_image_eq_of_closed ?_⟩
  · apply mem_iUnion.mpr
    exact ⟨1, 1, h1V (mem_singleton 1), by simp⟩
  · intro y hy
    obtain ⟨g, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact hVV g x hx
  · intro a y hy
    obtain ⟨g, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨a * g, x, hx, by group⟩

/-- Math Workspace anchor: h-dceef8ddb8ccb6af
Every subgroup of a SIN topological group, with its inherited topology, is
also SIN. In particular this applies to arbitrary subgroups of compact
topological groups, whether closed or not. -/
theorem sin_subgroup {K : Type*} [Group K] [TopologicalSpace K]
    (hK : SIN K) (G : Subgroup K) : SIN G := by
  intro WG hWG h1G
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hWG
  have h1 : (1 : K) ∈ W := h1G
  obtain ⟨U, hU, h1U, hUW, hconj⟩ := hK W hW h1
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, h1U, ?_,
    conj_image_eq_of_closed ?_⟩
  · exact preimage_mono hUW
  · intro g x hx
    change (g : K) * (x : K) * (g : K)⁻¹ ∈ U
    rw [← hconj g.1]
    exact ⟨x.1, hx, rfl⟩

end MathLibrary.Topology.CompactSINGroup
