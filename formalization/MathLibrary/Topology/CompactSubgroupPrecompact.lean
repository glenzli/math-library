import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Subgroups of compact Hausdorff topological groups are precompact
-/

open Set Topology Filter
open scoped Pointwise

namespace MathLibrary.Topology.CompactSubgroupPrecompact

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (S : Subgroup K)

private theorem left_cover {U : Set S} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ F : Finset S, ∀ x : S, ∃ a ∈ F, a⁻¹ * x ∈ U := by
  classical
  obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp hU
  have hW1 : (1 : K) ∈ W := by
    have h : (1 : S) ∈ ((↑) : S → K) ⁻¹' W := hWU ▸ h1
    exact h
  let V : Set K := W ∩ W⁻¹
  have hVo : IsOpen V := hWo.inter hWo.inv
  have hV1 : (1 : K) ∈ V := ⟨hW1, by simpa using hW1⟩
  have hVinv {x : K} (hx : x ∈ V) : x⁻¹ ∈ V :=
    ⟨Set.mem_inv.mp hx.2, Set.mem_inv.mpr (by simpa using hx.1)⟩
  let N (g : K) : Set K := {y | g⁻¹ * y ∈ V}
  have hNo (g : K) : IsOpen (N g) := hVo.preimage (continuous_const_mul g⁻¹)
  have hNg (g : K) : g ∈ N g := by simpa [N] using hV1
  have hcover : closure (S : Set K) ⊆ ⋃ a : S, N (a : K) := by
    intro x hx
    obtain ⟨g, hg, hgS⟩ := mem_closure_iff.mp hx (N x) (hNo x) (hNg x)
    have hg' : x⁻¹ * g ∈ V := hg
    have hh : g⁻¹ * x ∈ V := by
      simpa [mul_inv_rev] using hVinv hg'
    exact mem_iUnion.mpr ⟨⟨g, hgS⟩, hh⟩
  have hc : IsCompact (closure (S : Set K)) := isClosed_closure.isCompact
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover (fun a : S => N (a : K))
    (fun a => hNo a) hcover
  refine ⟨F, fun x => ?_⟩
  have hx := hF (subset_closure x.property)
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  obtain ⟨haF, haN⟩ := mem_iUnion.mp ha
  have hW : ((a : K)⁻¹ * (x : K)) ∈ W := haN.1
  refine ⟨a, haF, ?_⟩
  rw [← hWU]
  exact hW

/-- Math Workspace anchor: h-39dd92c50fea7e69
Any subgroup, with its inherited topology (not assumed closed), of a
compact topological group has actual finite left and right translate
covers for every open identity neighborhood. -/
theorem subgroup_precompact {U : Set S} (hU : IsOpen U) (h1 : 1 ∈ U) :
    (∃ F : Finset S, (F : Set S) * U = univ) ∧
    (∃ H : Finset S, U * (H : Set S) = univ) := by
  classical
  obtain ⟨F, hF⟩ := left_cover S hU h1
  obtain ⟨H, hH⟩ := left_cover S hU.inv (by simpa using h1)
  constructor
  · refine ⟨F, eq_univ_iff_forall.mpr fun g => ?_⟩
    obtain ⟨a, ha, hUa⟩ := hF g
    exact ⟨a, ha, a⁻¹ * g, hUa, by simp⟩
  · refine ⟨H.image Inv.inv, eq_univ_iff_forall.mpr fun g => ?_⟩
    obtain ⟨a, ha, hUi⟩ := hH g⁻¹
    have hUa : g * a ∈ U := by
      have hh := Set.mem_inv.mp hUi
      simpa [mul_inv_rev] using hh
    exact ⟨g * a, hUa, a⁻¹, Finset.mem_image_of_mem _ ha, by simp⟩

end MathLibrary.Topology.CompactSubgroupPrecompact
