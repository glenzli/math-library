import MathLibrary.NetworkFlow.AlternatingAllocations
import MathLibrary.NetworkFlow.GallaiEdmondsSets

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds

open BarrierMatching AlternatingAllocation

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}

/-- An unassigned factor-critical component can expose any specified vertex. -/
theorem residual_vertex_exposed_of_free (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    {Q : Components G S} (hFree : Q ∉ Set.range f.val) (x : Q.supp) : x.val.val ∈ D G := by
  classical
  obtain ⟨base⟩ := completion_exists hS f
  let mark : ∀ C, Mark f C := Function.update base.mark Q ⟨x, fun s hs => (hFree ⟨s, hs⟩).elim⟩
  have hMark : (mark Q).val = x := by simp [mark]
  have hLocal (C : Components G S) : Nonempty (PerfectCompletions (mark C).val) := by
    obtain ⟨M, hM⟩ := (maximal_deficiency_components_factor_critical hS C).2 (mark C).val
    exact ⟨⟨M, hM⟩⟩
  let a : Completion f := ⟨mark, fun C => Classical.choice (hLocal C)⟩
  let M := completionEquivMaximum hS ⟨f, a⟩
  let lift (C : Components G S) : RemainingGraph (mark C).val →g G := ⟨fun w => w.val.val.val, fun h => h⟩
  let cross (s : S) := G.subgraphOfAdj ((mark (f.val s)).property s rfl)
  have hverts : M.val.verts = (⋃ C, lift C '' (a.matching C).val.verts) ∪
      ⋃ s : S, ({s.val, (mark (f.val s)).val.val.val} : Set V) := by
    change ((⨆ C, (a.matching C).val.map (lift C)) ⊔ (⨆ s, cross s)).verts = _
    simp [Subgraph.verts_iSup, cross]
    rfl
  refine ⟨M, ?_⟩
  rw [hverts, Set.mem_union]
  rintro (hi | he)
  · obtain ⟨C, u, _, hu⟩ := Set.mem_iUnion.mp hi
    have hu' : u.val.val = x.val := Subtype.ext hu
    have hC : C = Q := u.val.property.symm.trans
      ((congrArg (G.induce Sᶜ).connectedComponentMk hu').trans x.property)
    subst C
    exact u.property ((Subtype.ext hu').trans hMark.symm)
  · obtain ⟨s, hs | hs⟩ := Set.mem_iUnion.mp he
    · exact x.val.property (hs.symm ▸ s.property)
    · have hs' : (mark (f.val s)).val.val = x.val := Subtype.ext hs.symm
      exact hFree ⟨s, (mark (f.val s)).val.property.symm.trans
        ((congrArg (G.induce Sᶜ).connectedComponentMk hs').trans x.property)⟩

/-- The exposed vertices are precisely the vertices in components that can be left unassigned. -/
theorem exposed_iff_component_free (hS : IsMaximalDeficiencySet G S) (v : V) :
    v ∈ D G ↔ ∃ hv : v ∉ S, ∃ f : Allocation G S,
      (G.induce Sᶜ).connectedComponentMk (⟨v, hv⟩ : (Sᶜ : Set V)) ∉ Set.range f.val := by
  constructor
  · rintro ⟨M, hv⟩
    have hP := (maximum_iff_component_pattern M.property.1 hS.1).mp M.property.2
    have hvS : v ∉ S := by
      intro h
      obtain ⟨w, hw⟩ := hP.deleted_has_residual_partner ⟨v, h⟩
      exact hv (M.val.edge_vert hw)
    let x : (Sᶜ : Set V) := ⟨v, hvS⟩
    let Q := (G.induce Sᶜ).connectedComponentMk x
    obtain ⟨g, hg⟩ := odd_component_assignment M.property.1 hP
    let f : Allocation G S := ⟨⟨fun s => (g s).val, fun s t he => g.injective (Subtype.ext he)⟩,
      fun s => (hg s).imp (fun _ h => M.val.adj_sub h)⟩
    refine ⟨hvS, f, ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := hg s
    have he : y.val ∈ exceptionalVertices M.val S := (exceptional_iff_unmatched_or_crossing M.property.1 y.val).mpr
      (Or.inr ⟨s, M.val.symm hy⟩)
    have hx : x ∈ exceptionalVertices M.val S := (exceptional_iff_unmatched_or_crossing M.property.1 x).mpr (Or.inl hv)
    have ho := (maximal_deficiency_components_factor_critical hS Q).1
    have hOdd : Odd Q.supp.ncard := by simpa only [Nat.card_coe_set_eq] using ho
    have hq : (g s).val = Q := hs
    have hY : y.val ∈ Q.supp := by rw [← hq]; exact y.property
    have hE : y.val = x := (hP.unique_odd_exception Q hOdd).unique ⟨hY, he⟩ ⟨rfl, hx⟩
    have hV : y.val.val = v := congrArg (fun w : (Sᶜ : Set V) => w.val) hE
    exact hv (hV ▸ M.val.edge_vert (M.val.symm hy))
  · rintro ⟨hv, f, hf⟩
    let Q := (G.induce Sᶜ).connectedComponentMk (⟨v, hv⟩ : (Sᶜ : Set V))
    exact residual_vertex_exposed_of_free hS f (Q := Q) hf ⟨⟨v, hv⟩, rfl⟩

theorem exposed_iff_reachable (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) (v : V) :
    v ∈ D G ↔ ∃ hv : v ∉ S,
      (G.induce Sᶜ).connectedComponentMk (⟨v, hv⟩ : (Sᶜ : Set V)) ∈ rightReach (BarrierAdjacency G S) f.val := by
  rw [exposed_iff_component_free hS]
  exact exists_congr (fun _ => ((barrier_reachable_rules hS f).1 _).symm)

/-- Strict Hall surplus in a barrier allocation means each residual component can be avoided.

Math Workspace anchor: h-083b538198b39c0f -/
theorem robust_hall_barrier (f : Allocation G S) :
    (∀ Q : Components G S, ∃ g : Allocation G S, Q ∉ Set.range g.val) ↔
      ∀ U : Set S, U.Nonempty → U.ncard + 1 ≤ (neighbors (BarrierAdjacency G S) U).ncard := by
  rw [← robust_hall (BarrierAdjacency G S) f.val f.property]
  exact ⟨fun h Q => let ⟨g, hg⟩ := h Q; ⟨g.val, g.property, hg⟩,
    fun h Q => let ⟨g, hg, hQ⟩ := h Q; ⟨⟨g, hg⟩, hQ⟩⟩

/-- Strict Hall surplus for a maximal barrier is equivalent to exposing every residual vertex. -/
theorem robust_hall_iff_all_residual_vertices_exposed (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    (∀ U : Set S, U.Nonempty → U.ncard + 1 ≤ (neighbors (BarrierAdjacency G S) U).ncard) ↔
      ∀ v ∉ S, v ∈ D G := by
  rw [← robust_hall_barrier f]
  constructor
  · intro h v hv
    let x : (Sᶜ : Set V) := ⟨v, hv⟩
    let Q := (G.induce Sᶜ).connectedComponentMk x
    obtain ⟨g, hg⟩ := h Q
    exact residual_vertex_exposed_of_free hS g hg ⟨x, rfl⟩
  · intro h Q
    obtain ⟨x, hx⟩ := Q.nonempty_supp
    obtain ⟨hv, g, hg⟩ := (exposed_iff_component_free hS x.val).mp (h x.val x.property)
    have he : (G.induce Sᶜ).connectedComponentMk (⟨x.val, hv⟩ : (Sᶜ : Set V)) = Q := hx
    exact ⟨g, he ▸ hg⟩

end MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds
