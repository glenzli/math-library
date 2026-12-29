import MathLibrary.AnalyticCombinatorics.StirlingPartitions
import MathLibrary.AnalyticCombinatorics.LagrangeInversion
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walks.Maps
import Mathlib.Order.Partition.Finpartition

namespace MathLibrary.AnalyticCombinatorics
open SimpleGraph Finset PowerSeries
open scoped Classical

variable {V : Type}

/-- Actual finite-label simple connected acyclic graph, not a formal candidate. 
Math Workspace anchor: h-d9ecba905ae50e5d
-/
def LabelledTree (V : Type) := {G : SimpleGraph V // G.IsTree}

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def RootedLabelledTree (V : Type) := LabelledTree V × V

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def AwayFromRoot (r : V) := {v : V // v≠r}

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def deleteTreeRoot (G : SimpleGraph V) (r : V) : SimpleGraph (AwayFromRoot r) :=
  G.induce {v | v≠r}

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem deleteTreeRoot_acyclic (G : SimpleGraph V) (r : V) (hG : G.IsTree) :
    (deleteTreeRoot G r).IsAcyclic := hG.isAcyclic.induce _

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem deleteTreeRoot_component_tree (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (C : (deleteTreeRoot G r).ConnectedComponent) : C.toSimpleGraph.IsTree :=
  ⟨C.connected_toSimpleGraph, (deleteTreeRoot_acyclic G r hG).induce C.supp⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem deleteTreeRoot_path_first (G : SimpleGraph V) (r v : V) (hv : v≠r)
    (p : G.Walk r v) (hp : p.IsPath) :
    ∃ u : AwayFromRoot r, G.Adj r u.val ∧ (deleteTreeRoot G r).Reachable u ⟨v,hv⟩ := by
  cases p with
  | nil => exact False.elim (hv rfl)
  | cons ha q =>
    have hq := (Walk.cons_isPath_iff ha q).mp hp
    have hs : ∀ x ∈ q.support, x ∈ ({v | v≠r} : Set V) := by
      intro x hx hxr
      exact hq.2 (hxr ▸ hx)
    let u : AwayFromRoot r := ⟨_,hs _ q.start_mem_support⟩
    have hreach : (deleteTreeRoot G r).Reachable u ⟨v,hv⟩ := (q.induce {v | v≠r} hs).reachable
    exact ⟨u,ha,hreach⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem deleteTreeRoot_neighbor_exists (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (C : (deleteTreeRoot G r).ConnectedComponent) :
    ∃ u : AwayFromRoot r, u ∈ C.supp ∧ G.Adj r u.val := by
  obtain ⟨w,hw⟩ := C.nonempty_supp
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path r w.val
  obtain ⟨u,ha,hr⟩ := deleteTreeRoot_path_first G r w.val w.property p hp
  refine ⟨u,?_ ,ha⟩
  rw [ConnectedComponent.mem_supp_iff] at hw ⊢
  exact (ConnectedComponent.sound hr).trans hw

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem deleteTreeRoot_neighbor_unique (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (C : (deleteTreeRoot G r).ConnectedComponent) {u v : AwayFromRoot r}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) (hua : G.Adj r u.val) (hva : G.Adj r v.val) :
    u=v := by
  have hr := C.reachable_of_mem_supp hu hv
  apply hr.elim_path
  intro p
  let emb : deleteTreeRoot G r ↪g G := SimpleGraph.Embedding.induce {v | v≠r}
  let q : G.Walk u.val v.val := p.val.map emb.toHom
  have hq : q.IsPath := Walk.map_isPath_of_injective emb.injective p.property
  have hnot : r ∉ q.support := by
    intro hh
    change r ∈ (p.val.map emb.toHom).support at hh
    rw [Walk.support_map] at hh
    obtain ⟨z,_,hz⟩ := List.mem_map.mp hh
    exact z.property hz
  have ha : (Walk.cons hua q).IsPath := hq.cons hnot
  have hb : (Walk.cons hva (.nil : G.Walk v.val v.val)).IsPath :=
    Walk.IsPath.nil.cons (by simpa using v.property.symm)
  have he := (hG.existsUnique_path r v.val).unique ha hb
  have hs := congrArg Walk.snd he
  rw [Walk.snd_cons,Walk.snd_cons] at hs
  exact Subtype.ext hs

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem deleteTreeRoot_unique_neighbor (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (C : (deleteTreeRoot G r).ConnectedComponent) :
    ∃! u : AwayFromRoot r, u ∈ C.supp ∧ G.Adj r u.val := by
  obtain ⟨u,hu,ha⟩ := deleteTreeRoot_neighbor_exists G r hG C
  exact ⟨u,⟨hu,ha⟩,fun v hv => deleteTreeRoot_neighbor_unique G r hG C hv.1 hu hv.2 ha⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def deleteTreeRoot_component_root (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (C : (deleteTreeRoot G r).ConnectedComponent) : C :=
  ⟨(deleteTreeRoot_neighbor_exists G r hG C).choose,
    (deleteTreeRoot_neighbor_exists G r hG C).choose_spec.1⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem deleteTreeRoot_component_root_adj (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (C : (deleteTreeRoot G r).ConnectedComponent) :
    G.Adj r (deleteTreeRoot_component_root G r hG C).val.val :=
  (deleteTreeRoot_neighbor_exists G r hG C).choose_spec.2

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def deleteTreeRoot_component_rooted (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (C : (deleteTreeRoot G r).ConnectedComponent) : RootedLabelledTree C :=
  ⟨⟨C.toSimpleGraph,deleteTreeRoot_component_tree G r hG C⟩,
    deleteTreeRoot_component_root G r hG C⟩


/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def rootForestBase {r : V} (F : SimpleGraph (AwayFromRoot r)) : SimpleGraph V :=
  F.spanningCoe

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootForestBase_adj {r : V} (F : SimpleGraph (AwayFromRoot r)) (a b : V) :
    (rootForestBase F).Adj a b ↔ ∃ ha : a≠r, ∃ hb : b≠r, F.Adj ⟨a,ha⟩ ⟨b,hb⟩ := by
  rw [rootForestBase,SimpleGraph.map_adj (Function.Embedding.subtype _)]
  constructor
  · rintro ⟨⟨a',ha⟩,⟨b',hb⟩,h,rfl,rfl⟩
    exact ⟨ha,hb,h⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,h,rfl,rfl⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootForestBase_delete {r : V} (F : SimpleGraph (AwayFromRoot r)) :
    deleteTreeRoot (rootForestBase F) r=F := by
  exact induce_spanningCoe

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootForestBase_walk_away {r : V} (F : SimpleGraph (AwayFromRoot r)) {a b : V}
    (p : (rootForestBase F).Walk a b) (ha : a≠r) :
    ∀ x ∈ p.support, x≠r := by
  induction p with
  | nil => simpa
  | cons h q ih =>
    have hb := (rootForestBase_adj F _ _).mp h
    obtain ⟨_,hb,_⟩ := hb
    intro x hx
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ha
    · exact ih hb x hx

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootForestBase_acyclic {r : V} (F : SimpleGraph (AwayFromRoot r))
    (hF : F.IsAcyclic) : (rootForestBase F).IsAcyclic := by
  intro a p hp
  have ha : a≠r := by
    by_contra heq
    subst a
    have hne := hp.not_nil
    cases p with
    | nil => exact hne (by simp)
    | cons h q =>
      obtain ⟨hrr,_,_⟩ := (rootForestBase_adj F _ _).mp h
      exact hrr rfl
  have hs : ∀ x ∈ p.support, x ∈ ({v | v≠r}:Set V) := rootForestBase_walk_away F p ha
  let q := p.induce {v | v≠r} hs
  have hmap : q.map (Embedding.induce _).toHom=p := Walk.map_induce p hs
  have hq : q.IsCycle := by
    rw [←hmap] at hp
    exact (Walk.map_isCycle_iff_of_injective (Embedding.induce (G:=rootForestBase F) {v : V | v≠r}).injective).mp hp
  have heq : (rootForestBase F).induce {v | v≠r}=F := rootForestBase_delete F
  exact (heq ▸ hF) q hq

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def rootAttach {r : V} (F : SimpleGraph (AwayFromRoot r)) (R : Finset (AwayFromRoot r)) :
    SimpleGraph V :=
  rootForestBase F ⊔ fromEdgeSet ((fun a : AwayFromRoot r => s(r,a.val)) '' (R : Set (AwayFromRoot r)))

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_adj {r : V} (F : SimpleGraph (AwayFromRoot r)) (R : Finset (AwayFromRoot r))
    (a b : V) :
    (rootAttach F R).Adj a b ↔ (rootForestBase F).Adj a b ∨
      (∃ t ∈ R, (a=r ∧ b=t.val) ∨ (a=t.val ∧ b=r)) := by
  rw [rootAttach,SimpleGraph.sup_adj,fromEdgeSet_adj]
  constructor
  · rintro (h|⟨⟨t,ht,he⟩,hne⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t,ht,(Sym2.eq_iff.mp he).elim (fun h => Or.inl ⟨h.1.symm,h.2.symm⟩)
        (fun h => Or.inr ⟨h.2.symm,h.1.symm⟩)⟩
  · rintro (h|⟨t,ht,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨t,ht,rfl⟩,t.property.symm⟩
    · exact Or.inr ⟨⟨t,ht,Sym2.eq_swap⟩,t.property⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_empty {r : V} (F : SimpleGraph (AwayFromRoot r)) :
    rootAttach F ∅=rootForestBase F := by
  ext a b
  rw [rootAttach_adj]
  simp

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_insert {r : V} (F : SimpleGraph (AwayFromRoot r)) (R : Finset (AwayFromRoot r))
    (u : AwayFromRoot r) :
    rootAttach F (insert u R)=rootAttach F R ⊔ fromEdgeSet {s(r,u.val)} := by
  ext a b
  rw [rootAttach_adj,SimpleGraph.sup_adj,rootAttach_adj,fromEdgeSet_adj]
  simp only [Set.mem_singleton_iff,Sym2.eq_iff]
  constructor
  · rintro (ha|⟨t,ht,h⟩)
    · exact Or.inl (Or.inl ha)
    · rcases mem_insert.mp ht with rfl|hR
      · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,t.property.symm⟩
        · exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,t.property⟩
      · exact Or.inl (Or.inr ⟨t,hR,h⟩)
  · rintro ((ha|⟨t,ht,h⟩)|⟨h,_⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨t,mem_insert_of_mem ht,h⟩
    · exact Or.inr ⟨u,mem_insert_self _ _,h⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def RootComponentDistinct {U : Type} (F : SimpleGraph U)
    (R : Finset U) : Prop :=
  ∀ u ∈ R, ∀ v ∈ R, F.Reachable u v → u=v

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_no_reach {r : V} (F : SimpleGraph (AwayFromRoot r))
    (R : Finset (AwayFromRoot r)) (u : AwayFromRoot r)
    (hR : ∀ v ∈ R, ¬F.Reachable v u) : ¬(rootAttach F R).Reachable r u.val := by
  let P : V → Prop := fun x => ∃ hx : x≠r, F.Reachable ⟨x,hx⟩ u
  have hr : ¬P r := fun ⟨h,_⟩ => h rfl
  have hu : P u.val := ⟨u.property,Reachable.rfl⟩
  have hpres : ∀ a b, (rootAttach F R).Adj a b → (P a ↔ P b) := by
    intro a b hab
    rcases (rootAttach_adj F R a b).mp hab with h|⟨t,ht,h⟩
    · obtain ⟨ha,hb,he⟩ := (rootForestBase_adj F a b).mp h
      constructor
      · rintro ⟨_,h⟩
        exact ⟨hb,he.symm.reachable.trans h⟩
      · rintro ⟨_,h⟩
        exact ⟨ha,he.reachable.trans h⟩
    · have ht' : ¬P t.val := fun ⟨_,h⟩ => hR t ht h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hr,ht']
  have hw : ∀ a b (p : (rootAttach F R).Walk a b), P a ↔ P b := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h q ih => exact (hpres _ _ h).trans ih
  intro h
  exact hr ((hw _ _ h.some).mpr hu)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_acyclic {r : V} (F : SimpleGraph (AwayFromRoot r)) (hF : F.IsAcyclic)
    (R : Finset (AwayFromRoot r)) (hR : RootComponentDistinct F R) :
    (rootAttach F R).IsAcyclic := by
  induction R using Finset.induction_on with
  | empty => rw [rootAttach_empty]; exact rootForestBase_acyclic F hF
  | @insert u R hu ih =>
    have hR' : RootComponentDistinct F R := fun a ha b hb h =>
      hR a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) h
    have hn : ∀ v ∈ R, ¬F.Reachable v u := by
      intro v hv h
      exact hu ((hR v (mem_insert_of_mem hv) u (mem_insert_self _ _) h) ▸ hv)
    rw [rootAttach_insert]
    exact (ih hR').isAcyclic_sup_fromEdgeSet_of_not_reachable (rootAttach_no_reach F R u hn)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_connected {r : V} (F : SimpleGraph (AwayFromRoot r))
    (R : Finset (AwayFromRoot r))
    (hR : ∀ C : F.ConnectedComponent, ∃ u ∈ R, u∈C.supp) :
    (rootAttach F R).Connected := by
  let H := rootAttach F R
  have ha : ∀ v : V, H.Reachable r v := by
    intro v
    by_cases hv : v=r
    · rw [hv]
    · let w : AwayFromRoot r := ⟨v,hv⟩
      obtain ⟨u,hu,hC⟩ := hR (F.connectedComponentMk w)
      have he : H.Adj r u.val := (rootAttach_adj F R _ _).mpr (Or.inr ⟨u,hu,Or.inl ⟨rfl,rfl⟩⟩)
      have hr : F.Reachable u w := (F.connectedComponentMk w).reachable_of_mem_supp hC rfl
      let emb : F ↪g rootForestBase F := SimpleGraph.Embedding.map .. 
      have hw : H.Reachable u.val w.val := (hr.map emb.toHom).mono le_sup_left
      exact he.reachable.trans hw
  letI : Nonempty V := ⟨r⟩
  exact Connected.mk (fun a b => (ha a).symm.trans (ha b))

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_isTree {r : V} (F : SimpleGraph (AwayFromRoot r)) (hF : F.IsAcyclic)
    (R : Finset (AwayFromRoot r)) (hD : RootComponentDistinct F R)
    (hR : ∀ C : F.ConnectedComponent, ∃ u ∈ R, u∈C.supp) :
    (rootAttach F R).IsTree :=
  ⟨rootAttach_connected F R hR,rootAttach_acyclic F hF R hD⟩


/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_delete {r : V} (F : SimpleGraph (AwayFromRoot r)) (R : Finset (AwayFromRoot r)) :
    deleteTreeRoot (rootAttach F R) r=F := by
  ext a b
  change (rootAttach F R).Adj a.val b.val ↔ F.Adj a b
  rw [rootAttach_adj,rootForestBase_adj]
  constructor
  · rintro (⟨ha,hb,h⟩|⟨t,_,(⟨ha,hb⟩|⟨ha,hb⟩)⟩)
    · exact h
    · exact False.elim (a.property ha)
    · exact False.elim (b.property hb)
  · intro h
    exact Or.inl ⟨a.property,b.property,h⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_neighbor_iff {r : V} (F : SimpleGraph (AwayFromRoot r))
    (R : Finset (AwayFromRoot r)) (u : AwayFromRoot r) :
    (rootAttach F R).Adj r u.val ↔ u∈R := by
  rw [rootAttach_adj,rootForestBase_adj]
  constructor
  · rintro (⟨h,_,_⟩|⟨t,ht,(⟨_,he⟩|⟨he,_⟩)⟩)
    · exact False.elim (h rfl)
    · exact (Subtype.ext he : u=t) ▸ ht
    · exact False.elim (t.property he.symm)
  · intro hu
    exact Or.inr ⟨u,hu,Or.inl ⟨rfl,rfl⟩⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def rootNeighbors [Finite V] (G : SimpleGraph V) (r : V) : Finset (AwayFromRoot r) :=
  letI : Fintype (AwayFromRoot r) := @Fintype.ofFinite _ (Finite.of_injective Subtype.val Subtype.val_injective)
  univ.filter (fun a => G.Adj r a.val)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem mem_rootNeighbors [Finite V] (G : SimpleGraph V) (r : V) (u : AwayFromRoot r) :
    u∈rootNeighbors G r ↔ G.Adj r u.val := by simp [rootNeighbors]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootNeighbors_distinct [Finite V] (G : SimpleGraph V) (r : V) (hG : G.IsTree) :
    RootComponentDistinct (deleteTreeRoot G r) (rootNeighbors G r) := by
  intro u hu v hv h
  exact deleteTreeRoot_neighbor_unique G r hG ((deleteTreeRoot G r).connectedComponentMk u)
    rfl (ConnectedComponent.sound h).symm ((mem_rootNeighbors G r u).mp hu) ((mem_rootNeighbors G r v).mp hv)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootNeighbors_cover [Finite V] (G : SimpleGraph V) (r : V) (hG : G.IsTree) :
    ∀ C : (deleteTreeRoot G r).ConnectedComponent, ∃ u ∈ rootNeighbors G r, u∈C.supp := by
  intro C
  obtain ⟨u,hu,ha⟩ := deleteTreeRoot_neighbor_exists G r hG C
  exact ⟨u,(mem_rootNeighbors G r u).mpr ha,hu⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootAttach_delete_inverse [Finite V] (G : SimpleGraph V) (r : V) :
    rootAttach (deleteTreeRoot G r) (rootNeighbors G r)=G := by
  ext a b
  by_cases ha : a=r
  · subst a
    by_cases hb : b=r
    · subst b; simp
    · exact (rootAttach_neighbor_iff _ _ (⟨b,hb⟩ : AwayFromRoot r)).trans (mem_rootNeighbors G r _)
  · by_cases hb : b=r
    · subst b
      rw [adj_comm,rootAttach_neighbor_iff _ _ (⟨a,ha⟩ : AwayFromRoot r),mem_rootNeighbors,adj_comm]
    · exact Iff.of_eq (congrArg (fun H : SimpleGraph (AwayFromRoot r) =>
          H.Adj (⟨a,ha⟩ : AwayFromRoot r) ⟨b,hb⟩) (rootAttach_delete _ _))

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootNeighbors_attach_inverse [Finite V] {r : V} (F : SimpleGraph (AwayFromRoot r))
    (R : Finset (AwayFromRoot r)) : rootNeighbors (rootAttach F R) r=R := by
  ext u
  exact (mem_rootNeighbors _ _ _).trans (rootAttach_neighbor_iff F R u)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def RootedForest (U : Type) := {p : SimpleGraph U × Finset U //
  p.1.IsAcyclic ∧ RootComponentDistinct p.1 p.2 ∧
    (∀ C : p.1.ConnectedComponent, ∃ u ∈ p.2, u∈C.supp)}

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
abbrev RootedForestData (r : V) := RootedForest (AwayFromRoot r)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def labelledTree_rootForestEquiv [Finite V] (r : V) :
    LabelledTree V ≃ RootedForestData r where
  toFun G := ⟨⟨deleteTreeRoot G.val r,rootNeighbors G.val r⟩,
    deleteTreeRoot_acyclic G.val r G.property,rootNeighbors_distinct G.val r G.property,
    rootNeighbors_cover G.val r G.property⟩
  invFun P := ⟨rootAttach P.val.1 P.val.2,
    rootAttach_isTree P.val.1 P.property.1 P.val.2 P.property.2.1 P.property.2.2⟩
  left_inv G := Subtype.ext (rootAttach_delete_inverse G.val r)
  right_inv P := by
    apply Subtype.ext
    apply Prod.ext
    · exact rootAttach_delete P.val.1 P.val.2
    · exact rootNeighbors_attach_inverse P.val.1 P.val.2


section Partitions
variable {U : Type} [Fintype U] [DecidableEq U]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def forestPartition (F : SimpleGraph U) : Finpartition (univ : Finset U) :=
  Finpartition.ofSetoid F.reachableSetoid

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forestPartition_mem_part (F : SimpleGraph U) (u v : U) :
    v∈(forestPartition F).part u ↔ F.Reachable u v :=
  Finpartition.mem_part_ofSetoid_iff_rel

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def RootedTreePartition (U : Type) [Fintype U] [DecidableEq U] :=
    Σ P : Finpartition (univ : Finset U), (t : P.parts) → RootedLabelledTree ↥t.val

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem part_unique (P : Finpartition (univ : Finset U)) {a b : P.parts} {v : U}
    (ha : v∈a.val) (hb : v∈b.val) : a=b :=
  Subtype.ext (P.eq_of_mem_parts a.property b.property ha hb)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def treePartitionGraph (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) : SimpleGraph U where
  Adj u v := ∃ t : P.parts, ∃ hu : u∈t.val, ∃ hv : v∈t.val, (D t).1.val.Adj ⟨u,hu⟩ ⟨v,hv⟩
  symm u v := by rintro ⟨t,hu,hv,h⟩; exact ⟨t,hv,hu,h.symm⟩
  loopless := ⟨fun u => by rintro ⟨t,hu,hv,h⟩; exact h.ne (Subtype.ext rfl)⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionGraph_induce (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) (t : P.parts) :
    (treePartitionGraph P D).induce (t.val : Set U)=(D t).1.val := by
  ext a b
  change (∃ s : P.parts, ∃ hu : a.val∈s.val, ∃ hv : b.val∈s.val, (D s).1.val.Adj ⟨a.val,hu⟩ ⟨b.val,hv⟩)
    ↔ (D t).1.val.Adj a b
  constructor
  · rintro ⟨s,ha,hb,h⟩
    have he := part_unique P ha a.property
    subst s
    exact h
  · intro h
    exact ⟨t,a.property,b.property,h⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionGraph_adj_part (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) {a b : U}
    (h : (treePartitionGraph P D).Adj a b) : P.part a=P.part b := by
  obtain ⟨t,ha,hb,_⟩ := h
  rw [P.part_eq_of_mem t.property ha,P.part_eq_of_mem t.property hb]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionGraph_walk_part (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) {a b : U}
    (p : (treePartitionGraph P D).Walk a b) :
    ∀ v ∈ p.support, P.part v=P.part a := by
  induction p with
  | nil => simp
  | cons h q ih =>
    intro v hv
    rw [Walk.support_cons,List.mem_cons] at hv
    rcases hv with rfl|hv
    · rfl
    · exact (ih _ hv).trans (treePartitionGraph_adj_part P D h).symm

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionGraph_reachable (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) (u v : U) :
    (treePartitionGraph P D).Reachable u v ↔ P.part u=P.part v := by
  constructor
  · intro h
    exact (treePartitionGraph_walk_part P D h.some _ h.some.end_mem_support).symm
  · intro hp
    let t : P.parts := ⟨P.part u,P.part_mem.mpr (mem_univ _)⟩
    have hu : u∈t.val := P.mem_part (mem_univ _)
    have hv : v∈t.val := by
      change v∈P.part u
      rw [hp]
      exact P.mem_part (mem_univ _)
    have he := treePartitionGraph_induce P D t
    have hr : ((treePartitionGraph P D).induce (t.val : Set U)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ :=
      he ▸ (D t).1.property.connected ⟨u,hu⟩ ⟨v,hv⟩
    exact hr.map (Embedding.induce _).toHom

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionGraph_acyclic (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) : (treePartitionGraph P D).IsAcyclic := by
  intro u p hp
  let t : P.parts := ⟨P.part u,P.part_mem.mpr (mem_univ _)⟩
  have hs : ∀ v ∈ p.support, v∈(t.val : Set U) := by
    intro v hv
    have he := treePartitionGraph_walk_part P D p v hv
    change v∈P.part u
    rw [←he]
    exact P.mem_part (mem_univ v)
  let q := p.induce (t.val : Set U) hs
  have hm : q.map (Embedding.induce _).toHom=p := Walk.map_induce p hs
  have hq : q.IsCycle := by
    rw [←hm] at hp
    exact (Walk.map_isCycle_iff_of_injective (Embedding.induce (G:=treePartitionGraph P D) _).injective).mp hp
  have he := treePartitionGraph_induce P D t
  exact (he ▸ (D t).1.property.isAcyclic) q hq

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def treePartitionRoots (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) : Finset U :=
  (univ : Finset P.parts).image (fun t => (D t).2.val)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionRoots_mem (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) (u : U) :
    u∈treePartitionRoots P D ↔ ∃ t : P.parts, (D t).2.val=u := by
  simp [treePartitionRoots]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionRoots_distinct (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) :
    RootComponentDistinct (treePartitionGraph P D) (treePartitionRoots P D) := by
  intro a ha b hb hab
  obtain ⟨t,ht⟩ := (treePartitionRoots_mem P D a).mp ha
  obtain ⟨s,hs⟩ := (treePartitionRoots_mem P D b).mp hb
  have hp := (treePartitionGraph_reachable P D a b).mp hab
  rw [←ht,←hs,P.part_eq_of_mem t.property (D t).2.property,P.part_eq_of_mem s.property (D s).2.property] at hp
  have hts : t=s := Subtype.ext hp
  subst s
  exact ht.symm.trans hs

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionRoots_cover (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) :
    ∀ C : (treePartitionGraph P D).ConnectedComponent,
      ∃ u ∈ treePartitionRoots P D, u∈C.supp := by
  intro C
  obtain ⟨u,hu⟩ := C.nonempty_supp
  let t : P.parts := ⟨P.part u,P.part_mem.mpr (mem_univ _)⟩
  refine ⟨(D t).2.val,(treePartitionRoots_mem P D _).mpr ⟨t,rfl⟩,?_⟩
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  apply Eq.trans _ hu
  apply ConnectedComponent.sound
  apply (treePartitionGraph_reachable P D _ _).mpr
  exact P.part_eq_of_mem t.property (D t).2.property

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def treePartition_toForest (Q : RootedTreePartition U) : RootedForest U :=
  ⟨⟨treePartitionGraph Q.1 Q.2,treePartitionRoots Q.1 Q.2⟩,
    treePartitionGraph_acyclic Q.1 Q.2,treePartitionRoots_distinct Q.1 Q.2,
    treePartitionRoots_cover Q.1 Q.2⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionGraph_partition (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → RootedLabelledTree ↥t.val) :
    forestPartition (treePartitionGraph P D)=P := by
  have hp : ∀ u : U, (forestPartition (treePartitionGraph P D)).part u=P.part u := by
    intro u
    ext v
    rw [forestPartition_mem_part,treePartitionGraph_reachable,P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
    exact eq_comm
  apply Finpartition.ext
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu⟩ := (forestPartition (treePartitionGraph P D)).nonempty_of_mem_parts ht
    rw [←(forestPartition (treePartitionGraph P D)).part_eq_of_mem ht hu,hp u]
    exact P.part_mem.mpr (mem_univ _)
  · intro ht
    obtain ⟨u,hu⟩ := P.nonempty_of_mem_parts ht
    rw [←P.part_eq_of_mem ht hu,←hp u]
    exact (forestPartition (treePartitionGraph P D)).part_mem.mpr (mem_univ _)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forestPartition_same_part (F : SimpleGraph U) (u v : U) :
    (forestPartition F).part u=(forestPartition F).part v ↔ F.Reachable u v := by
  rw [←forestPartition_mem_part F u v,
    (forestPartition F).mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
  exact eq_comm

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forestPartition_walk_part (F : SimpleGraph U) {a b : U} (p : F.Walk a b) :
    ∀ v ∈ p.support, (forestPartition F).part v=(forestPartition F).part a := by
  induction p with
  | nil => simp
  | cons h q ih =>
    intro v hv
    rw [Walk.support_cons,List.mem_cons] at hv
    rcases hv with rfl|hv
    · rfl
    · exact (ih _ hv).trans ((forestPartition_same_part F _ _).mpr h.reachable).symm

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forestPartition_induce_connected (F : SimpleGraph U) (t : (forestPartition F).parts) :
    (F.induce (t.val : Set U)).Connected := by
  let P := forestPartition F
  obtain ⟨u,hu⟩ := P.nonempty_of_mem_parts t.property
  letI : Nonempty ↥(t.val : Set U) := ⟨⟨u,hu⟩⟩
  apply Connected.mk
  intro a b
  have ha : P.part a.val=t.val := P.part_eq_of_mem t.property a.property
  have hb : P.part b.val=t.val := P.part_eq_of_mem t.property b.property
  have hreach := (forestPartition_same_part F a.val b.val).mp (ha.trans hb.symm)
  let p := hreach.some
  have hs : ∀ v ∈ p.support, v∈(t.val : Set U) := by
    intro v hv
    have he := forestPartition_walk_part F p v hv
    exact (P.part_eq_iff_mem t.property).mp (he.trans ha)
  exact (p.induce _ hs).reachable

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forestPartition_induce_tree (F : SimpleGraph U) (hF : F.IsAcyclic)
    (t : (forestPartition F).parts) : (F.induce (t.val : Set U)).IsTree :=
  ⟨forestPartition_induce_connected F t,hF.induce _⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forestPartition_root_exists (A : RootedForest U) (t : (forestPartition A.val.1).parts) :
    ∃ u ∈ A.val.2, u∈t.val := by
  let F := A.val.1
  let P := forestPartition F
  obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts t.property
  obtain ⟨u,hu,hr⟩ := A.property.2.2 (F.connectedComponentMk a)
  refine ⟨u,hu,?_⟩
  have hreach : F.Reachable u a := ConnectedComponent.exact hr
  exact (P.part_eq_iff_mem t.property).mp
    (((forestPartition_same_part F u a).mpr hreach).trans (P.part_eq_of_mem t.property ha))

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def forestPartition_root (A : RootedForest U) (t : (forestPartition A.val.1).parts) : t.val :=
  ⟨(forestPartition_root_exists A t).choose, (forestPartition_root_exists A t).choose_spec.2⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forestPartition_root_mem (A : RootedForest U) (t : (forestPartition A.val.1).parts) :
    (forestPartition_root A t).val∈A.val.2 := (forestPartition_root_exists A t).choose_spec.1

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def forest_asTreePartition (A : RootedForest U) : RootedTreePartition U :=
  ⟨forestPartition A.val.1, fun t =>
    ⟨⟨A.val.1.induce (t.val : Set U), forestPartition_induce_tree A.val.1 A.property.1 t⟩,
      forestPartition_root A t⟩⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forest_asTreePartition_graph (A : RootedForest U) :
    treePartitionGraph (forest_asTreePartition A).1 (forest_asTreePartition A).2=A.val.1 := by
  ext a b
  let P := forestPartition A.val.1
  change (∃ t : P.parts, ∃ ha : a∈t.val, ∃ hb : b∈t.val, A.val.1.Adj a b) ↔ A.val.1.Adj a b
  constructor
  · rintro ⟨t,ha,hb,h⟩
    exact h
  · intro h
    let t : P.parts := ⟨P.part a,P.part_mem.mpr (mem_univ _)⟩
    exact ⟨t,P.mem_part (mem_univ _),(forestPartition_mem_part A.val.1 a b).mpr h.reachable,h⟩

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem forest_asTreePartition_roots (A : RootedForest U) :
    treePartitionRoots (forest_asTreePartition A).1 (forest_asTreePartition A).2=A.val.2 := by
  ext u
  rw [treePartitionRoots_mem]
  change (∃ t : (forestPartition A.val.1).parts, (forestPartition_root A t).val=u) ↔ u∈A.val.2
  constructor
  · rintro ⟨t,rfl⟩
    exact forestPartition_root_mem A t
  · intro hu
    let P := forestPartition A.val.1
    let t : P.parts := ⟨P.part u,P.part_mem.mpr (mem_univ _)⟩
    refine ⟨t,?_⟩
    have hr : A.val.1.Reachable (forestPartition_root A t).val u := by
      apply (forestPartition_same_part _ _ _).mp
      exact P.part_eq_of_mem t.property (forestPartition_root A t).property
    exact A.property.2.1 _ (forestPartition_root_mem A t) _ hu hr

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def forestTreePartitionEquiv : RootedTreePartition U ≃ RootedForest U :=
  Equiv.ofBijective treePartition_toForest (by
    constructor
    · intro A B h
      have hF : treePartitionGraph A.1 A.2=treePartitionGraph B.1 B.2 :=
        congrArg (fun X : RootedForest U => X.val.1) h
      have hR : treePartitionRoots A.1 A.2=treePartitionRoots B.1 B.2 :=
        congrArg (fun X : RootedForest U => X.val.2) h
      have hP : A.1=B.1 := by
        calc
          _ = forestPartition (treePartitionGraph A.1 A.2) := (treePartitionGraph_partition A.1 A.2).symm
          _ = forestPartition (treePartitionGraph B.1 B.2) := congrArg forestPartition hF
          _ = _ := treePartitionGraph_partition B.1 B.2
      rcases A with ⟨P,D⟩
      rcases B with ⟨Q,E⟩
      change P=Q at hP
      subst Q
      congr 1
      funext t
      apply Prod.ext
      · apply Subtype.ext
        have he := congrArg (fun G : SimpleGraph U => G.induce (t.val : Set U)) hF
        simpa only [treePartitionGraph_induce] using he
      · apply Subtype.ext
        have ha : (D t).2.val∈treePartitionRoots P D := (treePartitionRoots_mem P D _).mpr ⟨t,rfl⟩
        have hb : (E t).2.val∈treePartitionRoots P D := hR.symm ▸
          (treePartitionRoots_mem P E _).mpr ⟨t,rfl⟩
        have hreach : (treePartitionGraph P D).Reachable (D t).2.val (E t).2.val := by
          apply (treePartitionGraph_reachable P D _ _).mpr
          rw [P.part_eq_of_mem t.property (D t).2.property,P.part_eq_of_mem t.property (E t).2.property]
        exact treePartitionRoots_distinct P D _ ha _ hb hreach
    · intro A
      refine ⟨forest_asTreePartition A,?_⟩
      apply Subtype.ext
      exact Prod.ext (forest_asTreePartition_graph A) (forest_asTreePartition_roots A))

end Partitions

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem labelledTree_finite (α : Type) [Finite α] : Finite (LabelledTree α) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedLabelledTree_finite (α : Type) [Finite α] : Finite (RootedLabelledTree α) := by
  letI := labelledTree_finite α
  change Finite (LabelledTree α × α)
  infer_instance

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def labelledTree_relabel {α β : Type} (e : α ≃ β) : LabelledTree α ≃ LabelledTree β where
  toFun G := ⟨G.val.comap e.symm,(SimpleGraph.Iso.comap e.symm G.val).isTree_iff.mpr G.property⟩
  invFun G := ⟨G.val.comap e,(SimpleGraph.Iso.comap e G.val).isTree_iff.mpr G.property⟩
  left_inv G := by
    apply Subtype.ext
    ext a b
    simp
  right_inv G := by
    apply Subtype.ext
    ext a b
    simp

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def rootedLabelledTree_relabel {α β : Type} (e : α ≃ β) : RootedLabelledTree α ≃ RootedLabelledTree β :=
  (labelledTree_relabel e).prodCongr e

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def rootedTreeClass : LabelledClass where
  obj := RootedLabelledTree
  finite := rootedLabelledTree_finite
  relabel := rootedLabelledTree_relabel
  relabel_refl α := by
    intro _
    apply Equiv.ext
    intro a
    apply Prod.ext
    · apply Subtype.ext
      ext u v
      rfl
    · rfl
  relabel_trans e f := by
    apply Equiv.ext
    intro a
    apply Prod.ext
    · apply Subtype.ext
      ext u v
      rfl
    · rfl

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def labelledTreeCount (n : ℕ) : ℕ := Nat.card (LabelledTree (Fin n))

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedTreeClass_zero : rootedTreeClass.count 0=0 := by
  letI : IsEmpty (RootedLabelledTree (Fin 0)) := ⟨fun p => Fin.elim0 p.2⟩
  change Nat.card (RootedLabelledTree (Fin 0))=0
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem labelledTreeCount_zero : labelledTreeCount 0=0 := by
  letI : IsEmpty (LabelledTree (Fin 0)) := ⟨fun t =>
    not_nonempty_iff.mpr (Fin.isEmpty : IsEmpty (Fin 0)) t.property.connected.nonempty⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedTree_count_product (n : ℕ) :
    rootedTreeClass.count n=n*labelledTreeCount n := by
  change Nat.card (LabelledTree (Fin n) × Fin n)=n*Nat.card (LabelledTree (Fin n))
  rw [Nat.card_prod,Nat.card_fin,mul_comm]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def rootedTreePartitionCompositeEquiv (U : Type) [Fintype U] [DecidableEq U] :
    RootedTreePartition U ≃ CompositeStructure rootedTreeClass unitLabelledClass (univ : Finset U) where
  toFun p := ⟨p.1,p.2,PUnit.unit⟩
  invFun p := ⟨p.1,p.2.1⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨P,D,u⟩
    rfl

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def labelledForestCount (n : ℕ) : ℕ := compositeCount rootedTreeClass unitLabelledClass n

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem labelledForestCount_actual (n : ℕ) :
    labelledForestCount n=Nat.card (RootedForest (Fin n)) := by
  classical
  change Nat.card (CompositeStructure rootedTreeClass unitLabelledClass (univ : Finset (Fin n))) = _
  rw [←Nat.card_congr (rootedTreePartitionCompositeEquiv (Fin n)),Nat.card_congr forestTreePartitionEquiv]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem labelledTreeCount_succ (n : ℕ) :
    labelledTreeCount (n+1)=labelledForestCount n := by
  classical
  let r : Fin (n+1) := 0
  letI : Fintype (AwayFromRoot r) := inferInstanceAs (Fintype {x : Fin (n+1) // x≠r})
  letI : DecidableEq (AwayFromRoot r) := Classical.decEq _
  have hcard : Fintype.card (AwayFromRoot r)=n :=
    (Fintype.card_congr (finSuccAboveEquiv r)).symm.trans (Fintype.card_fin n)
  calc
    _ = Nat.card (RootedForest (AwayFromRoot r)) := Nat.card_congr (labelledTree_rootForestEquiv r)
    _ = Nat.card (RootedTreePartition (AwayFromRoot r)) := Nat.card_congr forestTreePartitionEquiv.symm
    _ = Nat.card (CompositeStructure rootedTreeClass unitLabelledClass (univ : Finset (AwayFromRoot r))) :=
      Nat.card_congr (rootedTreePartitionCompositeEquiv _)
    _ = _ := by
      rw [compositeCount_label_invariant _ _ rootedTreeClass_zero,card_univ,hcard,labelledForestCount]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def rootedTreeEGF : PowerSeries ℚ := rootedTreeClass.egf

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedTreeEGF_constant : rootedTreeEGF.constantCoeff = 0 :=
  labelledEGF_const_zero rootedTreeClass rootedTreeClass_zero

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedTreeEGF_equation :
    rootedTreeEGF = PowerSeries.X * ((PowerSeries.exp ℚ).subst rootedTreeEGF) := by
  have h := labelledComposition_egf rootedTreeClass unitLabelledClass rootedTreeClass_zero
  rw [unitLabelled_egf] at h
  change countEGF labelledForestCount=(PowerSeries.exp ℚ).subst rootedTreeEGF at h
  apply PowerSeries.ext
  intro n
  rw [←h]
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,rootedTreeEGF_constant,map_mul,constantCoeff_X,zero_mul]
  | succ n =>
    rw [rootedTreeEGF,LabelledClass.egf,countEGF_coeff,rootedTree_count_product,labelledTreeCount_succ,
      coeff_succ_X_mul,countEGF_coeff,Nat.cast_mul,Nat.factorial_succ,Nat.cast_mul]
    have hf : (n.factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn : ((n+1:ℕ):ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem cayley_rooted_coeff (n : ℕ) (hn : 0<n) :
    coeff n rootedTreeEGF = ((n:ℚ)^(n-1))/(n.factorial:ℚ) := by
  have hPhi : (PowerSeries.exp ℚ).constantCoeff≠0 := by simp
  have h := lagrange_inversion_powers (PowerSeries.exp ℚ) rootedTreeEGF hPhi
    rootedTreeEGF_constant rootedTreeEGF_equation n 1 hn (by decide)
  rw [pow_one,if_pos (by omega),Nat.cast_one,one_div,PowerSeries.exp_pow_eq_rescale_exp,
    PowerSeries.coeff_rescale,PowerSeries.coeff_exp,Algebra.algebraMap_self,RingHom.id_apply] at h
  have hf : ((n-1).factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnn : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : n.factorial = n * (n-1).factorial := by
    conv_lhs => rw [show n=n-1+1 by omega,Nat.factorial_succ]
    rw [show n-1+1=n by omega]
  rw [h,hfac,Nat.cast_mul]
  field_simp

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem cayley_rooted (n : ℕ) (hn : 0<n) : rootedTreeClass.count n=n^(n-1) := by
  have h := cayley_rooted_coeff n hn
  rw [rootedTreeEGF,LabelledClass.egf,countEGF_coeff] at h
  have hf : (n.factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have he : (rootedTreeClass.count n:ℚ)=(n:ℚ)^(n-1) := by
    calc
      _ = (rootedTreeClass.count n:ℚ)/(n.factorial:ℚ)*(n.factorial:ℚ) := (div_mul_cancel₀ _ hf).symm
      _ = (n:ℚ)^(n-1)/(n.factorial:ℚ)*(n.factorial:ℚ) := by rw [h]
      _ = _ := div_mul_cancel₀ _ hf
  exact_mod_cast he

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem cayley_unrooted (n : ℕ) (hn : 2≤n) : labelledTreeCount n=n^(n-2) := by
  have h := cayley_rooted n (by omega)
  rw [rootedTree_count_product,show n-1=n-2+1 by omega,pow_succ,mul_comm (n^(n-2)) n] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem cayley_singleton_rooted : rootedTreeClass.count 1=1 := by rw [cayley_rooted 1 (by decide)]; norm_num

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem cayley_singleton_unrooted : labelledTreeCount 1=1 := by
  have h := cayley_singleton_rooted
  rw [rootedTree_count_product,one_mul] at h
  exact h


/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def unrootedTreeEGF : PowerSeries ℚ := countEGF labelledTreeCount

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem unrootedTreeEGF_constant : unrootedTreeEGF.constantCoeff=0 := by
  rw [←coeff_zero_eq_constantCoeff,unrootedTreeEGF,countEGF_coeff,labelledTreeCount_zero]
  norm_num

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem unrootedTreeEGF_pointing :
    PowerSeries.X*(PowerSeries.derivative ℚ unrootedTreeEGF)=rootedTreeEGF := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul,rootedTreeEGF_constant]
  | succ n =>
    rw [coeff_succ_X_mul,PowerSeries.coeff_derivative,unrootedTreeEGF,countEGF_coeff,
      rootedTreeEGF,LabelledClass.egf,countEGF_coeff,rootedTree_count_product,Nat.cast_mul]
    push_cast
    ring

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedTreeEGF_derivative :
    PowerSeries.derivative ℚ rootedTreeEGF=
      (PowerSeries.exp ℚ).subst rootedTreeEGF +
        rootedTreeEGF * PowerSeries.derivative ℚ rootedTreeEGF := by
  have h := congrArg (PowerSeries.derivative ℚ) rootedTreeEGF_equation
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_X,mul_one,
    PowerSeries.derivative_subst ℚ (HasSubst.of_constantCoeff_zero' rootedTreeEGF_constant),
    PowerSeries.derivative_exp,←mul_assoc,←rootedTreeEGF_equation] at h
  exact h.trans (by ring)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedTreeEGF_derivative_pointed :
    PowerSeries.X*((1-rootedTreeEGF)*PowerSeries.derivative ℚ rootedTreeEGF)=rootedTreeEGF := by
  have h := rootedTreeEGF_derivative
  have he : (1-rootedTreeEGF)*PowerSeries.derivative ℚ rootedTreeEGF =
      (PowerSeries.exp ℚ).subst rootedTreeEGF := by
    rw [sub_mul,one_mul,sub_eq_iff_eq_add]
    exact h
  rw [he,←rootedTreeEGF_equation]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem unrootedTreeEGF_identity :
    unrootedTreeEGF=rootedTreeEGF-C (1/2:ℚ)*rootedTreeEGF^2 := by
  have h : PowerSeries.derivative ℚ (rootedTreeEGF-C (1/2:ℚ)*rootedTreeEGF^2)=
      (1-rootedTreeEGF)*PowerSeries.derivative ℚ rootedTreeEGF := by
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_C,
      mul_zero,add_zero,PowerSeries.derivative_pow]
    norm_num [←map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ)]
    rw [show (2:PowerSeries ℚ)=C 2 from (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2).symm]
    rw [mul_assoc (C 2),←mul_assoc (C (1/2:ℚ)) (C 2),←map_mul]
    norm_num
    ring
  apply PowerSeries.derivative.ext
  · apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R:=ℚ))
    rw [unrootedTreeEGF_pointing,h,rootedTreeEGF_derivative_pointed]
  · rw [unrootedTreeEGF_constant,map_sub,map_mul,map_pow,rootedTreeEGF_constant]
    simp

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def rootedForest_componentEquiv {U : Type} (A : RootedForest U) :
    ↥A.val.2 ≃ A.val.1.ConnectedComponent :=
  Equiv.ofBijective (fun u => A.val.1.connectedComponentMk u.val) (by
    constructor
    · intro a b h
      exact Subtype.ext (A.property.2.1 _ a.property _ b.property (ConnectedComponent.exact h))
    · intro C
      obtain ⟨u,hu,hC⟩ := A.property.2.2 C
      exact ⟨⟨u,hu⟩,hC⟩)

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedForest_components_card {U : Type} (A : RootedForest U) :
    Nat.card A.val.1.ConnectedComponent=A.val.2.card := by
  rw [←Nat.card_congr (rootedForest_componentEquiv A),Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartitionRoots_card {U : Type} [Fintype U] [DecidableEq U]
    (P : Finpartition (univ : Finset U)) (D : (t : P.parts) → RootedLabelledTree ↥t.val) :
    (treePartitionRoots P D).card=P.parts.card := by
  rw [treePartitionRoots,Finset.card_image_of_injective,card_univ,Fintype.card_coe]
  intro t s h
  apply part_unique P (D t).2.property
  simpa only [h] using (D s).2.property

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem treePartition_toForest_components_card {U : Type} [Fintype U] [DecidableEq U]
    (Q : RootedTreePartition U) :
    Nat.card (treePartition_toForest Q).val.1.ConnectedComponent=Q.1.parts.card := by
  rw [rootedForest_components_card]
  exact treePartitionRoots_card _ _

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def RootedForestWithK (U : Type) (k : ℕ) :=
  {A : RootedForest U // Nat.card A.val.1.ConnectedComponent=k}

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
def unorderedTreePartition_equiv {U : Type} [Fintype U] [DecidableEq U] (k : ℕ) :
    UnorderedDecorated rootedTreeClass (univ : Finset U) k ≃
      {Q : RootedTreePartition U // Q.1.parts.card=k} where
  toFun p := ⟨⟨p.1.val,p.2⟩,p.1.property⟩
  invFun Q := ⟨⟨Q.val.1,Q.property⟩,Q.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
noncomputable def rootedForestWithK_equiv {U : Type} [Fintype U] [DecidableEq U] (k : ℕ) :
    UnorderedDecorated rootedTreeClass (univ : Finset U) k ≃ RootedForestWithK U k :=
  (unorderedTreePartition_equiv k).trans (Equiv.subtypeEquiv forestTreePartitionEquiv
    (fun Q => by change Q.1.parts.card=k ↔ Nat.card (treePartition_toForest Q).val.1.ConnectedComponent=k
                 rw [treePartition_toForest_components_card]))

/-- Math Workspace anchor: h-d9ecba905ae50e5d -/
theorem rootedForestWithK_egf (k : ℕ) :
    countEGF (fun n => Nat.card (RootedForestWithK (Fin n) k)) =
      rootedTreeEGF^k * C ((k.factorial:ℚ)⁻¹) := by
  have h := unorderedBlock_egf rootedTreeClass rootedTreeClass_zero k
  convert h using 1
  · apply congrArg countEGF
    funext n
    classical
    exact (Nat.card_congr (rootedForestWithK_equiv (U:=Fin n) k)).symm

end MathLibrary.AnalyticCombinatorics
