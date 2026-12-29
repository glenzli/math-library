import MathLibrary.AnalyticCombinatorics.LabelledTreesRoot

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

/-- Delete just the actual edges of the chosen walk. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
def pathEdgeDelete {a b : V} (p : G.Walk a b) : SimpleGraph V :=
  G.deleteEdges {e | e ∈ p.edges}

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem pathEdgeDelete_le {a b : V} (p : G.Walk a b) : pathEdgeDelete p ≤ G :=
  G.deleteEdges_le _

/-- Between any two vertices of an actual simple path, there is a path
whose edges are all on the original path (possibly reversed). 
Math Workspace anchor: h-54a87e08a3aa4290
-/
theorem path_between_members {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (u v : V) (hu : u∈p.support) (hv : v∈p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.edges ⊆ p.edges := by
  induction p with
  | nil =>
    simp only [Walk.support_nil,List.mem_singleton] at hu hv
    subst u; subst v
    exact ⟨.nil,by simp,by simp⟩
  | @cons a c b h p ih =>
    have hq := (Walk.cons_isPath_iff h p).mp hp
    by_cases hua : u=a
    · subst u
      exact ⟨(Walk.cons h p).takeUntil v hv,hp.takeUntil _,
        (Walk.cons h p).edges_takeUntil_subset hv⟩
    by_cases hva : v=a
    · subst v
      let q := (Walk.cons h p).takeUntil u hu
      refine ⟨q.reverse,(hp.takeUntil _).reverse,?_⟩
      rw [Walk.edges_reverse]
      intro e he
      exact (Walk.cons h p).edges_takeUntil_subset hu (List.mem_reverse.mp he)
    have hu' : u∈p.support := by simpa [hua] using hu
    have hv' : v∈p.support := by simpa [hva] using hv
    obtain ⟨q,hq',hs⟩ := ih hq.1 hu' hv'
    exact ⟨q,hq',fun e he => List.mem_cons_of_mem _ (hs he)⟩

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem pathEdgeDelete_distinct {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hG : G.IsAcyclic) {u v : V} (hu : u∈p.support) (hv : v∈p.support)
    (hr : (pathEdgeDelete p).Reachable u v) : u=v := by
  by_contra hne
  obtain ⟨q,hq,hs⟩ := path_between_members p hp u v hu hv
  have hn : q.edges≠[] := fun h => hne (Walk.edges_eq_nil.mp h).eq
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
  apply hr.elim_path
  intro w
  let w' := w.val.mapLe (pathEdgeDelete_le p)
  have hw' : w'.IsPath := w.property.mapLe _
  have hqq : q=w' := congrArg Subtype.val (hG.path_unique ⟨q,hq⟩ ⟨w',hw'⟩)
  have hwe : e∈w.val.edges := by rw [hqq,Walk.edges_mapLe_eq_edges] at he; exact he
  have hdel := w.val.edges_subset_edgeSet hwe
  rw [pathEdgeDelete,SimpleGraph.edgeSet_deleteEdges] at hdel
  exact hdel.2 (hs he)

/-- Every original vertex connects, after deletion, to some path vertex:
follow a walk toward the initial endpoint; the first deleted edge has a
path vertex as its starting endpoint, so no deleted edge need be traversed. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
theorem pathEdgeDelete_reach_support {a b x : V} (p : G.Walk a b)
    (q : G.Walk x a) : ∃ u∈p.support, (pathEdgeDelete p).Reachable x u := by
  induction q with
  | nil => exact ⟨_,p.start_mem_support,Reachable.rfl⟩
  | @cons x y a h q ih =>
    by_cases he : s(x,y)∈p.edges
    · exact ⟨x,p.fst_mem_support_of_mem_edges he,Reachable.rfl⟩
    · obtain ⟨u,hu,hr⟩ := ih p
      have hxy : (pathEdgeDelete p).Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨h,he⟩
      exact ⟨u,hu,hxy.reachable.trans hr⟩

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem pathEdgeDelete_cover {a b : V} (p : G.Walk a b) (hG : G.Connected)
    (C : (pathEdgeDelete p).ConnectedComponent) : ∃ u∈p.support, u∈C.supp := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  obtain ⟨u,hu,hr⟩ := pathEdgeDelete_reach_support p (hG x a).some
  refine ⟨u,hu,?_⟩
  rw [ConnectedComponent.mem_supp_iff] at hx ⊢
  exact (ConnectedComponent.sound hr.symm).trans hx

/-- Real unordered rooted forest obtained by deleting the actual path,
with its true path vertices as exactly the chosen roots. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
noncomputable def pathCutForest {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hG : G.IsTree) : RootedForest V :=
  ⟨⟨pathEdgeDelete p,p.support.toFinset⟩,hG.isAcyclic.anti (pathEdgeDelete_le p),
    (fun u hu v hv hr => pathEdgeDelete_distinct p hp hG.isAcyclic
      (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hr),
    (fun C => by
      obtain ⟨u,hu,hC⟩ := pathEdgeDelete_cover p hG.connected C
      exact ⟨u,List.mem_toFinset.mpr hu,hC⟩)⟩

/-- An actual forest with one root per component, and a nonempty linear
order of these distinct roots. Each listed root represents its one
genuine rooted tree component, so this is an ordered rooted-tree sequence. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
def RootedTreeSequence (V : Type) :=
  Σ A : RootedForest V, {l : List V // l≠[] ∧ l.Nodup ∧ l.toFinset=A.val.2}

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
def DoublyPointedTree (V : Type) := RootedLabelledTree V × V

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
noncomputable def uniqueTreePath (t : DoublyPointedTree V) :
    t.1.1.val.Walk t.1.2 t.2 :=
  (t.1.1.property.existsUnique_path t.1.2 t.2).exists.choose

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem uniqueTreePath_isPath (t : DoublyPointedTree V) :
    (uniqueTreePath t).IsPath :=
  (t.1.1.property.existsUnique_path t.1.2 t.2).exists.choose_spec

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
noncomputable def cutTreeSequence (t : DoublyPointedTree V) : RootedTreeSequence V :=
  ⟨pathCutForest (uniqueTreePath t) (uniqueTreePath_isPath t) t.1.1.property,
    ⟨(uniqueTreePath t).support, (uniqueTreePath t).support_ne_nil,
      (uniqueTreePath_isPath t).support_nodup,rfl⟩⟩

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem cutTreeSequence_same_point {t : RootedLabelledTree V} :
    (cutTreeSequence (t,t.2)).2.val=[t.2] := by
  have h : uniqueTreePath (t,t.2)=(Walk.nil : t.1.val.Walk t.2 t.2) :=
    congrArg Subtype.val (t.1.property.isAcyclic.path_unique
      ⟨_,uniqueTreePath_isPath _⟩ ⟨_,Walk.IsPath.nil⟩)
  change (uniqueTreePath (t,t.2)).support=[t.2]
  rw [h,Walk.support_nil]

/-- Edges joining adjacent roots, in their specified order. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
def chainEdges (l : List V) : List (Sym2 V) :=
  List.zipWith (s(·, ·)) l l.tail

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
def chainJoin (F : SimpleGraph V) (l : List V) : SimpleGraph V :=
  F ⊔ fromEdgeSet {e | e∈chainEdges l}

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainEdges_cons (a b : V) (l : List V) :
    chainEdges (a::b::l)=s(a,b)::chainEdges (b::l) := rfl

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainJoin_single (F : SimpleGraph V) (a : V) : chainJoin F [a]=F := by
  simp [chainJoin,chainEdges]

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainJoin_cons (F : SimpleGraph V) (a b : V) (l : List V) :
    chainJoin F (a::b::l)=chainJoin F (b::l)⊔fromEdgeSet {s(a,b)} := by
  rw [chainJoin,chainJoin,chainEdges_cons]
  have he : {e : Sym2 V | e∈s(a,b)::chainEdges (b::l)}=
      {e : Sym2 V | e∈chainEdges (b::l)} ∪ {s(a,b)} := by
    ext e
    simp
  rw [he,fromEdgeSet_union,←sup_assoc]

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainEdges_endpoints (l : List V) {u v : V} (h : s(u,v)∈chainEdges l) :
    u∈l ∧ v∈l := by
  induction l with
  | nil => simp [chainEdges] at h
  | cons a l ih =>
    cases l with
    | nil => simp [chainEdges] at h
    | cons b l =>
      rw [chainEdges_cons,List.mem_cons] at h
      rcases h with h|h
      · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainEdges_ne {l : List V} (hl : l.Nodup) {u v : V}
    (h : s(u,v)∈chainEdges l) : u≠v := by
  induction l with
  | nil => simp [chainEdges] at h
  | cons a l ih =>
    cases l with
    | nil => simp [chainEdges] at h
    | cons b l =>
      rw [chainEdges_cons,List.mem_cons] at h
      have hn := List.nodup_cons.mp hl
      rcases h with h|h
      · have hab : a≠b := fun he => hn.1 (he ▸ List.mem_cons_self)
        rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hab
        · exact hab.symm
      · exact ih hn.2 h

/-- Connecting adjacent roots in the tail cannot leave or enter the
original component of an earlier root absent from all tail components. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
theorem chainJoin_unreachable (F : SimpleGraph V) (l : List V) (x y : V)
    (hx : ∀ a∈l, ¬F.Reachable x a) (hy : y∈l) :
    ¬(chainJoin F l).Reachable x y := by
  let P : V → Prop := F.Reachable x
  have hap : ∀ a b, (chainJoin F l).Adj a b → (P a ↔ P b) := by
    intro a b h
    rw [chainJoin,SimpleGraph.sup_adj,fromEdgeSet_adj] at h
    rcases h with h|⟨h,_⟩
    · exact ⟨fun h' => h'.trans h.reachable,fun h' => h'.trans h.symm.reachable⟩
    · obtain ⟨ha,hb⟩ := chainEdges_endpoints l h
      exact iff_of_false (hx a ha) (hx b hb)
  have hw : ∀ a b (p : (chainJoin F l).Walk a b), P a ↔ P b := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h p ih => exact (hap _ _ h).trans ih
  intro hr
  exact hx y hy ((hw _ _ hr.some).mp Reachable.rfl)

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainJoin_acyclic (F : SimpleGraph V) (hF : F.IsAcyclic)
    (l : List V) (hn : l.Nodup)
    (hd : ∀ a∈l, ∀ b∈l, F.Reachable a b → a=b) :
    (chainJoin F l).IsAcyclic := by
  induction l with
  | nil => simpa [chainJoin,chainEdges] using hF
  | cons a l ih =>
    cases l with
    | nil => rw [chainJoin_single]; exact hF
    | cons b l =>
      have hnn := List.nodup_cons.mp hn
      have htail := ih hnn.2 (fun u hu v hv hr =>
        hd u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) hr)
      rw [chainJoin_cons]
      apply htail.isAcyclic_sup_fromEdgeSet_of_not_reachable
      apply chainJoin_unreachable
      · intro u hu hr
        have he := hd a (by simp) u (List.mem_cons_of_mem _ hu) hr
        exact hnn.1 (he ▸ hu)
      · simp

/-- The actual added edges carry a walk whose support is the input order. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
theorem chainJoin_walk (F : SimpleGraph V) (l : List V) (hl : l≠[]) (hn : l.Nodup) :
    ∃ a b : V, ∃ p : (chainJoin F l).Walk a b, p.support=l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => exact ⟨a,a,.nil,rfl⟩
    | cons b l =>
      have hn' := List.nodup_cons.mp hn
      obtain ⟨u,v,p,hp⟩ := ih (by simp) hn'.2
      have hu : u=b := by
        have hh := congrArg List.head? hp
        rw [Walk.support_eq_cons p,List.head?_cons,List.head?_cons,Option.some.injEq] at hh
        exact hh
      subst u
      have hle : chainJoin F (b::l)≤chainJoin F (a::b::l) := by rw [chainJoin_cons]; exact le_sup_left
      have hab : (chainJoin F (a::b::l)).Adj a b := by
        rw [chainJoin,SimpleGraph.sup_adj,fromEdgeSet_adj]
        have he : s(a,b)∈chainEdges (a::b::l) := by simp [chainEdges_cons]
        exact Or.inr ⟨he,chainEdges_ne hn he⟩
      exact ⟨a,v,.cons hab (p.mapLe hle),by rw [Walk.support_cons,Walk.support_mapLe_eq_support,hp]⟩

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainJoin_connected (A : RootedForest V) (l : List V) (hl : l≠[]) (hn : l.Nodup)
    (hroots : l.toFinset=A.val.2) : (chainJoin A.val.1 l).Connected := by
  obtain ⟨a,b,p,hp⟩ := chainJoin_walk A.val.1 l hl hn
  letI : Nonempty V := ⟨a⟩
  have hto (x : V) : (chainJoin A.val.1 l).Reachable a x := by
    obtain ⟨r,hr,hC⟩ := A.property.2.2 (A.val.1.connectedComponentMk x)
    have hr' : r∈p.support := by rw [hp]; exact List.mem_toFinset.mp (hroots ▸ hr)
    have hx : A.val.1.Reachable r x :=
      (A.val.1.connectedComponentMk x).reachable_of_mem_supp hC rfl
    exact (p.takeUntil r hr').reachable.trans (hx.mono le_sup_left)
  exact Connected.mk (fun x y => (hto x).symm.trans (hto y))

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainJoin_isTree (S : RootedTreeSequence V) :
    (chainJoin S.1.val.1 S.2.val).IsTree := by
  refine ⟨chainJoin_connected S.1 S.2.val S.2.property.1 S.2.property.2.1 S.2.property.2.2,
    chainJoin_acyclic S.1.val.1 S.1.property.1 S.2.val S.2.property.2.1 ?_⟩
  intro a ha b hb hr
  exact S.1.property.2.1 a (S.2.property.2.2 ▸ List.mem_toFinset.mpr ha)
    b (S.2.property.2.2 ▸ List.mem_toFinset.mpr hb) hr

/-- The path in the rebuilt tree runs exactly through the ordered roots. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
noncomputable def joinTreeSequence (S : RootedTreeSequence V) : DoublyPointedTree V :=
  ⟨⟨⟨chainJoin S.1.val.1 S.2.val,chainJoin_isTree S⟩,
       S.2.val.head S.2.property.1⟩,S.2.val.getLast S.2.property.1⟩

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem joinTreeSequence_support (S : RootedTreeSequence V) :
    (uniqueTreePath (joinTreeSequence S)).support=S.2.val := by
  obtain ⟨a,b,p,hp⟩ := chainJoin_walk S.1.val.1 S.2.val S.2.property.1 S.2.property.2.1
  have ha : a=S.2.val.head S.2.property.1 := by
    have hh := congrArg List.head? hp
    rw [List.head?_eq_some_head p.support_ne_nil,List.head?_eq_some_head S.2.property.1,Walk.head_support,Option.some.injEq] at hh
    exact hh
  have hb : b=S.2.val.getLast S.2.property.1 := by
    simpa using (show p.support.getLast p.support_ne_nil = S.2.val.getLast S.2.property.1 by
      exact List.getLast_congr p.support_ne_nil S.2.property.1 hp)
  let q := p.copy ha hb
  have hq : q.support=S.2.val := by simp [q,hp]
  have hpath : q.IsPath := (Walk.isPath_def _).mpr (hq.symm ▸ S.2.property.2.1)
  have he : uniqueTreePath (joinTreeSequence S)=q :=
    congrArg Subtype.val ((chainJoin_isTree S).isAcyclic.path_unique
      ⟨_,uniqueTreePath_isPath _⟩ ⟨q,hpath⟩)
  rw [he]
  exact hq

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem chainJoin_delete (S : RootedTreeSequence V) :
    (chainJoin S.1.val.1 S.2.val).deleteEdges {e | e∈chainEdges S.2.val}=S.1.val.1 := by
  ext a b
  rw [SimpleGraph.deleteEdges_adj,chainJoin,SimpleGraph.sup_adj,fromEdgeSet_adj]
  constructor
  · rintro ⟨h,hn⟩
    exact h.resolve_right (fun he => hn he.1)
  · intro h
    refine ⟨Or.inl h,fun he => ?_⟩
    have hs := chainEdges_endpoints S.2.val he
    have heq := S.1.property.2.1 a (S.2.property.2.2 ▸ List.mem_toFinset.mpr hs.1)
      b (S.2.property.2.2 ▸ List.mem_toFinset.mpr hs.2) h.reachable
    exact h.ne heq

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem cutJoinTreeSequence (S : RootedTreeSequence V) :
    cutTreeSequence (joinTreeSequence S)=S := by
  have hs := joinTreeSequence_support S
  have he : (uniqueTreePath (joinTreeSequence S)).edges=chainEdges S.2.val := by
    rw [Walk.edges_eq_zipWith_support,hs,chainEdges]
  have hgraph : (pathCutForest (uniqueTreePath (joinTreeSequence S))
    (uniqueTreePath_isPath _) (joinTreeSequence S).1.1.property).val.1=S.1.val.1 := by
    change (chainJoin S.1.val.1 S.2.val).deleteEdges
      {e | e∈(uniqueTreePath (joinTreeSequence S)).edges}=_
    rw [he,chainJoin_delete]
  have hroot : (pathCutForest (uniqueTreePath (joinTreeSequence S))
    (uniqueTreePath_isPath _) (joinTreeSequence S).1.1.property).val.2=S.1.val.2 := by
    change (uniqueTreePath (joinTreeSequence S)).support.toFinset=S.1.val.2
    rw [hs,S.2.property.2.2]
  have hforest : (cutTreeSequence (joinTreeSequence S)).1=S.1 :=
    Subtype.ext (Prod.ext hgraph hroot)
  refine Sigma.ext hforest ?_
  apply (Subtype.heq_iff_coe_eq (fun l => ?_)).mpr hs
  rw [hforest]

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem joinCutTreeSequence (t : DoublyPointedTree V) :
    joinTreeSequence (cutTreeSequence t)=t := by
  have hgraph : (chainJoin (pathEdgeDelete (uniqueTreePath t)) (uniqueTreePath t).support)=t.1.1.val := by
    ext a b
    rw [chainJoin,pathEdgeDelete,SimpleGraph.sup_adj,SimpleGraph.deleteEdges_adj,fromEdgeSet_adj,
      chainEdges,←Walk.edges_eq_zipWith_support]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact h
      · exact (uniqueTreePath t).adj_of_mem_edges h
    · intro h
      by_cases he : s(a,b)∈(uniqueTreePath t).edges
      · exact Or.inr ⟨he,h.ne⟩
      · exact Or.inl ⟨h,he⟩
  apply Prod.ext
  · apply Prod.ext
    · exact Subtype.ext hgraph
    · exact (uniqueTreePath t).head_support
  · exact (uniqueTreePath t).getLast_support

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
noncomputable def treePathSequenceEquiv (V : Type) :
    DoublyPointedTree V ≃ RootedTreeSequence V where
  toFun := cutTreeSequence
  invFun := joinTreeSequence
  left_inv := joinCutTreeSequence
  right_inv := cutJoinTreeSequence


/-- The specified linear order is an actual bijective enumeration of
the true root set. Composing with rootedForest_componentEquiv gives
exactly the ordering of actual connected rooted-tree components. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
noncomputable def rootListEquiv (A : RootedForest V) (k : ℕ) :
    (Fin k ≃ ↥A.val.2) ≃ {l : List V // l.length=k ∧ l.Nodup ∧ l.toFinset=A.val.2} :=
  Equiv.ofBijective (fun e => ⟨List.ofFn (fun i => (e i).val),
    List.length_ofFn,
    List.nodup_ofFn.mpr (Subtype.val_injective.comp e.injective),
    by
      ext x
      simp only [List.mem_toFinset,List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        exact (e i).property
      · intro hx
        exact ⟨e.symm ⟨x,hx⟩,by simp⟩⟩) (by
    constructor
    · intro e f h
      have ht := List.ofFn_injective (congrArg Subtype.val h)
      exact Equiv.ext (fun i => Subtype.ext (congrFun ht i))
    · intro q
      let f : Fin k → ↥A.val.2 := fun i =>
        ⟨q.val.get (Fin.cast q.property.1.symm i),
          (congrArg (fun t : Finset V => q.val.get (Fin.cast q.property.1.symm i)∈t) q.property.2.2).mp
            (List.mem_toFinset.mpr (List.get_mem _ _))⟩
      have hf : Function.Bijective f := by
        constructor
        · intro i j h
          exact Fin.cast_injective _ (q.property.2.1.injective_get (congrArg Subtype.val h))
        · intro x
          have hx : x.val∈q.val := List.mem_toFinset.mp (q.property.2.2.symm ▸ x.property)
          obtain ⟨i,hi⟩ := List.get_of_mem hx
          exact ⟨Fin.cast q.property.1 i,Subtype.ext (by simpa [f] using hi)⟩
      let e := Equiv.ofBijective f hf
      refine ⟨e,Subtype.ext ?_⟩
      change List.ofFn (fun i => (f i).val)=q.val
      rw [←List.ofFn_get q.val]
      exact (List.ofFn_congr q.property.1 q.val.get).symm)

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
def RootedTreeSequenceLength (V : Type) (k : ℕ) :=
  {S : RootedTreeSequence V // S.2.val.length=k}

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootList_length_components (S : RootedTreeSequence V) :
    S.2.val.length=Nat.card S.1.val.1.ConnectedComponent := by
  rw [rootedForest_components_card]
  exact (List.toFinset_card_of_nodup S.2.property.2.1).symm.trans (congrArg Finset.card S.2.property.2.2)

/-- For every positive k, the actual sequence of k components is precisely an
actual forest with k components plus an actual numbering of its roots. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
noncomputable def sequenceLengthEquiv (k : ℕ) (hk : 0<k) :
    (Σ A : RootedForestWithK V k, Fin k ≃ ↥A.val.val.2) ≃ RootedTreeSequenceLength V k :=
  Equiv.ofBijective (fun p => by
    let q := rootListEquiv p.1.val k p.2
    have hn : q.val≠[] := fun h => by
      have he := q.property.1
      rw [h,List.length_nil] at he
      omega
    exact ⟨⟨p.1.val,⟨q.val,hn,q.property.2⟩⟩,q.property.1⟩) (by
      constructor
      · intro p q h
        have hA : p.1=q.1 := Subtype.ext (congrArg (fun s : RootedTreeSequenceLength V k => s.val.1) h)
        rcases p with ⟨A,e⟩
        rcases q with ⟨B,f⟩
        change A=B at hA
        subst B
        have hl := congrArg (fun s : RootedTreeSequenceLength V k => s.val.2.val) h
        have hq : rootListEquiv A.val k e=rootListEquiv A.val k f := Subtype.ext hl
        exact congrArg (Sigma.mk A) ((rootListEquiv A.val k).injective hq)
      · intro S
        let A : RootedForestWithK V k := ⟨S.val.1,(rootList_length_components S.val).symm.trans S.property⟩
        let l : {l : List V // l.length=k ∧ l.Nodup ∧ l.toFinset=A.val.val.2} :=
          ⟨S.val.2.val,S.property,S.val.2.property.2⟩
        let e := (rootListEquiv A.val k).symm l
        refine ⟨⟨A,e⟩,Subtype.ext ?_⟩
        refine Sigma.ext rfl ?_
        apply heq_of_eq
        apply Subtype.ext
        change (rootListEquiv A.val k e).val=l.val
        exact congrArg (fun z : {l : List V // l.length=k ∧ l.Nodup ∧ l.toFinset=A.val.val.2} => z.val)
          ((rootListEquiv A.val k).apply_symm_apply l))

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootedTreeSequenceLength_card (n k : ℕ) (hk : 0<k) :
    Nat.card (RootedTreeSequenceLength (Fin n) k)=orderedBlockCount rootedTreeClass k n := by
  classical
  letI : Finite (UnorderedDecorated rootedTreeClass (univ : Finset (Fin n)) k) :=
    unorderedDecorated_finite _ _ _
  letI : Finite (RootedForestWithK (Fin n) k) :=
    Finite.of_equiv _ (rootedForestWithK_equiv (U:=Fin n) k)
  letI : Fintype (RootedForestWithK (Fin n) k) := Fintype.ofFinite _
  rw [←Nat.card_congr (sequenceLengthEquiv (V:=Fin n) k hk),
    Nat.card_eq_fintype_card,Fintype.card_sigma,ordered_unordered_count]
  have he (A : RootedForestWithK (Fin n) k) : Fintype.card ↥A.val.val.2=k := by
    rw [Fintype.card_coe,←rootedForest_components_card A.val,A.property]
  have hc (A : RootedForestWithK (Fin n) k) :
      Fintype.card (Fin k ≃ ↥A.val.val.2)=k.factorial := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (he A)).symm,Fintype.card_fin]
  simp only [hc,sum_const,nsmul_eq_mul,card_univ]
  rw [←Nat.card_eq_fintype_card,←Nat.card_congr (rootedForestWithK_equiv (U:=Fin n) k),mul_comm]
  rfl

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootList_length_pos_le (n : ℕ) (S : RootedTreeSequence (Fin n)) :
    0<S.2.val.length ∧ S.2.val.length≤n := by
  constructor
  · exact List.length_pos_iff.mpr S.2.property.1
  · rw [←List.toFinset_card_of_nodup S.2.property.2.1]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
noncomputable def sequenceLayersEquiv (n : ℕ) :
    RootedTreeSequence (Fin n) ≃
      (Σ j : Fin n, RootedTreeSequenceLength (Fin n) (j.val+1)) where
  toFun s := ⟨⟨s.2.val.length-1,by have h := rootList_length_pos_le n s; omega⟩,
    ⟨s,by change s.2.val.length=s.2.val.length-1+1; have h := rootList_length_pos_le n s; omega⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨j,S⟩
    refine Sigma.ext (Fin.ext (by simp [S.property])) ?_
    apply (Subtype.heq_iff_coe_eq (fun s => ?_)).mpr
    · rfl
    · change s.2.val.length=S.val.2.val.length-1+1 ↔ s.2.val.length=j.val+1
      simp [S.property]

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
noncomputable def rootedTreeSequenceCount (n : ℕ) : ℕ := Nat.card (RootedTreeSequence (Fin n))

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootedTreeSequence_count_by_length (n : ℕ) :
    rootedTreeSequenceCount n=∑ j∈range n,orderedBlockCount rootedTreeClass (j+1) n := by
  classical
  letI : Finite (LabelledTree (Fin n)) := labelledTree_finite _
  letI : Finite (DoublyPointedTree (Fin n)) := by
    unfold DoublyPointedTree RootedLabelledTree
    infer_instance
  letI : Finite (RootedTreeSequence (Fin n)) :=
    Finite.of_equiv _ (treePathSequenceEquiv (Fin n))
  letI (j : Fin n) : Finite (RootedTreeSequenceLength (Fin n) (j.val+1)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI (j : Fin n) : Fintype (RootedTreeSequenceLength (Fin n) (j.val+1)) := Fintype.ofFinite _
  rw [rootedTreeSequenceCount,Nat.card_congr (sequenceLayersEquiv n),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [←Nat.card_eq_fintype_card,rootedTreeSequenceLength_card n _ (Nat.succ_pos _)]
  exact Fin.sum_univ_eq_sum_range (fun j => orderedBlockCount rootedTreeClass (j+1) n) n

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootedTreeSequence_count_pointed (n : ℕ) :
    rootedTreeSequenceCount n=n*rootedTreeClass.count n := by
  rw [rootedTreeSequenceCount,←Nat.card_congr (treePathSequenceEquiv (Fin n))]
  change Nat.card (RootedLabelledTree (Fin n) × Fin n)=n*Nat.card (RootedLabelledTree (Fin n))
  rw [Nat.card_prod,Nat.card_fin,mul_comm]

/-- Genuine EGF of the actual nonempty sequences equals the pointing
operator, by the actual path-cut bijection. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
theorem rootedTreeSequence_egf_pointed :
    countEGF rootedTreeSequenceCount=PowerSeries.X*PowerSeries.derivative ℚ rootedTreeEGF := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [countEGF_coeff,rootedTreeSequence_count_pointed,zero_mul,coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X]
    simp
  | succ n =>
    rw [countEGF_coeff,rootedTreeSequence_count_pointed,coeff_succ_X_mul,PowerSeries.coeff_derivative,
      rootedTreeEGF,LabelledClass.egf,countEGF_coeff,Nat.cast_mul]
    push_cast
    ring

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootedTreeSequence_egf_geometric :
    1+countEGF rootedTreeSequenceCount=geometricOuter.subst rootedTreeEGF := by
  have hs : PowerSeries.HasSubst rootedTreeEGF :=
    PowerSeries.HasSubst.of_constantCoeff_zero rootedTreeEGF_constant
  apply PowerSeries.ext
  intro n
  rw [map_add,countEGF_coeff,rootedTreeSequence_count_by_length,PowerSeries.coeff_subst' hs]
  simp only [geometricOuter,PowerSeries.coeff_mk,one_smul]
  rw [finsum_eq_sum_of_support_subset (s:=range (n+1)) _ (by
    intro k hk
    simp only [Finset.mem_coe,Finset.mem_range]
    by_contra hn
    exact hk (egf_pow_coeff_zero rootedTreeClass rootedTreeClass_zero (by omega)))]
  rw [Finset.sum_range_succ',pow_zero]
  rw [Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [←div_eq_mul_inv,←countEGF_coeff,orderedBlock_egf rootedTreeClass rootedTreeClass_zero]
  rfl

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootedTree_geometric_inverse :
    geometricOuter.subst rootedTreeEGF=(1-rootedTreeEGF)⁻¹ := by
  have hs : PowerSeries.HasSubst rootedTreeEGF :=
    PowerSeries.HasSubst.of_constantCoeff_zero rootedTreeEGF_constant
  let S : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.substAlgHom hs
  have h := congrArg S geometricOuter_inv_identity
  simp only [map_mul,map_sub,map_one] at h
  rw [show S PowerSeries.X=rootedTreeEGF from PowerSeries.substAlgHom_X hs] at h
  have hn : (1-rootedTreeEGF).constantCoeff≠0 := by simp [rootedTreeEGF_constant]
  calc
    _ = (geometricOuter.subst rootedTreeEGF)*((1-rootedTreeEGF)*(1-rootedTreeEGF)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ hn,mul_one]
    _ = (1-rootedTreeEGF)⁻¹ := by
      rw [←mul_assoc]
      have hh : S geometricOuter=geometricOuter.subst rootedTreeEGF := by
        dsimp only [S]; rw [PowerSeries.coe_substAlgHom]
      rw [←hh,h,one_mul]

/-- The algebraic identity, directly from the differentiated tree equation,
independently of the combinatorial bijection. 
Math Workspace anchor: h-54a87e08a3aa4290
-/
theorem rootedTree_inverse_pointed :
    (1-rootedTreeEGF)⁻¹=1+PowerSeries.X*PowerSeries.derivative ℚ rootedTreeEGF := by
  have hn : (1-rootedTreeEGF).constantCoeff≠0 := by simp [rootedTreeEGF_constant]
  have hne : 1-rootedTreeEGF≠0 := fun h => hn (by rw [h,map_zero])
  apply mul_left_cancel₀ hne
  rw [PowerSeries.mul_inv_cancel _ hn]
  symm
  calc
    _ = (1-rootedTreeEGF)+PowerSeries.X*((1-rootedTreeEGF)*PowerSeries.derivative ℚ rootedTreeEGF) := by ring
    _ = _ := by rw [rootedTreeEGF_derivative_pointed]; ring

/-- Math Workspace anchor: h-54a87e08a3aa4290 -/
theorem rootedTreeSequence_inverse :
    1+countEGF rootedTreeSequenceCount=(1-rootedTreeEGF)⁻¹ := by
  rw [rootedTreeSequence_egf_geometric,rootedTree_geometric_inverse]

end MathLibrary.AnalyticCombinatorics
