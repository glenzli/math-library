import MathLibrary.AnalyticCombinatorics.TreeDistanceExact
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type}

/-- Actual connected simple graph having equally many vertices and edges. Math Workspace anchor: h-d55fda1c1abce41b -/
def UnicyclicGraph (V : Type) :=
  {G : SimpleGraph V // G.Connected ∧ Nat.card G.edgeSet=Nat.card V}

/-- The actual nonbridge edges form a subgraph with the original vertex labels. Math Workspace anchor: h-d55fda1c1abce41b -/
def cycleEdgesGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬G.IsBridge s(a,b)
  symm a b h := ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def cycleLength (G : SimpleGraph V) : ℕ := Nat.card (cycleEdgesGraph G).edgeSet

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def UnicyclicGraphLength (V : Type) (k : ℕ) :=
  {G : UnicyclicGraph V // cycleLength G.val=k}

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem cycleEdgesGraph_mem_iff (G : SimpleGraph V) (e : Sym2 V) :
    e∈(cycleEdgesGraph G).edgeSet ↔
      e∈G.edgeSet ∧ ¬G.IsBridge e := by
  induction e using Sym2.inductionOn with
  | _ a b => rfl

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem cycleEdgesGraph_mem_iff_cycle (G : SimpleGraph V) (e : Sym2 V) :
    e∈(cycleEdgesGraph G).edgeSet ↔ ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ e∈p.edges := by
  rw [cycleEdgesGraph_mem_iff]
  constructor
  · rintro ⟨he,hb⟩
    by_contra hn
    exact hb (isBridge_iff_mem_and_forall_cycle_notMem.mpr ⟨he,fun a p hp hep =>
      hn ⟨a,p,hp,hep⟩⟩)
  · rintro ⟨a,p,hp,he⟩
    exact ⟨p.edges_subset_edgeSet he, fun hb =>
      (isBridge_iff_mem_and_forall_cycle_notMem.mp hb).2 p hp he⟩

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem delete_adj_card [Fintype V] (G : SimpleGraph V) {a b : V} (h : G.Adj a b) :
    Nat.card (G.deleteEdges {s(a,b)}).edgeSet+1=Nat.card G.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←edgeFinset_card,←edgeFinset_card]
  have he : s(a,b)∈G.edgeFinset := mem_edgeFinset.mpr h
  rw [show (G.deleteEdges {s(a,b)}).edgeFinset=G.edgeFinset.erase s(a,b) by
    ext e
    simp [edgeSet_deleteEdges,and_comm],
    card_erase_of_mem he]
  have hp := card_pos.mpr ⟨_,he⟩
  omega

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_delete_isTree [Fintype V] (G : UnicyclicGraph V)
    {a b : V} (h : (cycleEdgesGraph G.val).Adj a b) :
    (G.val.deleteEdges {s(a,b)}).IsTree :=
  isTree_iff_connected_and_card.mpr
    ⟨G.property.1.connected_delete_edge_of_not_isBridge h.2,
      (delete_adj_card G.val h.1).trans G.property.2⟩

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_has_cycle [Finite V] (G : UnicyclicGraph V) :
    ∃ (a : V) (p : G.val.Walk a a), p.IsCycle := by
  have h : ¬G.val.IsAcyclic := by
    intro h
    have he := (isTree_iff_connected_and_card.mp (show G.val.IsTree from ⟨G.property.1,h⟩)).2
    rw [G.property.2] at he
    omega
  rw [SimpleGraph.IsAcyclic] at h
  push Not at h
  exact h

/-- Every actual simple cycle contains every nonbridge edge, because deleting
that edge leaves a tree. Thus the undirected cycle edge set is unique. Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_cycle_edges [Fintype V] (G : UnicyclicGraph V) {a : V}
    (p : G.val.Walk a a) (hp : p.IsCycle) (e : Sym2 V) :
    e∈(cycleEdgesGraph G.val).edgeSet ↔ e∈p.edges := by
  constructor
  · intro he
    induction e using Sym2.inductionOn with
    | _ b c =>
      have hadj : (cycleEdgesGraph G.val).Adj b c := he
      by_contra hn
      have hT := unicyclic_delete_isTree G hadj
      have hdis : ∀ e' ∈ p.edges, e'∉({s(b,c)} : Set (Sym2 V)) := by
        intro e' he' hf
        exact hn (Set.mem_singleton_iff.mp hf ▸ he')
      exact hT.isAcyclic (p.toDeleteEdges {s(b,c)} hdis) (Walk.IsCycle.toDeleteEdges (s:={s(b,c)}) (h:=hp) (hp:=hdis))
  · intro he
    exact (cycleEdgesGraph_mem_iff_cycle G.val e).mpr ⟨a,p,hp,he⟩

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_cycle_length [Fintype V] (G : UnicyclicGraph V) {a : V}
    (p : G.val.Walk a a) (hp : p.IsCycle) : cycleLength G.val=p.length := by
  classical
  have h : (cycleEdgesGraph G.val).edgeFinset=p.edges.toFinset := by
    ext e
    rw [mem_edgeFinset,List.mem_toFinset,unicyclic_cycle_edges G p hp e]
  rw [cycleLength,Nat.card_eq_fintype_card,←edgeFinset_card,h,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges]

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_cycle_min [Fintype V] (G : UnicyclicGraph V) : 3≤cycleLength G.val := by
  obtain ⟨a,p,hp⟩ := unicyclic_has_cycle G
  rw [unicyclic_cycle_length G p hp]
  exact hp.three_le_length

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_cycle_max [Fintype V] (G : UnicyclicGraph V) :
    cycleLength G.val≤Fintype.card V := by
  obtain ⟨a,p,hp⟩ := unicyclic_has_cycle G
  rw [unicyclic_cycle_length G p hp]
  have h : p.tail.support.length≤Fintype.card V := hp.isPath_tail.support_nodup.length_le_card
  rwa [Walk.length_support,Walk.length_tail_add_one hp.not_nil] at h

/-- Open the one marked oriented cycle edge: its endpoints retain their
order. The actual graph is a tree and the original root-to-root path. Math Workspace anchor: h-d55fda1c1abce41b -/
def openCycleDart [Fintype V] (G : UnicyclicGraph V) (d : (cycleEdgesGraph G.val).Dart) :
    DoublyPointedTree V :=
  ((⟨G.val.deleteEdges {d.edge},unicyclic_delete_isTree G d.adj⟩,d.fst),d.snd)

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem deleted_cycle_not_adj (G : SimpleGraph V) (a b : V) :
    ¬(G.deleteEdges {s(a,b)}).Adj a b := by simp

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_close_open [Fintype V] (G : UnicyclicGraph V)
    (d : (cycleEdgesGraph G.val).Dart) :
    (openCycleDart G d).1.1.val ⊔ edge d.fst d.snd=G.val := by
  apply edgeSet_inj.mp
  rw [edgeSet_sup,edge_edgeSet_of_ne d.fst_ne_snd]
  change (G.val.deleteEdges {d.edge}).edgeSet ∪ {s(d.fst,d.snd)}=G.val.edgeSet
  rw [edgeSet_deleteEdges]
  have he : d.edge ∈ G.val.edgeSet := (cycleEdgesGraph_mem_iff G.val d.edge).mp d.edge_mem |>.1
  change G.val.edgeSet \ {d.edge} ∪ {d.edge}=G.val.edgeSet
  ext e
  simp only [Set.mem_union,Set.mem_diff,Set.mem_singleton_iff]
  by_cases h : e=d.edge
  · subst e
    simp [he]
  · simp [h]

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_delete_cycle_length [Fintype V] (G : UnicyclicGraph V)
    (d : (cycleEdgesGraph G.val).Dart) :
    cycleLength G.val=actualTreeDistance (openCycleDart G d).1.1 d.fst d.snd+1 := by
  let t := openCycleDart G d
  let p := uniqueTreePath t
  let q : G.val.Walk d.fst d.snd := p.mapLe (G.val.deleteEdges_le _)
  have hq : q.IsPath := (uniqueTreePath_isPath t).mapLe _
  have hd : s(d.snd,d.fst)∉q.edges := by
    intro he
    change s(d.snd,d.fst)∈(p.mapLe (G.val.deleteEdges_le _)).edges at he
    rw [Sym2.eq_swap,Walk.edges_mapLe_eq_edges] at he
    have h := p.edges_subset_edgeSet he
    rw [show t.1.1.val=G.val.deleteEdges {d.edge} from rfl,edgeSet_deleteEdges] at h
    exact h.2 rfl
  let c : G.val.Walk d.snd d.snd := Walk.cons d.adj.1.symm q
  have hc : c.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hq,hd⟩
  rw [unicyclic_cycle_length G c hc]
  change q.length+1=_
  rw [show q.length=p.length from Walk.length_map _ _]
  change (uniqueTreePath t).length+1=_
  rw [uniqueTreePath_length_dist]
  rfl

/-- The forest really removes all and only the unique cycle edges.
Its roots are the actual path vertices, i.e. the vertices of the cycle. Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_cut_forest_graph [Fintype V] (G : UnicyclicGraph V)
    (d : (cycleEdgesGraph G.val).Dart) :
    (cutTreeSequence (openCycleDart G d)).1.val.1=
      G.val.deleteEdges (cycleEdgesGraph G.val).edgeSet := by
  let t := openCycleDart G d
  let p := uniqueTreePath t
  let q : G.val.Walk d.fst d.snd := p.mapLe (G.val.deleteEdges_le _)
  have hq : q.IsPath := (uniqueTreePath_isPath t).mapLe _
  have hd : s(d.snd,d.fst)∉q.edges := by
    intro he
    change s(d.snd,d.fst)∈(p.mapLe (G.val.deleteEdges_le _)).edges at he
    rw [Sym2.eq_swap,Walk.edges_mapLe_eq_edges] at he
    have h := p.edges_subset_edgeSet he
    rw [show t.1.1.val=G.val.deleteEdges {d.edge} from rfl,edgeSet_deleteEdges] at h
    exact h.2 rfl
  let c : G.val.Walk d.snd d.snd := Walk.cons d.adj.1.symm q
  have hc : c.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hq,hd⟩
  apply edgeSet_inj.mp
  change (pathEdgeDelete p).edgeSet = (G.val.deleteEdges (cycleEdgesGraph G.val).edgeSet).edgeSet
  ext e
  rw [pathEdgeDelete,edgeSet_deleteEdges,edgeSet_deleteEdges]
  change e∈(G.val.deleteEdges {d.edge}).edgeSet \ {e | e∈p.edges} ↔ _
  rw [edgeSet_deleteEdges]
  simp only [Set.mem_diff,Set.mem_singleton_iff]
  rw [unicyclic_cycle_edges G c hc e]
  change (_ ↔ e∈G.val.edgeSet ∧ e∉(Walk.cons d.adj.1.symm q).edges)
  rw [Walk.edges_cons,List.mem_cons]
  change (_ ↔ _ ∧ ¬(e=s(d.snd,d.fst) ∨ e∈(p.mapLe (G.val.deleteEdges_le _)).edges))
  rw [Walk.edges_mapLe_eq_edges,Sym2.eq_swap]
  change (_ ↔ _ ∧ ¬(e=d.edge ∨ e∈p.edges))
  tauto

/-- Close the endpoints of a genuine tree having distance at least two. Math Workspace anchor: h-d55fda1c1abce41b -/
def closePointedTree [Fintype V] (t : DoublyPointedTree V)
    (h : 2≤actualTreeDistance t.1.1 t.1.2 t.2) : UnicyclicGraph V := by
  classical
  have hne : t.1.2≠t.2 := by
    intro he
    have hz : actualTreeDistance t.1.1 t.1.2 t.2=0 := by simp [actualTreeDistance,he]
    omega
  have hna : ¬t.1.1.val.Adj t.1.2 t.2 := by
    intro ha
    have he : actualTreeDistance t.1.1 t.1.2 t.2=1 := dist_eq_one_iff_adj.mpr ha
    omega
  refine ⟨t.1.1.val ⊔ edge t.1.2 t.2,SimpleGraph.Connected.mono le_sup_left t.1.1.property.connected,?_⟩
  have hcard := (isTree_iff_connected_and_card.mp t.1.1.property).2
  rw [Nat.card_eq_fintype_card,←edgeFinset_card,card_edgeFinset_sup_edge _ hna hne,
    edgeFinset_card,←Nat.card_eq_fintype_card,hcard]

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem closePointed_delete [Fintype V] (t : DoublyPointedTree V)
    (h : 2≤actualTreeDistance t.1.1 t.1.2 t.2) :
    ((closePointedTree t h).val.deleteEdges {s(t.1.2,t.2)})=t.1.1.val := by
  have hna : ¬t.1.1.val.Adj t.1.2 t.2 := by
    intro ha
    have he : actualTreeDistance t.1.1 t.1.2 t.2=1 := dist_eq_one_iff_adj.mpr ha
    omega
  have hne : t.1.2≠t.2 := by
    intro he
    have hz : actualTreeDistance t.1.1 t.1.2 t.2=0 := by simp [actualTreeDistance,he]
    omega
  apply edgeSet_inj.mp
  change ((t.1.1.val ⊔ edge t.1.2 t.2).deleteEdges {s(t.1.2,t.2)}).edgeSet=_
  rw [edgeSet_deleteEdges,edgeSet_sup,edge_edgeSet_of_ne hne]
  ext e
  simp only [Set.mem_diff,Set.mem_union,Set.mem_singleton_iff]
  by_cases he : e=s(t.1.2,t.2)
  · subst e
    simp [show s(t.1.2,t.2)∉t.1.1.val.edgeSet from hna]
  · simp [he]

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem closePointed_isCycleEdge [Fintype V] (t : DoublyPointedTree V)
    (h : 2≤actualTreeDistance t.1.1 t.1.2 t.2) :
    (cycleEdgesGraph (closePointedTree t h).val).Adj t.1.2 t.2 := by
  have hne : t.1.2≠t.2 := by
    intro he
    have hz : actualTreeDistance t.1.1 t.1.2 t.2=0 := by simp [actualTreeDistance,he]
    omega
  refine ⟨Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩),?_⟩
  intro hb
  have hr := (isBridge_iff.mp hb).2
  change ¬((closePointedTree t h).val.deleteEdges {s(t.1.2,t.2)}).Reachable t.1.2 t.2 at hr
  rw [closePointed_delete t h] at hr
  exact hr (t.1.1.property.connected _ _)

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def closePointedDart [Fintype V] (t : DoublyPointedTree V)
    (h : 2≤actualTreeDistance t.1.1 t.1.2 t.2) :
    (cycleEdgesGraph (closePointedTree t h).val).Dart :=
  ⟨(t.1.2,t.2),closePointed_isCycleEdge t h⟩

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem openClosePointed [Fintype V] (t : DoublyPointedTree V)
    (h : 2≤actualTreeDistance t.1.1 t.1.2 t.2) :
    openCycleDart (closePointedTree t h) (closePointedDart t h)=t := by
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      exact closePointed_delete t h
    · rfl
  · rfl

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem closePointed_length [Fintype V] (t : DoublyPointedTree V)
    (h : 2≤actualTreeDistance t.1.1 t.1.2 t.2) :
    cycleLength (closePointedTree t h).val=actualTreeDistance t.1.1 t.1.2 t.2+1 := by
  have he := unicyclic_delete_cycle_length (closePointedTree t h) (closePointedDart t h)
  rw [openClosePointed t h] at he
  exact he

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def MarkedUnicyclicGraph (V : Type) (k : ℕ) :=
  Σ G : UnicyclicGraphLength V k, (cycleEdgesGraph G.val.val).Dart

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def markedUnicyclicOpen [Fintype V] (k : ℕ) (S : MarkedUnicyclicGraph V k) :
    DoublyPointedDistance V (k-1) := by
  have h := unicyclic_delete_cycle_length S.1.val S.2
  rw [S.1.property] at h
  exact ⟨openCycleDart S.1.val S.2,by
    change actualTreeDistance (openCycleDart S.1.val S.2).1.1 S.2.fst S.2.snd=k-1
    omega⟩

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def markedUnicyclicClose [Fintype V] (k : ℕ) (hk : 3≤k)
    (t : DoublyPointedDistance V (k-1)) : MarkedUnicyclicGraph V k := by
  have h : 2≤actualTreeDistance t.val.1.1 t.val.1.2 t.val.2 := by rw [t.property]; omega
  exact ⟨⟨closePointedTree t.val h,by rw [closePointed_length t.val h,t.property]; omega⟩,
    closePointedDart t.val h⟩

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem markedUnicyclic_ext (k : ℕ) {S T : MarkedUnicyclicGraph V k}
    (h : S.1=T.1) (hp : S.2.toProd=T.2.toProd) : S=T := by
  rcases S with ⟨G,d⟩
  rcases T with ⟨H,e⟩
  change G=H at h
  subst H
  exact congrArg (Sigma.mk G) (Dart.ext _ _ hp)

/-- Real marked oriented edges turn the actual graphs into real doubly
pointed trees, and the path cutting equivalence turns these into ordered
sequences of the one-root-per-component trees. Math Workspace anchor: h-d55fda1c1abce41b -/
def markedUnicyclicTreeEquiv [Fintype V] (k : ℕ) (hk : 3≤k) :
    MarkedUnicyclicGraph V k ≃ DoublyPointedDistance V (k-1) where
  toFun := markedUnicyclicOpen k
  invFun := markedUnicyclicClose k hk
  left_inv S := by
    have he : (markedUnicyclicClose k hk (markedUnicyclicOpen k S)).1=S.1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact unicyclic_close_open S.1.val S.2
    exact markedUnicyclic_ext k he rfl
  right_inv t := by
    apply Subtype.ext
    exact openClosePointed t.val _

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def markedUnicyclicSequenceEquiv [Fintype V] (k : ℕ) (hk : 3≤k) :
    MarkedUnicyclicGraph V k ≃ RootedTreeSequenceLength V k :=
  (markedUnicyclicTreeEquiv k hk).trans
    ((doublyPointedDistanceSequenceEquiv V (k-1)).trans
      (Equiv.cast (by rw [show k-1+1=k by omega])))

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def unicyclicCount (n k : ℕ) : ℕ := Nat.card (UnicyclicGraphLength (Fin n) k)

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclicCount_small (n k : ℕ) (hk : k<3) : unicyclicCount n k=0 := by
  letI : IsEmpty (UnicyclicGraphLength (Fin n) k) := ⟨fun G => by
    have he := unicyclic_cycle_min G.val
    rw [G.property] at he
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclicCount_large (n k : ℕ) (hk : n<k) : unicyclicCount n k=0 := by
  letI : IsEmpty (UnicyclicGraphLength (Fin n) k) := ⟨fun G => by
    have he := unicyclic_cycle_max G.val
    rw [G.property,Fintype.card_fin] at he
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem markedUnicyclic_card (n k : ℕ) :
    Nat.card (MarkedUnicyclicGraph (Fin n) k)=2*k*unicyclicCount n k := by
  classical
  letI : Fintype (UnicyclicGraph (Fin n)) := by unfold UnicyclicGraph; infer_instance
  letI : Fintype (UnicyclicGraphLength (Fin n) k) := by unfold UnicyclicGraphLength; infer_instance
  unfold MarkedUnicyclicGraph unicyclicCount
  letI (G : UnicyclicGraphLength (Fin n) k) : Fintype (cycleEdgesGraph G.val.val).Dart := inferInstance
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (G : UnicyclicGraphLength (Fin n) k) :
      Fintype.card (cycleEdgesGraph G.val.val).Dart=2*k := by
    rw [dart_card_eq_twice_card_edges,edgeFinset_card,←Nat.card_eq_fintype_card]
    exact congrArg (2*·) G.property
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  have he := Nat.card_eq_fintype_card (α:=UnicyclicGraphLength (Fin n) k)
  rw [←he,mul_comm]
  rfl

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_dihedral_factor (n k : ℕ) (hk : 3≤k) :
    2*k*unicyclicCount n k=orderedBlockCount rootedTreeClass k n := by
  rw [←markedUnicyclic_card,Nat.card_congr (markedUnicyclicSequenceEquiv k hk),
    rootedTreeSequenceLength_card n k (by omega)]

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_fixed_length_egf (k : ℕ) (hk : 3≤k) :
    countEGF (fun n => unicyclicCount n k) =
      PowerSeries.C ((2*(k:ℚ))⁻¹)*rootedTreeEGF^k := by
  apply PowerSeries.ext
  intro n
  rw [countEGF_coeff,coeff_C_mul,←show countEGF (orderedBlockCount rootedTreeClass k)=rootedTreeEGF^k from
    orderedBlock_egf rootedTreeClass rootedTreeClass_zero k,
    countEGF_coeff,←unicyclic_dihedral_factor n k hk]
  push_cast
  have hkq : (k:ℚ)≠0 := by exact_mod_cast (by omega : k≠0)
  have hnf : (n.factorial:ℚ)≠0 := by positivity
  field_simp

/-- The two-variable series uses the v variable outside and z inside:
the coefficient [v^k][z^n] is the true graph count divided by n!. Math Workspace anchor: h-d55fda1c1abce41b -/
def unicyclicMarkedEGF : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => countEGF (fun n => unicyclicCount n k)

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
def unicyclicCycleSeries : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => if 3≤k then PowerSeries.C ((2*(k:ℚ))⁻¹)*rootedTreeEGF^k else 0

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_marked_cycle_series : unicyclicMarkedEGF=unicyclicCycleSeries := by
  apply PowerSeries.ext
  intro k
  rw [unicyclicMarkedEGF,unicyclicCycleSeries,coeff_mk,coeff_mk]
  split
  · exact unicyclic_fixed_length_egf k (by assumption)
  · apply PowerSeries.ext
    intro n
    rw [countEGF_coeff,unicyclicCount_small n k (by omega)]
    simp

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_marked_coeff (n k : ℕ) :
    coeff n (coeff k unicyclicMarkedEGF)=(unicyclicCount n k:ℚ)/(n.factorial:ℚ) := by
  rw [unicyclicMarkedEGF,coeff_mk,countEGF_coeff]

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_marked_coeff_support (n k : ℕ) (h : k<3 ∨ n<k) :
    coeff n (coeff k unicyclicMarkedEGF)=0 := by
  rw [unicyclic_marked_coeff]
  rcases h with h|h
  · rw [unicyclicCount_small n k h]; simp
  · rw [unicyclicCount_large n k h]; simp

/-- The ordinary formal power series -log(1-vT) has exactly these coefficients,
using the literal rescaling of the standard logarithm series. Math Workspace anchor: h-d55fda1c1abce41b -/
def unicyclicNegativeLog : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.rescale rootedTreeEGF
    (PowerSeries.mk fun k => PowerSeries.C ((k:ℚ)⁻¹))

/-- Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_negative_log_coeff (k : ℕ) :
    coeff k unicyclicNegativeLog = PowerSeries.C ((k:ℚ)⁻¹)*rootedTreeEGF^k := by
  rw [unicyclicNegativeLog,coeff_rescale,coeff_mk,mul_comm]

/-- Exact formal bivariate logarithm identity, removing the two forbidden
cycle lengths from the actual labelled simple-graph enumeration. Math Workspace anchor: h-d55fda1c1abce41b -/
theorem unicyclic_logarithm_identity :
    unicyclicMarkedEGF =
      PowerSeries.C (PowerSeries.C (1/2:ℚ))*unicyclicNegativeLog -
      PowerSeries.C (PowerSeries.C (1/2:ℚ))*(PowerSeries.X*PowerSeries.C rootedTreeEGF) -
      PowerSeries.C (PowerSeries.C (1/4:ℚ))*(PowerSeries.X*PowerSeries.C rootedTreeEGF)^2 := by
  rw [unicyclic_marked_cycle_series]
  apply PowerSeries.ext
  intro k
  rw [unicyclicCycleSeries,coeff_mk,map_sub,map_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    unicyclic_negative_log_coeff,mul_pow,←map_pow,coeff_mul_C,coeff_mul_C,coeff_X_pow,coeff_X]
  rcases k with _|k
  · simp
  rcases k with _|k
  · simp
  rcases k with _|k
  · norm_num
    have he : (PowerSeries.C (1/2:ℚ))^2=PowerSeries.C (1/4:ℚ) := by
      rw [←map_pow]; norm_num
    rw [←mul_assoc,←pow_two,he]
    ring
  simp only [show 3≤k+1+1+1 by omega,if_true,show k+1+1+1≠1 by omega,if_false,
    show k+1+1+1≠2 by omega,zero_mul,mul_zero,sub_zero]
  rw [←mul_assoc,←map_mul]
  congr 1
  have hk : ((k+1+1+1:ℕ):ℚ)≠0 := by positivity
  field_simp

end
end MathLibrary.AnalyticCombinatorics
