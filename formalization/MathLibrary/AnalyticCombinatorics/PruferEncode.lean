import MathLibrary.AnalyticCombinatorics.LabelledTreesRoot

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [LinearOrder V]

/-- Tree on the actual active labels s: remaining inactive labels in the
ambient type are isolated, and active labels are mutually reachable.
This is an actual acyclic SimpleGraph, not a degree sequence. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
def PruferTreeOn (s : Finset V) :=
  {G : SimpleGraph V // G.IsAcyclic ∧
    (∀ a b, G.Adj a b → a∈s ∧ b∈s) ∧
    (∀ a∈s, ∀ b∈s, G.Reachable a b)}

/-- Actual degree in the ambient graph, equal to degree in the active
induced tree when all edges have active endpoints. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
noncomputable def pruferDegree (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter (G.Adj v)).card

omit [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferDegree_eq_degree (G : SimpleGraph V) (v : V) :
    pruferDegree G v=G.degree v := by
  rw [pruferDegree,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]

omit [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferDegree_one_iff (G : SimpleGraph V) (v : V) :
    pruferDegree G v=1 ↔ ∃! w, G.Adj v w := by
  rw [pruferDegree_eq_degree,SimpleGraph.degree_eq_one_iff_existsUnique_adj]

omit [Fintype V] [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem activeWalk_support {s : Finset V} (t : PruferTreeOn s)
    {a b : V} (p : t.val.Walk a b) (ha : a∈s) :
    ∀ u∈p.support, u∈s := by
  induction p with
  | nil => simpa
  | cons h p ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ha
    · exact ih (t.property.2.1 _ _ h).2 _ hu

omit [Fintype V] [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferInduced_isTree {s : Finset V} (t : PruferTreeOn s) (hs : s.Nonempty) :
    (t.val.induce (s : Set V)).IsTree := by
  refine ⟨?_,t.property.1.induce _⟩
  obtain ⟨a,ha⟩ := hs
  letI : Nonempty ↥(s : Set V) := ⟨⟨a,ha⟩⟩
  apply Connected.mk
  intro u v
  let p := (t.property.2.2 u.val u.property v.val v.property).some
  exact (p.induce (s : Set V) (activeWalk_support t p u.property)).reachable

omit [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferInduced_degree {s : Finset V} (t : PruferTreeOn s) (v : ↥(s : Set V)) :
    (t.val.induce (s : Set V)).degree v=pruferDegree t.val v.val := by
  let e : (t.val.induce (s : Set V)).neighborSet v ≃ t.val.neighborSet v.val := {
    toFun x := ⟨x.val.val,x.property⟩
    invFun x := ⟨⟨x.val,(t.property.2.1 _ _ x.property).2⟩,x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [pruferDegree_eq_degree,←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
  exact Fintype.card_congr e

omit [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem prufer_leaf_exists {s : Finset V} (t : PruferTreeOn s) (hs : 2≤s.card) :
    ∃ v∈s, pruferDegree t.val v=1 := by
  have hcard : Fintype.card ↥(s : Set V)=s.card := Fintype.card_coe s
  letI : Nontrivial ↥(s : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  obtain ⟨v,hv⟩ := (pruferInduced_isTree t (Finset.card_pos.mp (by omega))).exists_vert_degree_one_of_nontrivial
  exact ⟨v.val,v.property,(pruferInduced_degree t v).symm.trans hv⟩

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
noncomputable def pruferLeafSet {s : Finset V} (t : PruferTreeOn s) : Finset V :=
  s.filter (fun v => pruferDegree t.val v=1)

omit [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferLeafSet_nonempty {s : Finset V} (t : PruferTreeOn s) (hs : 2≤s.card) :
    (pruferLeafSet t).Nonempty := by
  obtain ⟨v,hv,hd⟩ := prufer_leaf_exists t hs
  exact ⟨v,mem_filter.mpr ⟨hv,hd⟩⟩

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
noncomputable def pruferMinLeaf {s : Finset V} (t : PruferTreeOn s) (hs : 2≤s.card) : V :=
  (pruferLeafSet t).min' (pruferLeafSet_nonempty t hs)

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferMinLeaf_spec {s : Finset V} (t : PruferTreeOn s) (hs : 2≤s.card) :
    pruferMinLeaf t hs∈s ∧ pruferDegree t.val (pruferMinLeaf t hs)=1 ∧
      ∀ v∈s, pruferDegree t.val v=1 → pruferMinLeaf t hs≤v := by
  have he := mem_filter.mp (min'_mem (pruferLeafSet t) (pruferLeafSet_nonempty t hs))
  exact ⟨he.1,he.2,fun v hv hd => min'_le _ _ (mem_filter.mpr ⟨hv,hd⟩)⟩

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
noncomputable def pruferLeafNeighbor {G : SimpleGraph V} {v : V}
    (h : pruferDegree G v=1) : V :=
  (pruferDegree_one_iff G v |>.mp h).exists.choose

omit [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferLeafNeighbor_spec {G : SimpleGraph V} {v : V}
    (h : pruferDegree G v=1) :
    G.Adj v (pruferLeafNeighbor h) ∧
      (∀ w, G.Adj v w → w=pruferLeafNeighbor h) := by
  let hp := (pruferDegree_one_iff G v).mp h
  have ha : G.Adj v (pruferLeafNeighbor h) := hp.exists.choose_spec
  exact ⟨ha,fun w hw => hp.unique hw ha⟩

omit [Fintype V] [LinearOrder V] in
/-- A simple path between other vertices does not pass through the removed
leaf: entering its unique neighbor and immediately leaving would repeat
that vertex, contradicting genuine path simplicity. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
theorem prufer_leaf_path_avoids {G : SimpleGraph V} (r w : V)
    (hn : ∀ x, G.Adj r x → x=w) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (ha : a≠r) (hb : b≠r) :
    r∉p.support := by
  induction p with
  | nil => simpa [eq_comm] using ha
  | @cons a c b h p ih =>
    have hp' := (Walk.cons_isPath_iff h p).mp hp
    have hc : c≠r := by
      intro he
      subst c
      have haw := hn a h.symm
      cases p with
      | nil => exact hb rfl
      | @cons r d b hrd q =>
        have hdw := hn d hrd
        have had : a=d := haw.trans hdw.symm
        exact hp'.2 (by rw [Walk.support_cons,had]; exact List.mem_cons_of_mem _ q.start_mem_support)
    rw [Walk.support_cons,List.mem_cons]
    exact fun he => he.elim (fun h => ha h.symm) (ih hp'.1 hc hb)

omit [Fintype V] [LinearOrder V] in
/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem prufer_walk_delete_leaf {G : SimpleGraph V} (r : V) {a b : V}
    (p : G.Walk a b) (hnot : r∉p.support) :
    (G.deleteIncidenceSet r).Reachable a b := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a c b hac p ih =>
    have hn : r≠a ∧ r∉p.support := by simpa only [Walk.support_cons,List.mem_cons,not_or] using hnot
    have hc : c≠r := fun he => hn.2 (he ▸ p.start_mem_support)
    have hadj : (G.deleteIncidenceSet r).Adj a c :=
      SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hac,hn.1.symm,hc⟩
    exact hadj.reachable.trans (ih hn.2)

/-- Delete the true leaf, isolating it in the ambient graph and removing its
label from the active set. Every other original edge is retained. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
noncomputable def pruferDeleteLeaf {s : Finset V} (t : PruferTreeOn s)
    (r : V) (hdeg : pruferDegree t.val r=1) : PruferTreeOn (s.erase r) := by
  refine ⟨t.val.deleteIncidenceSet r,t.property.1.anti (t.val.deleteIncidenceSet_le r),?_,?_⟩
  · intro a b hab
    obtain ⟨h,ha,hb⟩ := SimpleGraph.deleteIncidenceSet_adj.mp hab
    exact ⟨mem_erase.mpr ⟨ha,(t.property.2.1 _ _ h).1⟩,
      mem_erase.mpr ⟨hb,(t.property.2.1 _ _ h).2⟩⟩
  · intro a ha b hb
    obtain ⟨ha',has⟩ := mem_erase.mp ha
    obtain ⟨hb',hbs⟩ := mem_erase.mp hb
    let p := (t.property.2.2 a has b hbs).some.toPath
    exact prufer_walk_delete_leaf r p.val (prufer_leaf_path_avoids r (pruferLeafNeighbor hdeg)
      (pruferLeafNeighbor_spec hdeg).2 p.val p.property ha' hb')

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferDeleteLeaf_degree {s : Finset V} (t : PruferTreeOn s)
    (r : V) (hdeg : pruferDegree t.val r=1) (v : V) (hv : v≠r) :
    pruferDegree t.val v =
      pruferDegree (pruferDeleteLeaf t r hdeg).val v +
        if v=pruferLeafNeighbor hdeg then 1 else 0 := by
  let S := univ.filter (t.val.Adj v)
  have he : univ.filter ((pruferDeleteLeaf t r hdeg).val.Adj v)=S.erase r := by
    ext x
    simp [pruferDeleteLeaf,SimpleGraph.deleteIncidenceSet_adj,S,hv,and_comm]
  have hr : r∈S ↔ v=pruferLeafNeighbor hdeg := by
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun h => (pruferLeafNeighbor_spec hdeg).2 _ h.symm,
      fun h => h.symm ▸ (pruferLeafNeighbor_spec hdeg).1.symm⟩
  rw [pruferDegree,pruferDegree,he]
  change S.card=(S.erase r).card + _
  by_cases h : v=pruferLeafNeighbor hdeg
  · rw [if_pos h,card_erase_add_one (hr.mpr h)]
  · rw [if_neg h,erase_eq_of_notMem (fun hh => h (hr.mp hh)),add_zero]

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferDegree_two {s : Finset V} (t : PruferTreeOn s)
    (hs : s.card=2) (v : V) (hv : v∈s) : pruferDegree t.val v=1 := by
  have hd : (s.erase v).card=1 := by rw [card_erase_of_mem hv,hs]
  obtain ⟨w,hw⟩ := card_eq_one.mp hd
  have hws : w∈s.erase v := hw.symm ▸ mem_singleton_self w
  have hne := (mem_erase.mp hws).1
  have hw' := (mem_erase.mp hws).2
  obtain ⟨x,hx⟩ := (t.property.2.2 v hv w hw').nonempty_neighborSet_left hne.symm
  have hx' : x∈s.erase v := mem_erase.mpr ⟨(t.val.ne_of_adj hx).symm,(t.property.2.1 _ _ hx).2⟩
  have hxe : x=w := by rwa [hw,mem_singleton] at hx'
  apply (pruferDegree_one_iff _ _).mpr
  refine ⟨w,hxe ▸ hx,?_⟩
  intro y hy
  have hy' : y∈s.erase v := mem_erase.mpr ⟨hy.ne.symm,(t.property.2.1 _ _ hy).2⟩
  rwa [hw,mem_singleton] at hy'

/-- The active-label count drops exactly once at each actual minimum-leaf
step, retaining at least two active labels. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
theorem pruferMinLeaf_card_erase {s : Finset V} (t : PruferTreeOn s)
    (hs : 2≤s.card) :
    (s.erase (pruferMinLeaf t hs)).card=s.card-1 :=
  card_erase_of_mem (pruferMinLeaf_spec t hs).1

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferMinLeaf_erase_bound {s : Finset V} (t : PruferTreeOn s)
    (hs : 2≤s.card) (h : s.card≠2) :
    2≤(s.erase (pruferMinLeaf t hs)).card := by
  rw [pruferMinLeaf_card_erase t hs]
  omega

/-- Actual textbook encoder: stop at two active vertices; otherwise
select the least true leaf in the fixed natural label order, record its
unique neighbor, delete the leaf, and recurse on the residual graph. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
noncomputable def pruferEncode (s : Finset V) (t : PruferTreeOn s)
    (hs : 2≤s.card) : List V :=
  if h : s.card=2 then [] else
    let r := pruferMinLeaf t hs
    let hd := (pruferMinLeaf_spec t hs).2.1
    pruferLeafNeighbor hd :: pruferEncode (s.erase r) (pruferDeleteLeaf t r hd)
      (pruferMinLeaf_erase_bound t hs h)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (pruferMinLeaf_spec t hs).1

/-- The actual code has length |s|-2, contains only active labels, and its
occurrence counts agree exactly with the true degree minus one. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
theorem pruferEncode_spec (s : Finset V) (t : PruferTreeOn s) (hs : 2≤s.card) :
    (pruferEncode s t hs).length=s.card-2 ∧
      (∀ v∈pruferEncode s t hs, v∈s) ∧
      (∀ v∈s, pruferDegree t.val v=1+(pruferEncode s t hs).count v) := by
  rw [pruferEncode]
  split
  · rename_i h
    refine ⟨by simp [h],by simp,?_⟩
    intro v hv
    simpa using pruferDegree_two t h v hv
  · rename_i h
    let r := pruferMinLeaf t hs
    let hd := (pruferMinLeaf_spec t hs).2.1
    let w := pruferLeafNeighbor hd
    let t' := pruferDeleteLeaf t r hd
    let hs' := pruferMinLeaf_erase_bound t hs h
    let p := pruferEncode (s.erase r) t' hs'
    have hrec := pruferEncode_spec (s.erase r) t' hs'
    have ha : t.val.Adj r w := (pruferLeafNeighbor_spec hd).1
    have hrs : r∈s := (pruferMinLeaf_spec t hs).1
    have hws : w∈s := (t.property.2.1 _ _ ha).2
    have hne : w≠r := ha.ne.symm
    change (w::p).length=s.card-2 ∧ (∀ v∈w::p,v∈s) ∧
      (∀ v∈s, pruferDegree t.val v=1+(w::p).count v)
    refine ⟨?_ ,?_,?_⟩
    · change p.length+1=s.card-2
      rw [show p.length=(s.erase r).card-2 from hrec.1,card_erase_of_mem hrs]
      omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact hws
      · exact mem_of_mem_erase (hrec.2.1 v hv)
    · intro v hv
      by_cases he : v=r
      · subst v
        have hnot : r∉p := fun hh => notMem_erase r s (hrec.2.1 r hh)
        rw [show pruferDegree t.val r=1 from hd]
        simp [List.count_eq_zero_of_not_mem hnot,hne]
      · have he' := hrec.2.2 v (mem_erase.mpr ⟨he,hv⟩)
        change pruferDegree t'.val v=1+p.count v at he'
        have hh := pruferDeleteLeaf_degree t r hd v he
        change pruferDegree t.val v=pruferDegree t'.val v+(if v=w then 1 else 0) at hh
        rw [hh,he',List.count_cons]
        by_cases hvw : v=w
        · simp [hvw]; omega
        · simp [hvw,Ne.symm hvw]
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (pruferMinLeaf_spec t hs).1

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferEncode_occurrence (s : Finset V) (t : PruferTreeOn s)
    (hs : 2≤s.card) {v : V} (hv : v∈s) :
    (pruferEncode s t hs).count v=pruferDegree t.val v-1 := by
  have hd := (pruferEncode_spec s t hs).2.2 v hv
  omega

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferEncode_leaf_iff (s : Finset V) (t : PruferTreeOn s)
    (hs : 2≤s.card) {v : V} (hv : v∈s) :
    pruferDegree t.val v=1 ↔ v∉pruferEncode s t hs := by
  have hd := (pruferEncode_spec s t hs).2.2 v hv
  rw [hd]
  simp [List.count_eq_zero]

/-- Full active label set identifies with the original actual labelled trees. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
def pruferTreeUnivEquiv (h : Nonempty V) :
    LabelledTree V ≃ PruferTreeOn (univ : Finset V) where
  toFun G := ⟨G.val,G.property.isAcyclic,(by simp),
    fun a _ b _ => G.property.connected a b⟩
  invFun G := ⟨G.val,⟨by
    letI : Nonempty V := h
    exact Connected.mk (fun a b => G.property.2.2 a (mem_univ _) b (mem_univ _)),
    G.property.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exact source statement on the natural labels, represented by Fin n
with its natural order. 
Math Workspace anchor: h-49c6b2f2a2bf0344
-/
noncomputable def pruferCode (n : ℕ) (hn : 2≤n) (G : LabelledTree (Fin n)) : List (Fin n) :=
  pruferEncode univ (pruferTreeUnivEquiv ⟨⟨0,by omega⟩⟩ G) (by simpa using hn)

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferCode_length (n : ℕ) (hn : 2≤n) (G : LabelledTree (Fin n)) :
    (pruferCode n hn G).length=n-2 := by
  simpa [pruferCode] using (pruferEncode_spec univ
    (pruferTreeUnivEquiv ⟨(⟨0,by omega⟩ : Fin n)⟩ G) (by simpa using hn)).1

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferCode_occurrence (n : ℕ) (hn : 2≤n) (G : LabelledTree (Fin n)) (v : Fin n) :
    (pruferCode n hn G).count v=G.val.degree v-1 := by
  rw [←pruferDegree_eq_degree]
  exact pruferEncode_occurrence _ _ _ (mem_univ v)

/-- Math Workspace anchor: h-49c6b2f2a2bf0344 -/
theorem pruferCode_leaf_iff (n : ℕ) (hn : 2≤n) (G : LabelledTree (Fin n)) (v : Fin n) :
    G.val.degree v=1 ↔ v∉pruferCode n hn G := by
  rw [←pruferDegree_eq_degree]
  exact pruferEncode_leaf_iff univ (pruferTreeUnivEquiv ⟨(⟨0,by omega⟩ : Fin n)⟩ G)
    (by simpa using hn) (mem_univ v)

end MathLibrary.AnalyticCombinatorics
