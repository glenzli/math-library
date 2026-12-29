import MathLibrary.AnalyticCombinatorics.PruferEncode

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]

/-- The graph with exactly the possible pair of active labels joined. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
def pruferPairGraph (s : Finset V) : SimpleGraph V where
  Adj a b := a∈s ∧ b∈s ∧ a≠b
  symm _ _ h := ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferPairGraph_eq_edge (a b : V) (hne : a≠b) :
    pruferPairGraph ({a,b} : Finset V)=fromEdgeSet {s(a,b)} := by
  ext x y
  change (x∈({a,b}:Finset V) ∧ y∈({a,b}:Finset V) ∧ x≠y) ↔ _
  rw [fromEdgeSet_adj]
  simp only [mem_insert,mem_singleton,Set.mem_singleton_iff,Sym2.eq_iff]
  aesop

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
noncomputable def pruferPairTree (s : Finset V) (hs : s.card=2) : PruferTreeOn s := by
  refine ⟨pruferPairGraph s,?_,fun a b h => ⟨h.1,h.2.1⟩,?_⟩
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hs
    rw [pruferPairGraph_eq_edge a b hab,←bot_sup_eq (fromEdgeSet {s(a,b)})]
    apply (isAcyclic_bot (V:=V)).isAcyclic_sup_fromEdgeSet_of_not_reachable
    intro hr
    obtain ⟨c,hc⟩ := hr.nonempty_neighborSet_left hab
    exact (SimpleGraph.bot_adj a c).mp hc
  · intro a ha b hb
    by_cases h : a=b
    · subst b
      exact Reachable.rfl
    · exact (show (pruferPairGraph s).Adj a b from ⟨ha,hb,h⟩).reachable

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferPairTree_unique (s : Finset V) (hs : s.card=2) (t : PruferTreeOn s) :
    t=pruferPairTree s hs := by
  apply Subtype.ext
  ext a b
  change t.val.Adj a b ↔ a∈s ∧ b∈s ∧ a≠b
  constructor
  · intro h
    exact ⟨(t.property.2.1 _ _ h).1,(t.property.2.1 _ _ h).2,h.ne⟩
  · rintro ⟨ha,hb,hne⟩
    obtain ⟨c,hc⟩ := (t.property.2.2 a ha b hb).nonempty_neighborSet_left hne
    have hcs : c∈s.erase a := mem_erase.mpr ⟨hc.ne.symm,(t.property.2.1 _ _ hc).2⟩
    have hbs : b∈s.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
    have hcard : (s.erase a).card=1 := by rw [card_erase_of_mem ha,hs]
    obtain ⟨x,hx⟩ := card_eq_one.mp hcard
    rw [hx,mem_singleton] at hcs hbs
    exact (hcs.trans hbs.symm) ▸ hc

/-- Rebuild by adding one edge from the removed label to the first letter.
The new leaf was inactive, hence isolated before this operation. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
noncomputable def pruferAddLeaf {s : Finset V} (r w : V) (hr : r∈s) (hw : w∈s.erase r)
    (t : PruferTreeOn (s.erase r)) : PruferTreeOn s := by
  let H := t.val ⊔ fromEdgeSet {s(r,w)}
  have hn : r≠w := (mem_erase.mp hw).1.symm
  have hadj : H.Adj r w := Or.inr ((fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _,hn⟩)
  refine ⟨H,?_,?_,?_⟩
  · apply t.property.1.isAcyclic_sup_fromEdgeSet_of_not_reachable
    intro h
    obtain ⟨x,hx⟩ := h.nonempty_neighborSet_left hn
    exact notMem_erase r s (t.property.2.1 _ _ hx).1
  · intro a b h
    rcases h with h|h
    · exact ⟨mem_of_mem_erase (t.property.2.1 _ _ h).1,
        mem_of_mem_erase (t.property.2.1 _ _ h).2⟩
    · obtain ⟨h,_⟩ := (fromEdgeSet_adj _).mp h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hr,mem_of_mem_erase hw⟩
      · exact ⟨mem_of_mem_erase hw,hr⟩
  · have hreach (x : V) (hx : x∈s) : H.Reachable w x := by
      by_cases he : x=r
      · subst x
        exact hadj.symm.reachable
      · exact (t.property.2.2 w hw x (mem_erase.mpr ⟨he,hx⟩)).mono le_sup_left
    intro a ha b hb
    exact (hreach a ha).symm.trans (hreach b hb)

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferAddLeaf_adj {s : Finset V} (r w : V) (hr : r∈s) (hw : w∈s.erase r)
    (t : PruferTreeOn (s.erase r)) (a b : V) :
    (pruferAddLeaf r w hr hw t).val.Adj a b ↔
      t.val.Adj a b ∨ (a=r ∧ b=w) ∨ (a=w ∧ b=r) := by
  change (_ ∨ (fromEdgeSet {s(r,w)}).Adj a b) ↔ _
  rw [fromEdgeSet_adj]
  simp only [Set.mem_singleton_iff,Sym2.eq_iff]
  have hn : r≠w := (mem_erase.mp hw).1.symm
  aesop

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferAddLeaf_edge {s : Finset V} (r w : V) (hr : r∈s) (hw : w∈s.erase r)
    (t : PruferTreeOn (s.erase r)) : (pruferAddLeaf r w hr hw t).val.Adj r w :=
  (pruferAddLeaf_adj r w hr hw t _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferAddLeaf_degree_leaf {s : Finset V} (r w : V) (hr : r∈s) (hw : w∈s.erase r)
    (t : PruferTreeOn (s.erase r)) : pruferDegree (pruferAddLeaf r w hr hw t).val r=1 := by
  apply (pruferDegree_one_iff _ _).mpr
  refine ⟨w,pruferAddLeaf_edge r w hr hw t,?_⟩
  intro x hx
  rcases (pruferAddLeaf_adj r w hr hw t _ _).mp hx with h|h|h
  · exact False.elim (notMem_erase r s (t.property.2.1 _ _ h).1)
  · exact h.2
  · exact False.elim ((mem_erase.mp hw).1 h.1.symm)

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferAddLeaf_neighbor {s : Finset V} (r w : V) (hr : r∈s) (hw : w∈s.erase r)
    (t : PruferTreeOn (s.erase r)) :
    pruferLeafNeighbor (pruferAddLeaf_degree_leaf r w hr hw t)=w :=
  ((pruferLeafNeighbor_spec (pruferAddLeaf_degree_leaf r w hr hw t)).2 w
    (pruferAddLeaf_edge r w hr hw t)).symm

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferAddLeaf_delete {s : Finset V} (r w : V) (hr : r∈s) (hw : w∈s.erase r)
    (t : PruferTreeOn (s.erase r)) :
    pruferDeleteLeaf (pruferAddLeaf r w hr hw t) r (pruferAddLeaf_degree_leaf r w hr hw t)=t := by
  apply Subtype.ext
  ext a b
  change ((pruferAddLeaf r w hr hw t).val.deleteIncidenceSet r).Adj a b ↔ _
  rw [deleteIncidenceSet_adj,pruferAddLeaf_adj]
  constructor
  · rintro ⟨h,ha,hb⟩
    rcases h with h|h|h
    · exact h
    · exact False.elim (ha h.1)
    · exact False.elim (hb h.2)
  · intro h
    exact ⟨Or.inl h,(mem_erase.mp (t.property.2.1 _ _ h).1).1,
      (mem_erase.mp (t.property.2.1 _ _ h).2).1⟩

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferAddLeaf_degree_other {s : Finset V} (r w : V) (hr : r∈s) (hw : w∈s.erase r)
    (t : PruferTreeOn (s.erase r)) (v : V) (hv : v≠r) :
    pruferDegree (pruferAddLeaf r w hr hw t).val v =
      pruferDegree t.val v+(if v=w then 1 else 0) := by
  have h := pruferDeleteLeaf_degree (pruferAddLeaf r w hr hw t) r
    (pruferAddLeaf_degree_leaf r w hr hw t) v hv
  rw [pruferAddLeaf_delete,pruferAddLeaf_neighbor] at h
  exact h

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferDeleteLeaf_add {s : Finset V} (t : PruferTreeOn s) (r : V)
    (hr : r∈s) (hd : pruferDegree t.val r=1) :
    pruferAddLeaf r (pruferLeafNeighbor hd) hr
      (mem_erase.mpr ⟨(pruferLeafNeighbor_spec hd).1.ne.symm,
        (t.property.2.1 _ _ (pruferLeafNeighbor_spec hd).1).2⟩)
      (pruferDeleteLeaf t r hd)=t := by
  apply Subtype.ext
  ext a b
  rw [pruferAddLeaf_adj]
  change (t.val.deleteIncidenceSet r).Adj a b ∨
    (a=r ∧ b=pruferLeafNeighbor hd) ∨ (a=pruferLeafNeighbor hd ∧ b=r) ↔ t.val.Adj a b
  rw [deleteIncidenceSet_adj]
  constructor
  · rintro (⟨h,_,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h
    · exact (pruferLeafNeighbor_spec hd).1
    · exact (pruferLeafNeighbor_spec hd).1.symm
  · intro h
    by_cases ha : a=r
    · subst a
      exact Or.inr (Or.inl ⟨rfl,(pruferLeafNeighbor_spec hd).2 _ h⟩)
    · by_cases hb : b=r
      · subst b
        exact Or.inr (Or.inr ⟨(pruferLeafNeighbor_spec hd).2 _ h.symm,rfl⟩)
      · exact Or.inl ⟨h,ha,hb⟩

/-- The true remaining labels absent from the current word. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
def pruferAbsentSet (s : Finset V) (p : List V) : Finset V :=
  s.filter (fun v => v∉p)

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferAbsentSet_nonempty (s : Finset V) (p : List V) (hlen : s.card=p.length+2) :
    (pruferAbsentSet s p).Nonempty := by
  by_contra hn
  have hsub : s⊆p.toFinset := by
    intro v hv
    by_contra h
    exact hn ⟨v,mem_filter.mpr ⟨hv,fun hx => h (List.mem_toFinset.mpr hx)⟩⟩
  have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le p)
  omega

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
noncomputable def pruferMinAbsent (s : Finset V) (p : List V) (hlen : s.card=p.length+2) : V :=
  (pruferAbsentSet s p).min' (pruferAbsentSet_nonempty s p hlen)

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferMinAbsent_spec (s : Finset V) (p : List V) (hlen : s.card=p.length+2) :
    pruferMinAbsent s p hlen∈s ∧ pruferMinAbsent s p hlen∉p ∧
      ∀ v∈s, v∉p → pruferMinAbsent s p hlen≤v := by
  have h := mem_filter.mp (min'_mem (pruferAbsentSet s p) (pruferAbsentSet_nonempty s p hlen))
  exact ⟨h.1,h.2,fun v hv hp => min'_le _ _ (mem_filter.mpr ⟨hv,hp⟩)⟩

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferMinAbsent_cons_mem_erase (s : Finset V) (w : V) (p : List V)
    (hlen : s.card=(w::p).length+2) (hmem : ∀ v∈w::p,v∈s) :
    ∀ v∈w::p,v∈s.erase (pruferMinAbsent s (w::p) hlen) := by
  intro v hv
  exact mem_erase.mpr ⟨fun he => (pruferMinAbsent_spec s (w::p) hlen).2.1 (he ▸ hv),hmem v hv⟩

omit [Fintype V] in
/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferMinAbsent_cons_card (s : Finset V) (w : V) (p : List V)
    (hlen : s.card=(w::p).length+2) :
    (s.erase (pruferMinAbsent s (w::p) hlen)).card=p.length+2 := by
  rw [card_erase_of_mem (pruferMinAbsent_spec s (w::p) hlen).1,hlen,List.length_cons]
  omega

/-- Actual decoder, processing the word head and choosing the least
remaining label absent from the entire current tail. The recursive graph
on the smaller active set is joined to that new leaf. At an empty word,
the two actual remaining labels are joined by their one edge. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
noncomputable def pruferDecode (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s) : PruferTreeOn s :=
  match p with
  | [] => pruferPairTree s (by simpa using hlen)
  | w::q =>
    let r := pruferMinAbsent s (w::q) hlen
    let hr := (pruferMinAbsent_spec s (w::q) hlen).1
    let htail := pruferMinAbsent_cons_mem_erase s w q hlen hmem
    pruferAddLeaf r w hr (htail w (List.mem_cons_self))
      (pruferDecode (s.erase r) q
        (pruferMinAbsent_cons_card s w q hlen) (fun v hv => htail v (List.mem_cons_of_mem _ hv)))

/-- At every true reverse step, the actual rebuilt graph degree equals one
plus the count in the corresponding remaining word. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
theorem pruferDecode_degree (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s) (v : V) (hv : v∈s) :
    pruferDegree (pruferDecode s p hlen hmem).val v=1+p.count v := by
  induction p generalizing s with
  | nil =>
    rw [pruferDecode]
    exact pruferDegree_two _ (by simpa using hlen) v hv
  | cons w q ih =>
    rw [pruferDecode]
    let r := pruferMinAbsent s (w::q) hlen
    let hr := (pruferMinAbsent_spec s (w::q) hlen).1
    let htail := pruferMinAbsent_cons_mem_erase s w q hlen hmem
    let hw := htail w (List.mem_cons_self)
    let hlen' := pruferMinAbsent_cons_card s w q hlen
    let hmem' : ∀ v∈q,v∈s.erase r := fun v hv => htail v (List.mem_cons_of_mem _ hv)
    let t := pruferDecode (s.erase r) q hlen' hmem'
    change pruferDegree (pruferAddLeaf r w hr hw t).val v=1+(w::q).count v
    by_cases he : v=r
    · subst v
      rw [pruferAddLeaf_degree_leaf]
      have hn : r∉w::q := (pruferMinAbsent_spec s (w::q) hlen).2.1
      rw [List.count_eq_zero_of_not_mem hn,add_zero]
    · rw [pruferAddLeaf_degree_other r w hr hw t v he]
      have hd := ih (s.erase r) hlen' hmem' (mem_erase.mpr ⟨he,hv⟩)
      change pruferDegree t.val v=1+q.count v at hd
      rw [hd,List.count_cons]
      by_cases hh : v=w
      · simp [hh]; omega
      · simp [hh,Ne.symm hh]

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferDecode_leaf_iff (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s) (v : V) (hv : v∈s) :
    pruferDegree (pruferDecode s p hlen hmem).val v=1 ↔ v∉p := by
  rw [pruferDecode_degree s p hlen hmem v hv]
  simp [List.count_eq_zero]

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferMinLeaf_eq_of_spec {s : Finset V} (t : PruferTreeOn s) (hs : 2≤s.card)
    (r : V) (hr : r∈s) (hd : pruferDegree t.val r=1)
    (hm : ∀ v∈s, pruferDegree t.val v=1 → r≤v) :
    pruferMinLeaf t hs=r := by
  exact le_antisymm ((pruferMinLeaf_spec t hs).2.2 r hr hd)
    (hm _ (pruferMinLeaf_spec t hs).1 (pruferMinLeaf_spec t hs).2.1)

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferEncode_cons_at {s : Finset V} (t : PruferTreeOn s)
    (hs : 2≤s.card) (hmore : s.card≠2)
    (r w : V) (hr : r∈s) (hd : pruferDegree t.val r=1)
    (hmin : ∀ v∈s, pruferDegree t.val v=1 → r≤v)
    (ha : t.val.Adj r w) :
    pruferEncode s t hs =
      w::pruferEncode (s.erase r) (pruferDeleteLeaf t r hd)
        (by rw [card_erase_of_mem hr]; omega) := by
  have h := pruferMinLeaf_eq_of_spec t hs r hr hd hmin
  subst r
  rw [pruferEncode,dif_neg hmore]
  have hw := (pruferLeafNeighbor_spec hd).2 w ha
  change pruferLeafNeighbor hd :: _=w::_
  rw [←hw]

/-- Reencoding the true decoded tree follows precisely the specified word.
The first selected leaf is the actual least absent label by the true
degree invariant, and deleting it recovers the entire residual graph. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
theorem pruferEncode_decode (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s) :
    pruferEncode s (pruferDecode s p hlen hmem) (by omega)=p := by
  induction p generalizing s with
  | nil =>
    rw [pruferEncode,dif_pos (by simpa using hlen)]
  | cons w q ih =>
    let r := pruferMinAbsent s (w::q) hlen
    let hr := (pruferMinAbsent_spec s (w::q) hlen).1
    let ht := pruferMinAbsent_cons_mem_erase s w q hlen hmem
    let hw := ht w List.mem_cons_self
    let hlen' := pruferMinAbsent_cons_card s w q hlen
    let hmem' : ∀ v∈q,v∈s.erase r := fun v hv => ht v (List.mem_cons_of_mem _ hv)
    let t := pruferDecode (s.erase r) q hlen' hmem'
    let T := pruferAddLeaf r w hr hw t
    have he : pruferDecode s (w::q) hlen hmem=T := by rw [pruferDecode]
    have hd : pruferDegree T.val r=1 := pruferAddLeaf_degree_leaf r w hr hw t
    have hm (v : V) (hv : v∈s) (hh : pruferDegree T.val v=1) : r≤v := by
      apply (pruferMinAbsent_spec s (w::q) hlen).2.2 v hv
      apply (pruferDecode_leaf_iff s (w::q) hlen hmem v hv).mp
      rw [he]; exact hh
    rw [he,pruferEncode_cons_at T _ (by simp [hlen]) r w hr hd hm
      (pruferAddLeaf_edge r w hr hw t)]
    have hdel : pruferDeleteLeaf T r hd=t := pruferAddLeaf_delete r w hr hw t
    rw [hdel]
    exact congrArg (List.cons w) (ih (s.erase r) hlen' hmem')

/-- Actual encoding is injective without using the Cayley cardinal formula:
the degree invariant identifies the same minimum leaf, equality of the
first letter identifies its true neighbor, and recursion identifies the
residual graph; the actual leaf restoration reconstructs the whole graph. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
theorem pruferEncode_injective (s : Finset V) (hs : 2≤s.card)
    (t u : PruferTreeOn s) (he : pruferEncode s t hs=pruferEncode s u hs) : t=u := by
  by_cases htwo : s.card=2
  · exact (pruferPairTree_unique s htwo t).trans (pruferPairTree_unique s htwo u).symm
  · let r := pruferMinLeaf t hs
    let hr := (pruferMinLeaf_spec t hs).1
    let hdt := (pruferMinLeaf_spec t hs).2.1
    let w := pruferLeafNeighbor hdt
    have hdeg (v : V) (hv : v∈s) :
        pruferDegree t.val v=pruferDegree u.val v := by
      rw [(pruferEncode_spec s t hs).2.2 v hv,(pruferEncode_spec s u hs).2.2 v hv,he]
    have hdu : pruferDegree u.val r=1 := (hdeg r hr).symm.trans hdt
    let z := pruferLeafNeighbor hdu
    have hmt : ∀ v∈s, pruferDegree t.val v=1 → r≤v := (pruferMinLeaf_spec t hs).2.2
    have hmu (v : V) (hv : v∈s) (hd : pruferDegree u.val v=1) : r≤v :=
      hmt v hv ((hdeg v hv).trans hd)
    rw [pruferEncode_cons_at t hs htwo r w hr hdt hmt (pruferLeafNeighbor_spec hdt).1,
      pruferEncode_cons_at u hs htwo r z hr hdu hmu (pruferLeafNeighbor_spec hdu).1] at he
    have hn := List.cons.inj he
    have hs' : 2≤(s.erase r).card := by rw [card_erase_of_mem hr]; omega
    have htu := pruferEncode_injective (s.erase r) hs'
      (pruferDeleteLeaf t r hdt) (pruferDeleteLeaf u r hdu) hn.2
    have hw := hn.1
    have ht := pruferDeleteLeaf_add t r hr hdt
    have hu := pruferDeleteLeaf_add u r hr hdu
    apply Subtype.ext
    rw [←ht,←hu]
    change (pruferDeleteLeaf t r hdt).val⊔fromEdgeSet {s(r,w)} =
      (pruferDeleteLeaf u r hdu).val⊔fromEdgeSet {s(r,z)}
    rw [htu,hw]
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hr

/-- The actual decode of the true code recovers the original graph. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
theorem pruferDecode_encode (s : Finset V) (hs : 2≤s.card) (t : PruferTreeOn s) :
    pruferDecode s (pruferEncode s t hs)
      (by have h := (pruferEncode_spec s t hs).1; omega) (pruferEncode_spec s t hs).2.1=t := by
  apply pruferEncode_injective s hs
  exact pruferEncode_decode _ _ _ _

/-- A word on the original ordered labels, represented by its actual List
with exactly n−2 entries. 
Math Workspace anchor: h-8d3afd8dae4843f2
-/
def PruferWord (n : ℕ) := {p : List (Fin n) // p.length=n-2}

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
noncomputable def pruferWordEquiv (n : ℕ) :
    PruferWord n ≃ (Fin (n-2) → Fin n) :=
  Equiv.ofBijective (fun p i => p.val.get (Fin.cast p.property.symm i)) (by
    constructor
    · intro p q h
      apply Subtype.ext
      rw [←List.ofFn_get p.val,←List.ofFn_get q.val]
      have he : p.val.length=q.val.length := p.property.trans q.property.symm
      rw [List.ofFn_congr he]
      congr 1
      funext i
      have hh := congrFun h (Fin.cast q.property i)
      simpa using hh
    · intro f
      refine ⟨⟨List.ofFn f,List.length_ofFn⟩,?_⟩
      funext i
      change (List.ofFn f).get _=f i
      rw [List.get_ofFn]
      simp)

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
noncomputable def pruferDecodeFull (n : ℕ) (hn : 2≤n) (p : PruferWord n) :
    LabelledTree (Fin n) :=
  (pruferTreeUnivEquiv ⟨(⟨0,by omega⟩ : Fin n)⟩).symm
    (pruferDecode univ p.val (by rw [card_univ,Fintype.card_fin,p.property]; omega)
      (fun _ _ => mem_univ _))

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
noncomputable def pruferBijectionList (n : ℕ) (hn : 2≤n) :
    LabelledTree (Fin n) ≃ PruferWord n where
  toFun G := ⟨pruferCode n hn G,pruferCode_length n hn G⟩
  invFun := pruferDecodeFull n hn
  left_inv G := by
    change (pruferTreeUnivEquiv _).symm _=G
    apply (pruferTreeUnivEquiv ⟨(⟨0,by omega⟩ : Fin n)⟩).injective
    rw [Equiv.apply_symm_apply]
    exact pruferDecode_encode _ _ _
  right_inv p := by
    apply Subtype.ext
    change pruferCode n hn (pruferDecodeFull n hn p)=p.val
    unfold pruferCode pruferDecodeFull
    rw [Equiv.apply_symm_apply]
    exact pruferEncode_decode _ _ _ _

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
noncomputable def pruferBijection (n : ℕ) (hn : 2≤n) :
    LabelledTree (Fin n) ≃ (Fin (n-2) → Fin n) :=
  (pruferBijectionList n hn).trans (pruferWordEquiv n)

/-- Math Workspace anchor: h-8d3afd8dae4843f2 -/
theorem pruferBijection_card (n : ℕ) (hn : 2≤n) :
    Nat.card (LabelledTree (Fin n))=n^(n-2) := by
  rw [Nat.card_congr (pruferBijection n hn),Nat.card_fun,Nat.card_fin,Nat.card_fin]

end MathLibrary.AnalyticCombinatorics
