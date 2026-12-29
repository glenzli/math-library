import MathLibrary.AnalyticCombinatorics.PruferDecode

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]

/-- Exact sequence of removed-label/recorded-neighbor pairs and final
two-label set, rather than only the resulting word. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
abbrev PruferTraceData (V : Type) := List (V × V) × Finset V

/-- The actual forward algorithm with its intermediate removals recorded. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
noncomputable def pruferEncodeTrace (s : Finset V) (t : PruferTreeOn s)
    (hs : 2≤s.card) : PruferTraceData V :=
  if h : s.card=2 then ([],s) else
    let r := pruferMinLeaf t hs
    let hd := (pruferMinLeaf_spec t hs).2.1
    let w := pruferLeafNeighbor hd
    let q := pruferEncodeTrace (s.erase r) (pruferDeleteLeaf t r hd)
      (pruferMinLeaf_erase_bound t hs h)
    ((r,w)::q.1,q.2)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (pruferMinLeaf_spec t hs).1

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferEncodeTrace_code (s : Finset V) (t : PruferTreeOn s) (hs : 2≤s.card) :
    (pruferEncodeTrace s t hs).1.map Prod.snd=pruferEncode s t hs := by
  rw [pruferEncodeTrace,pruferEncode]
  split
  · rfl
  · simp only [List.map_cons]
    congr 1
    exact pruferEncodeTrace_code _ _ _
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (pruferMinLeaf_spec t hs).1

/-- The actual inverse algorithm with its removed labels and attached edges
recorded in forward word order. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
noncomputable def pruferDecodeTrace (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s) : PruferTraceData V :=
  match p with
  | [] => ([],s)
  | w::q =>
    let r := pruferMinAbsent s (w::q) hlen
    let ht := pruferMinAbsent_cons_mem_erase s w q hlen hmem
    let t := pruferDecodeTrace (s.erase r) q (pruferMinAbsent_cons_card s w q hlen)
      (fun v hv => ht v (List.mem_cons_of_mem _ hv))
    ((r,w)::t.1,t.2)

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferEncodeTrace_cons_at {s : Finset V} (t : PruferTreeOn s)
    (hs : 2≤s.card) (hmore : s.card≠2)
    (r w : V) (hr : r∈s) (hd : pruferDegree t.val r=1)
    (hm : ∀ v∈s, pruferDegree t.val v=1 → r≤v) (ha : t.val.Adj r w) :
    pruferEncodeTrace s t hs =
      let q := pruferEncodeTrace (s.erase r) (pruferDeleteLeaf t r hd)
        (by rw [card_erase_of_mem hr]; omega)
      ((r,w)::q.1,q.2) := by
  have h := pruferMinLeaf_eq_of_spec t hs r hr hd hm
  subst r
  rw [pruferEncodeTrace,dif_neg hmore]
  have hw := (pruferLeafNeighbor_spec hd).2 w ha
  change ((pruferMinLeaf t hs,pruferLeafNeighbor hd)::_,_)=((pruferMinLeaf t hs,w)::_,_)
  rw [←hw]

/-- Equality of complete true forward and inverse traces, not just words. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
theorem pruferTrace_encode_decode (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s) :
    pruferEncodeTrace s (pruferDecode s p hlen hmem) (by omega)=
      pruferDecodeTrace s p hlen hmem := by
  induction p generalizing s with
  | nil =>
    rw [pruferEncodeTrace,dif_pos (by simpa using hlen),pruferDecodeTrace]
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
    rw [he,pruferEncodeTrace_cons_at T _ (by simp [hlen]) r w hr hd hm
      (pruferAddLeaf_edge r w hr hw t)]
    have hdel : pruferDeleteLeaf T r hd=t := pruferAddLeaf_delete r w hr hw t
    rw [hdel,pruferDecodeTrace]
    change ((r,w)::(pruferEncodeTrace (s.erase r) t _).1,(pruferEncodeTrace (s.erase r) t _).2) =
      ((r,w)::(pruferDecodeTrace (s.erase r) q hlen' hmem').1,
        (pruferDecodeTrace (s.erase r) q hlen' hmem').2)
    rw [ih (s.erase r) hlen' hmem']

/-- Actual entire graph associated to the trace: the final pair tree
and every undirected edge recorded at a removal step. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
def pruferTraceGraph (trace : PruferTraceData V) : SimpleGraph V :=
  pruferPairGraph trace.2 ⊔ fromEdgeSet {e | e∈trace.1.map (fun x => s(x.1,x.2))}

omit [Fintype V] [LinearOrder V] in
/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferTraceGraph_cons (r w : V) (tr : PruferTraceData V) :
    pruferTraceGraph ((r,w)::tr.1,tr.2)=pruferTraceGraph tr⊔fromEdgeSet {s(r,w)} := by
  unfold pruferTraceGraph
  have he : {e : Sym2 V | e∈((r,w)::tr.1).map (fun x => s(x.1,x.2))} =
      {e : Sym2 V | e∈tr.1.map (fun x => s(x.1,x.2))} ∪ {s(r,w)} := by
    ext e; simp
  change pruferPairGraph tr.2 ⊔ fromEdgeSet
    {e | e∈((r,w)::tr.1).map (fun x => s(x.1,x.2))} =
      pruferPairGraph tr.2 ⊔ fromEdgeSet {e | e∈tr.1.map (fun x => s(x.1,x.2))} ⊔ _
  rw [he,fromEdgeSet_union,←sup_assoc]

omit [Fintype V] in
/-- The recorded trace exactly reconstructs the actual graph, including
every original label and all its edges. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
theorem pruferDecodeTrace_graph (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s) :
    (pruferDecode s p hlen hmem).val=pruferTraceGraph (pruferDecodeTrace s p hlen hmem) := by
  induction p generalizing s with
  | nil =>
    rw [pruferDecode,pruferDecodeTrace]
    change pruferPairGraph s=pruferTraceGraph ([],s)
    simp [pruferTraceGraph]
  | cons w q ih =>
    rw [pruferDecode,pruferDecodeTrace]
    let r := pruferMinAbsent s (w::q) hlen
    let hlen' := pruferMinAbsent_cons_card s w q hlen
    let ht := pruferMinAbsent_cons_mem_erase s w q hlen hmem
    let hmem' : ∀ v∈q,v∈s.erase r := fun v hv => ht v (List.mem_cons_of_mem _ hv)
    change (pruferDecode (s.erase r) q hlen' hmem').val⊔fromEdgeSet {s(r,w)} =
      pruferTraceGraph ((r,w)::(pruferDecodeTrace (s.erase r) q hlen' hmem').1,
        (pruferDecodeTrace (s.erase r) q hlen' hmem').2)
    rw [pruferTraceGraph_cons,ih (s.erase r) hlen' hmem']

/-- Explicit finite certificate of a claimed stepwise removal order:
each selected vertex must actually be active, absent from the current
word, and least among all such active labels. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
def pruferRemovalCert : Finset V → List V → List V → Prop
  | _,[],[] => True
  | s,w::q,r::rs => r∈s ∧ r∉w::q ∧
      (∀ v∈s,v∉w::q → r≤v) ∧ pruferRemovalCert (s.erase r) q rs
  | _,_,_ => False

omit [Fintype V] in
/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferMinAbsent_eq_of_spec (s : Finset V) (p : List V)
    (hlen : s.card=p.length+2) (r : V) (hr : r∈s) (hp : r∉p)
    (hm : ∀ v∈s,v∉p → r≤v) :
    pruferMinAbsent s p hlen=r := by
  exact le_antisymm ((pruferMinAbsent_spec s p hlen).2.2 r hr hp)
    (hm _ (pruferMinAbsent_spec s p hlen).1 (pruferMinAbsent_spec s p hlen).2.1)

omit [Fintype V] in
/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferDecodeTrace_cert (s : Finset V) (p rs : List V)
    (hlen : s.card=p.length+2) (hmem : ∀ v∈p,v∈s)
    (hcert : pruferRemovalCert s p rs) :
    pruferDecodeTrace s p hlen hmem=(rs.zip p,s\rs.toFinset) := by
  induction p generalizing s rs with
  | nil =>
    cases rs with
    | nil => simp [pruferDecodeTrace]
    | cons r rs => exact False.elim hcert
  | cons w q ih =>
    cases rs with
    | nil => exact False.elim hcert
    | cons r rs =>
      have h := pruferMinAbsent_eq_of_spec s (w::q) hlen r hcert.1 hcert.2.1 hcert.2.2.1
      subst r
      rw [pruferDecodeTrace]
      let r := pruferMinAbsent s (w::q) hlen
      let hlen' := pruferMinAbsent_cons_card s w q hlen
      let ht := pruferMinAbsent_cons_mem_erase s w q hlen hmem
      let hmem' : ∀ v∈q,v∈s.erase r := fun v hv => ht v (List.mem_cons_of_mem _ hv)
      change ((r,w)::(pruferDecodeTrace (s.erase r) q hlen' hmem').1,
        (pruferDecodeTrace (s.erase r) q hlen' hmem').2) =
          ((r::rs).zip (w::q),s\(r::rs).toFinset)
      rw [ih (s.erase r) rs hlen' hmem' hcert.2.2.2]
      simp only [List.zip_cons_cons,List.toFinset_cons]
      congr 1
      ext v
      simp [and_assoc,and_left_comm]

/-- On the full natural label set (represented by Fin n), the actual
forward trace is the true encoder trace on that original graph. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
noncomputable def pruferFullTrace (n : ℕ) (hn : 2≤n) (t : LabelledTree (Fin n)) :
    PruferTraceData (Fin n) :=
  pruferEncodeTrace univ (pruferTreeUnivEquiv ⟨⟨0,by omega⟩⟩ t) (by simpa using hn)

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferFullTrace_decode (n : ℕ) (hn : 2≤n) (p : PruferWord n) :
    pruferFullTrace n hn (pruferDecodeFull n hn p) =
      pruferDecodeTrace univ p.val (by rw [card_univ,Fintype.card_fin,p.property]; omega)
        (fun _ _ => mem_univ _) := by
  unfold pruferFullTrace pruferDecodeFull
  rw [Equiv.apply_symm_apply]
  exact pruferTrace_encode_decode _ _ _ _

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferFullTrace_graph (n : ℕ) (hn : 2≤n) (p : PruferWord n) :
    (pruferDecodeFull n hn p).val=pruferTraceGraph (pruferFullTrace n hn (pruferDecodeFull n hn p)) := by
  rw [pruferFullTrace_decode]
  exact pruferDecodeTrace_graph _ _ _ _

/-- Example 9.4: [4] path 12,23,34, with labels shifted by one in Fin 4. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
def pruferPathWord : PruferWord 4 := ⟨[1,2],rfl⟩
/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
noncomputable def pruferPathTree : LabelledTree (Fin 4) := pruferDecodeFull 4 (by decide) pruferPathWord

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferPathCert : pruferRemovalCert (univ : Finset (Fin 4)) [1,2] [0,1] := by
  simp only [pruferRemovalCert]
  decide

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferPathTrace :
    pruferFullTrace 4 (by decide) pruferPathTree=([(0,1),(1,2)],{2,3}) := by
  rw [pruferPathTree,pruferFullTrace_decode]
  have h := pruferDecodeTrace_cert (univ : Finset (Fin 4)) [1,2] [0,1] (by decide)
    (fun _ _ => mem_univ _) pruferPathCert
  simpa [pruferPathWord] using h

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferPathEdges :
    pruferPathTree.val=fromEdgeSet ({s((0:Fin 4),1),s(1,2),s(2,3)} : Set (Sym2 (Fin 4))) := by
  rw [pruferPathTree,pruferFullTrace_graph,←pruferPathTree,pruferPathTrace,pruferTraceGraph]
  change pruferPairGraph ({2,3}:Finset (Fin 4))⊔fromEdgeSet
    {e | e∈([(0,1),(1,2)] : List (Fin 4 × Fin 4)).map (fun x => s(x.1,x.2))} = _
  rw [pruferPairGraph_eq_edge 2 3 (by decide),←fromEdgeSet_union]
  congr 1
  ext e
  simp [or_assoc,or_comm]

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferPathCode : pruferCode 4 (by decide) pruferPathTree=[1,2] := by
  exact pruferEncode_decode _ _ _ _

/-- The second example: word (2,2) gives the three-edge star at original label 2. 
Math Workspace anchor: h-88f1f6ece6975bd5
-/
def pruferStarWord : PruferWord 4 := ⟨[1,1],rfl⟩
/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
noncomputable def pruferStarTree : LabelledTree (Fin 4) := pruferDecodeFull 4 (by decide) pruferStarWord

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferStarCert : pruferRemovalCert (univ : Finset (Fin 4)) [1,1] [0,2] := by
  simp only [pruferRemovalCert]
  decide

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferStarTrace :
    pruferFullTrace 4 (by decide) pruferStarTree=([(0,1),(2,1)],{1,3}) := by
  rw [pruferStarTree,pruferFullTrace_decode]
  have h := pruferDecodeTrace_cert (univ : Finset (Fin 4)) [1,1] [0,2] (by decide)
    (fun _ _ => mem_univ _) pruferStarCert
  simpa [pruferStarWord] using h

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferStarEdges :
    pruferStarTree.val=fromEdgeSet ({s((0:Fin 4),1),s(2,1),s(1,3)} : Set (Sym2 (Fin 4))) := by
  rw [pruferStarTree,pruferFullTrace_graph,←pruferStarTree,pruferStarTrace,pruferTraceGraph]
  change pruferPairGraph ({1,3}:Finset (Fin 4))⊔fromEdgeSet
    {e | e∈([(0,1),(2,1)] : List (Fin 4 × Fin 4)).map (fun x => s(x.1,x.2))} = _
  rw [pruferPairGraph_eq_edge 1 3 (by decide),←fromEdgeSet_union]
  congr 1
  ext e
  simp [or_left_comm,or_comm]

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferStarCode : pruferCode 4 (by decide) pruferStarTree=[1,1] := by
  exact pruferEncode_decode _ _ _ _

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferPathStarDistinct : pruferPathTree≠pruferStarTree := by
  intro h
  have he := congrArg (pruferCode 4 (by decide)) h
  rw [pruferPathCode,pruferStarCode] at he
  exact (by decide : ([1,2]:List (Fin 4))≠[1,1]) he

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferStarDegree (v : Fin 4) :
    pruferDegree pruferStarTree.val v=if v=1 then 3 else 1 := by
  change pruferDegree (pruferDecode (univ : Finset (Fin 4)) [1,1] (by decide) (fun _ _ => mem_univ _)).val v=_
  rw [pruferDecode_degree _ _ _ _ v (mem_univ _)]
  fin_cases v <;> decide

/-- Exercise 9.1: six-label tree with edges 12,23,24,45,46. 
Math Workspace anchor: h-8c16c964e16aca83
-/
def pruferSixWord : PruferWord 6 := ⟨[1,1,3,3],rfl⟩
/-- Math Workspace anchor: h-8c16c964e16aca83 -/
noncomputable def pruferSixTree : LabelledTree (Fin 6) := pruferDecodeFull 6 (by decide) pruferSixWord

/-- Math Workspace anchor: h-8c16c964e16aca83 -/
theorem pruferSixCert : pruferRemovalCert (univ : Finset (Fin 6)) [1,1,3,3] [0,2,1,4] := by
  simp only [pruferRemovalCert]
  refine ⟨by decide,by decide,?_,by decide,by decide,?_,by decide,by decide,?_,by decide,by decide,?_,trivial⟩
  all_goals intro v hv hp; fin_cases v <;> first | decide | (simp_all)

/-- Math Workspace anchor: h-8c16c964e16aca83 -/
theorem pruferSixTrace :
    pruferFullTrace 6 (by decide) pruferSixTree=([(0,1),(2,1),(1,3),(4,3)],{3,5}) := by
  rw [pruferSixTree,pruferFullTrace_decode]
  have h := pruferDecodeTrace_cert (univ : Finset (Fin 6)) [1,1,3,3] [0,2,1,4] (by decide)
    (fun _ _ => mem_univ _) pruferSixCert
  simpa [pruferSixWord] using h

/-- Math Workspace anchor: h-8c16c964e16aca83 -/
theorem pruferSixEdges :
    pruferSixTree.val=fromEdgeSet ({s((0:Fin 6),1),s(2,1),s(1,3),s(4,3),s(3,5)} :
      Set (Sym2 (Fin 6))) := by
  rw [pruferSixTree,pruferFullTrace_graph,←pruferSixTree,pruferSixTrace,pruferTraceGraph]
  change pruferPairGraph ({3,5}:Finset (Fin 6))⊔fromEdgeSet
    {e | e∈([(0,1),(2,1),(1,3),(4,3)] : List (Fin 6 × Fin 6)).map (fun x => s(x.1,x.2))} = _
  rw [pruferPairGraph_eq_edge 3 5 (by decide),←fromEdgeSet_union]
  congr 1
  ext e
  simp [or_left_comm,or_comm]

/-- Math Workspace anchor: h-8c16c964e16aca83 -/
theorem pruferSixCode : pruferCode 6 (by decide) pruferSixTree=[1,1,3,3] := by
  exact pruferEncode_decode _ _ _ _

/-- Math Workspace anchor: h-8c16c964e16aca83 -/
theorem pruferSixDegree (v : Fin 6) :
    pruferDegree pruferSixTree.val v=if v=1 ∨ v=3 then 3 else 1 := by
  change pruferDegree (pruferDecode (univ : Finset (Fin 6)) [1,1,3,3] (by decide) (fun _ _ => mem_univ _)).val v=_
  rw [pruferDecode_degree _ _ _ _ v (mem_univ _)]
  fin_cases v <;> decide

/-- Direct check of the stated degrees from the actual five given edges,
independent of the occurrence-count calculation. 
Math Workspace anchor: h-8c16c964e16aca83
-/
theorem pruferSixDegree_fromEdges (v : Fin 6) :
    pruferDegree pruferSixTree.val v=if v=1 ∨ v=3 then 3 else 1 := by
  rw [pruferSixEdges,pruferDegree,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,fromEdgeSet_adj,
    Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.eq_iff]
  fin_cases v <;> norm_num [Fin.ext_iff,Fin.val_succ]

/-- Math Workspace anchor: h-88f1f6ece6975bd5 -/
theorem pruferStarDegree_fromEdges (v : Fin 4) :
    pruferDegree pruferStarTree.val v=if v=1 then 3 else 1 := by
  rw [pruferStarEdges,pruferDegree,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,fromEdgeSet_adj,
    Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.eq_iff]
  fin_cases v <;> norm_num [Fin.ext_iff,Fin.val_succ]

end MathLibrary.AnalyticCombinatorics
