import MathLibrary.AnalyticCombinatorics.PruferTrace
import Mathlib.Algebra.MvPolynomial.Coeff

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical

/-- Only this local finite enumeration of actual trees is used for sums. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
@[implicit_reducible] noncomputable def pruferFintype (n : ℕ) : Fintype (LabelledTree (Fin n)) := by
  letI := labelledTree_finite (Fin n)
  exact Fintype.ofFinite _

attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem pruferList_weight {α R : Type} [Fintype α] [DecidableEq α] [CommMonoid R]
    (p : List α) (x : α → R) :
    ∏ v, x v ^ p.count v = (p.map x).prod := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have he (v : α) : (a::p).count v=p.count v+(if v=a then 1 else 0) := by
      by_cases h : v=a
      · simp [h]
      · simp [h,Ne.symm h]
    simp_rw [he,pow_add,Finset.prod_mul_distrib,ih]
    have hprod : ∏ v, x v ^ (if v=a then 1 else 0)=x a := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro v _ h
        simp [h]
      · simp
    rw [hprod,List.map_cons,List.prod_cons,mul_comm]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem pruferWord_weight {R : Type} [CommMonoid R] (n : ℕ)
    (p : PruferWord n) (x : Fin n → R) :
    (p.val.map x).prod=∏ i, x (pruferWordEquiv n p i) := by
  have hl : List.ofFn (pruferWordEquiv n p)=p.val := by
    change List.ofFn (fun i : Fin (n-2) => p.val.get (Fin.cast p.property.symm i))=p.val
    rw [←List.ofFn_congr p.property p.val.get,List.ofFn_get]
  rw [←List.prod_ofFn,List.ofFn_comp',hl]

/-- The actual weighted Cayley identity over any commutative semiring.
The sum runs over genuine labelled trees, and each variable exponent
is its actual graph degree minus one. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem prufer_weighted_identity {R : Type} [CommSemiring R]
    (n : ℕ) (hn : 2≤n) (x : Fin n → R) :
    ∑ t : LabelledTree (Fin n), ∏ v : Fin n, x v^(t.val.degree v-1) =
      (∑ v : Fin n, x v)^(n-2) := by
  have ht (t : LabelledTree (Fin n)) :
      (∏ v : Fin n, x v^(t.val.degree v-1)) =
        ∏ i : Fin (n-2), x (pruferBijection n hn t i) := by
    simp_rw [←pruferCode_occurrence n hn t]
    rw [pruferList_weight]
    exact pruferWord_weight n (pruferBijectionList n hn t) x
  simp_rw [ht]
  calc
    _ = ∑ f : Fin (n-2) → Fin n, ∏ i, x (f i) :=
      (pruferBijection n hn).sum_comp (fun f => ∏ i, x (f i))
    _ = _ := by simpa using (Finset.sum_pow' (univ : Finset (Fin n)) x (n-2)).symm

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem prufer_actualDegree_pos (n : ℕ) (hn : 2≤n)
    (t : LabelledTree (Fin n)) (v : Fin n) : 0<t.val.degree v := by
  have h := (pruferEncode_spec univ
    (pruferTreeUnivEquiv ⟨(⟨0,by omega⟩ : Fin n)⟩ t)
    (by simpa using hn)).2.2 v (mem_univ _)
  change pruferDegree t.val v=1+_ at h
  rw [pruferDegree_eq_degree] at h
  omega

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem prufer_actualDegree_exponent_sum (n : ℕ) (hn : 2≤n)
    (t : LabelledTree (Fin n)) : ∑ v : Fin n, (t.val.degree v-1)=n-2 := by
  simp_rw [←pruferCode_occurrence n hn t]
  have h := Multiset.sum_count_eq_card (s:=univ)
    (m:=(pruferCode n hn t : Multiset (Fin n))) (by simp)
  simp only [Multiset.coe_count,Multiset.coe_card] at h
  rw [h,pruferCode_length]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem prufer_actualDegree_sum (n : ℕ) (hn : 2≤n)
    (t : LabelledTree (Fin n)) : ∑ v : Fin n, t.val.degree v=2*n-2 := by
  have h (v : Fin n) : t.val.degree v=(t.val.degree v-1)+1 :=
    (Nat.sub_add_cancel (prufer_actualDegree_pos n hn t v)).symm
  calc
    _ = ∑ v : Fin n, ((t.val.degree v-1)+1) := Finset.sum_congr rfl (fun v _ => h v)
    _ = n-2+n := by rw [Finset.sum_add_distrib,prufer_actualDegree_exponent_sum n hn t]; simp
    _ = _ := by omega

/-- Actual degree fiber, not a multinomial number defined as a count. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
def PruferDegreeFiber (n : ℕ) (d : Fin n → ℕ) :=
  {t : LabelledTree (Fin n) // ∀ v, t.val.degree v=d v}

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
noncomputable def pruferDegreeCount (n : ℕ) (d : Fin n → ℕ) : ℕ :=
  Nat.card (PruferDegreeFiber n d)

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
noncomputable def pruferExponent (n : ℕ) (d : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.indicator univ (fun i _ => d i-1)

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem pruferExponent_apply (n : ℕ) (d : Fin n → ℕ) (v : Fin n) :
    pruferExponent n d v=d v-1 := by simp [pruferExponent]

/-- Extract the coefficient of the actual product of variables. Positivity
of degrees in a genuine tree and of all requested degrees makes equality
of degree-minus-one exponents exactly the original degree condition. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem prufer_degree_coefficient (n : ℕ) (hn : 2≤n) (d : Fin n → ℕ)
    (hd : ∀ v, 0<d v) :
    MvPolynomial.coeff (pruferExponent n d)
      (∑ t : LabelledTree (Fin n),
        ∏ v : Fin n, (MvPolynomial.X v : MvPolynomial (Fin n) ℕ)^(t.val.degree v-1)) =
      pruferDegreeCount n d := by
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_prod_X_pow]
  have he (t : LabelledTree (Fin n)) :
      pruferExponent n d=Finsupp.indicator univ (fun i _ => t.val.degree i-1) ↔
        ∀ v, t.val.degree v=d v := by
    constructor
    · intro h v
      have hh := DFunLike.congr_fun h v
      simp [pruferExponent] at hh
      have hp := prufer_actualDegree_pos n hn t v
      have hq := hd v
      omega
    · intro h
      ext v
      simp [pruferExponent,h]
  simp_rw [he]
  rw [pruferDegreeCount]
  unfold PruferDegreeFiber
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem prufer_exponent_sum (n : ℕ) (d : Fin n → ℕ) :
    (pruferExponent n d).sum (fun _ m => m)=∑ v : Fin n,(d v-1) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [pruferExponent_apply]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem prufer_degree_formula (n : ℕ) (hn : 2≤n) (d : Fin n → ℕ)
    (hd : ∀ v, 0<d v) (hs : ∑ v, d v=2*n-2) :
    pruferDegreeCount n d=(n-2).factorial/(∏ v, (d v-1).factorial) := by
  have hsum : (∑ v : Fin n,(d v-1))=n-2 := by
    have he : (∑ v : Fin n,d v)=(∑ v : Fin n,(d v-1))+n := by
      calc
        _ = ∑ v : Fin n, ((d v-1)+1) := sum_congr rfl (fun v _ => (Nat.sub_add_cancel (hd v)).symm)
        _ = _ := by rw [sum_add_distrib]; simp
    omega
  rw [←prufer_degree_coefficient n hn d hd,prufer_weighted_identity n hn (fun v => (MvPolynomial.X v : MvPolynomial (Fin n) ℕ)),
    MvPolynomial.coeff_sum_X_pow_of_fintype,prufer_exponent_sum,if_pos hsum]
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),Nat.multinomial]
  simp [pruferExponent_apply,hsum]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem prufer_degree_invalid (n : ℕ) (hn : 2≤n) (d : Fin n → ℕ)
    (h : (∃ v,d v=0) ∨ (∑ v,d v)≠2*n-2) :
    pruferDegreeCount n d=0 := by
  letI : IsEmpty (PruferDegreeFiber n d) := ⟨fun t => by
    rcases h with ⟨v,hv⟩|hs
    · have hp := prufer_actualDegree_pos n hn t.val v
      rw [t.property v,hv] at hp
      exact (Nat.lt_irrefl 0 hp)
    · exact hs (by simpa only [t.property] using prufer_actualDegree_sum n hn t.val)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem prufer_degree_two_boundary (d : Fin 2 → ℕ) (hd : ∀ v,d v=1) :
    pruferDegreeCount 2 d=1 := by
  rw [prufer_degree_formula 2 (by decide) d (by simp [hd]) (by simp [hd])]
  simp [hd]

/-- The exact six-label degree profile of exercise 9.2, zero-based label
representation: degrees 3,2,2,1,1,1. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
def pruferSixSpecifiedDegree (v : Fin 6) : ℕ :=
  if v=0 then 3 else if v=1 ∨ v=2 then 2 else 1

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem pruferSixSpecifiedDegree_total :
    pruferDegreeCount 6 pruferSixSpecifiedDegree=12 := by
  rw [prufer_degree_formula 6 (by decide) pruferSixSpecifiedDegree
    (by intro v; fin_cases v <;> decide) (by decide)]
  decide


/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
abbrev SixSpecifiedTree := PruferDegreeFiber 6 pruferSixSpecifiedDegree

/-- The three original leaf labels are 4,5,6 (Fin indices 3,4,5). 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem sixSpecified_leaf (t : SixSpecifiedTree) (v : Fin 6) (hv : 3≤v.val) :
    pruferDegree t.val.val v=1 := by
  rw [pruferDegree_eq_degree,t.property v,pruferSixSpecifiedDegree]
  have h0 : v≠0 := by intro h; subst v; omega
  have h1 : v≠1 := by intro h; subst v; omega
  have h2 : v≠2 := by intro h; subst v; omega
  simp [h0,h1,h2]

/-- Actual paths between two non-leaf labels remain entirely within those
three labels. Each genuine degree-one vertex cannot be an internal point
of an actual simple path. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem sixSpecified_internal_path (t : SixSpecifiedTree) (a b : Fin 6)
    (ha : a.val<3) (hb : b.val<3) :
    ∃ p : t.val.val.Walk a b, p.IsPath ∧ ∀ v∈p.support,v.val<3 := by
  let p := (t.val.property.connected a b).some.toPath
  refine ⟨p.val,p.property,?_⟩
  intro v hv
  by_contra h
  have hd := sixSpecified_leaf t v (by omega)
  have ha' : a≠v := by intro he; rw [he] at ha; omega
  have hb' : b≠v := by intro he; rw [he] at hb; omega
  exact prufer_leaf_path_avoids v (pruferLeafNeighbor hd) (pruferLeafNeighbor_spec hd).2
    p.val p.property ha' hb' hv

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixSpecified_internal_isTree (t : SixSpecifiedTree) :
    (t.val.val.induce {v : Fin 6 | v.val<3}).IsTree := by
  refine ⟨?_,t.val.property.isAcyclic.induce _⟩
  letI : Nonempty ↥({v : Fin 6 | v.val<3} : Set (Fin 6)) := ⟨⟨0,by decide⟩⟩
  apply Connected.mk
  intro a b
  obtain ⟨p,_,hp⟩ := sixSpecified_internal_path t a.val b.val a.property b.property
  exact (p.induce {v : Fin 6 | v.val<3} hp).reachable

/-- No two true leaf labels are adjacent in this six-label connected tree:
the unique path from the first leaf to label 1 would have to pass
through the second degree-one leaf as an internal vertex. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem sixSpecified_no_leaf_edge (t : SixSpecifiedTree) (a b : Fin 6)
    (ha : 3≤a.val) (hb : 3≤b.val) : ¬t.val.val.Adj a b := by
  intro h
  have hda := sixSpecified_leaf t a ha
  have hdb := sixSpecified_leaf t b hb
  have hane : a≠0 := by intro he; rw [he] at ha; omega
  have hbne : b≠0 := by intro he; rw [he] at hb; omega
  let p := (t.val.property.connected a 0).some.toPath
  have hn : b∉p.val.support := prufer_leaf_path_avoids b (pruferLeafNeighbor hdb)
    (pruferLeafNeighbor_spec hdb).2 p.val p.property h.ne hbne.symm
  obtain ⟨c,hac,q,hq⟩ := (Walk.not_nil_iff.mp (Walk.not_nil_of_ne hane : ¬p.val.Nil))
  have hc : c=b := ((pruferLeafNeighbor_spec hda).2 _ hac).trans
    ((pruferLeafNeighbor_spec hda).2 _ h).symm
  apply hn
  rw [hq,Walk.support_cons,←hc]
  exact List.mem_cons_of_mem _ q.start_mem_support

/-- Missing the original edge 12 forces the three non-leaf vertices to
form precisely the path 1-3-2. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem sixSpecified_no12_internal (t : SixSpecifiedTree)
    (hm : ¬t.val.val.Adj 0 1) :
    t.val.val.Adj 0 2 ∧ t.val.val.Adj 1 2 := by
  have hstep (a b : Fin 6) (ha : a.val<3) (hb : b.val<3)
      (hne : a≠b) (hn : ¬t.val.val.Adj a b) :
      ∃ c : Fin 6, c.val<3 ∧ t.val.val.Adj a c ∧ c≠b := by
    obtain ⟨p,hp,hall⟩ := sixSpecified_internal_path t a b ha hb
    obtain ⟨c,h,q,he⟩ := Walk.not_nil_iff.mp (Walk.not_nil_of_ne hne : ¬p.Nil)
    refine ⟨c,hall c (he.symm ▸ List.mem_cons_of_mem _ q.start_mem_support),h,?_⟩
    intro hc
    exact hn (hc ▸ h)
  obtain ⟨c,hc,hac,hcb⟩ := hstep 0 1 (by decide) (by decide) (by decide) hm
  have hc0 : c≠0 := hac.ne.symm
  have hce : c=2 := by
    fin_cases c <;> simp_all
  obtain ⟨c',hc',hac',hcb'⟩ := hstep 1 0 (by decide) (by decide) (by decide) (fun h => hm h.symm)
  have hc1 : c'≠1 := hac'.ne.symm
  have hce' : c'=2 := by
    fin_cases c' <;> simp_all
  exact ⟨hce ▸ hac,hce' ▸ hac'⟩

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixSpecified_no12_center_neighbors (t : SixSpecifiedTree)
    (hm : ¬t.val.val.Adj 0 1) :
    t.val.val.neighborFinset 2=({0,1}:Finset (Fin 6)) := by
  have he := sixSpecified_no12_internal t hm
  have hsub : ({0,1}:Finset (Fin 6))⊆t.val.val.neighborFinset 2 := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact (mem_neighborFinset _ _ _).mpr he.1.symm
    · rw [mem_singleton] at hx
      subst x
      exact (mem_neighborFinset _ _ _).mpr he.2.symm
  have hc : (t.val.val.neighborFinset 2).card=2 := by
    rw [card_neighborFinset_eq_degree,t.property 2]
    decide
  exact (eq_of_subset_of_card_le hsub (by rw [hc]; decide)).symm

/-- Original label 2 must choose exactly one of the three original leaves
as its extra neighbor; the two other leaves are forced onto label 1. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem sixSpecified_no12_unique_leaf (t : SixSpecifiedTree)
    (hm : ¬t.val.val.Adj 0 1) :
    ∃ l : Fin 6, 3≤l.val ∧
      t.val.val.neighborFinset 1=({2,l}:Finset (Fin 6)) := by
  have he := sixSpecified_no12_internal t hm
  let N := t.val.val.neighborFinset 1
  have h2 : (2:Fin 6)∈N := (mem_neighborFinset _ _ _).mpr he.2
  have hc : N.card=2 := by
    change (t.val.val.neighborFinset 1).card=2
    rw [card_neighborFinset_eq_degree,t.property 1]
    decide
  have hce : (N.erase 2).card=1 := by rw [card_erase_of_mem h2,hc]
  obtain ⟨l,hl⟩ := card_eq_one.mp hce
  have hN : N=({2,l}:Finset (Fin 6)) := by
    rw [←insert_erase h2,hl]
  have hle : l∈N.erase 2 := hl.symm ▸ mem_singleton_self l
  have hl2 : l≠2 := (mem_erase.mp hle).1
  have hlAdj : t.val.val.Adj 1 l := (mem_neighborFinset _ _ _).mp (mem_of_mem_erase hle)
  have hl0 : l≠0 := fun h => hm (h ▸ hlAdj.symm)
  have hl1 : l≠1 := hlAdj.ne.symm
  have hleaf : 3≤l.val := by
    fin_cases l <;> simp_all
  exact ⟨l,hleaf,hN⟩

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixSpecified_no12_leaf_assignment (t : SixSpecifiedTree)
    (hm : ¬t.val.val.Adj 0 1) (l : Fin 6) (_hl : 3≤l.val)
    (hN : t.val.val.neighborFinset 1=({2,l}:Finset (Fin 6)))
    (v : Fin 6) (hv : 3≤v.val) :
    (t.val.val.Adj v 1 ↔ v=l) ∧ (t.val.val.Adj v 0 ↔ v≠l) := by
  let G := t.val.val
  have hv2 : v≠2 := by intro h; rw [h] at hv; omega
  have hv0 : v≠0 := by intro h; rw [h] at hv; omega
  have hv1 : v≠1 := by intro h; rw [h] at hv; omega
  have h1 : G.Adj v 1 ↔ v=l := by
    rw [G.adj_comm,←mem_neighborFinset,hN,mem_insert,mem_singleton]
    simp [hv2]
  have h2 : ¬G.Adj v 2 := by
    rw [G.adj_comm,←mem_neighborFinset,sixSpecified_no12_center_neighbors t hm,mem_insert,mem_singleton]
    simp [hv0,hv1]
  obtain ⟨w,hw,huniq⟩ := (pruferDegree_one_iff G v).mp (sixSpecified_leaf t v hv)
  have hwInternal : w.val<3 := by
    by_contra hh
    exact sixSpecified_no_leaf_edge t v w hv (by omega) hw
  refine ⟨h1,?_⟩
  constructor
  · intro ha he
    have h := h1.mpr he
    have hh : (0:Fin 6)=1 := (huniq 0 ha).trans (huniq 1 h).symm
    exact (by decide : (0:Fin 6)≠1) hh
  · intro hne
    have hw0 : w=0 := by
      have hw1 : w≠1 := fun he => hne (h1.mp (he ▸ hw))
      have hw2 : w≠2 := fun he => h2 (he ▸ hw)
      fin_cases w <;> simp_all
    exact hw0 ▸ hw

/-- The actual candidate graph for a specified single leaf l attached to
original label 2. Its remaining two leaves attach to original label 1. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
def sixMissingGraph (l : Fin 6) : SimpleGraph (Fin 6) where
  Adj a b := (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨
    (3≤a.val ∧ b=(if a=l then 1 else 0)) ∨
    (3≤b.val ∧ a=(if b=l then 1 else 0))
  symm _ _ h := by rcases h with h|h|h|h|h|h <;> aesop
  loopless := ⟨fun a h => by
    rcases h with h|h|h|h|h|h
    all_goals first
      | (have hh := h.1.symm.trans h.2; exact (by decide : (0:Fin 6)≠2) hh)
      | (have hh := h.2.symm.trans h.1; exact (by decide : (0:Fin 6)≠2) hh)
      | (have hh := h.1.symm.trans h.2; exact (by decide : (1:Fin 6)≠2) hh)
      | (have hh := h.2.symm.trans h.1; exact (by decide : (1:Fin 6)≠2) hh)
      | (by_cases he : a=l <;> simp [he] at h <;> omega)⟩

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixSpecified_no12_graph_classification (t : SixSpecifiedTree)
    (hm : ¬t.val.val.Adj 0 1) (l : Fin 6) (hl : 3≤l.val)
    (hN : t.val.val.neighborFinset 1=({2,l}:Finset (Fin 6))) :
    t.val.val=sixMissingGraph l := by
  let G := t.val.val
  have he := sixSpecified_no12_internal t hm
  have hc := sixSpecified_no12_center_neighbors t hm
  have hcenter (v : Fin 6) (hv : 3≤v.val) : ¬G.Adj v 2 := by
    have hv0 : v≠0 := by intro h; subst v; omega
    have hv1 : v≠1 := by intro h; subst v; omega
    rw [G.adj_comm,←mem_neighborFinset,hc,mem_insert,mem_singleton]
    simp [hv0,hv1]
  have hauth (v : Fin 6) (hv : 3≤v.val) (a : Fin 6) :
      G.Adj v a ↔ a=(if v=l then 1 else 0) := by
    have h := sixSpecified_no12_leaf_assignment t hm l hl hN v hv
    fin_cases a
    · simpa [eq_comm] using h.2
    · simpa [eq_comm] using h.1
    · by_cases heq : v=l
      · rw [if_pos heq]; exact iff_of_false (hcenter v hv) (by decide)
      · rw [if_neg heq]; exact iff_of_false (hcenter v hv) (by decide)
    · have hh : ¬G.Adj v 3 := sixSpecified_no_leaf_edge t v 3 hv (by decide)
      by_cases heq : v=l
      · rw [if_pos heq]; exact iff_of_false hh (by decide)
      · rw [if_neg heq]; exact iff_of_false hh (by decide)
    · have hh : ¬G.Adj v 4 := sixSpecified_no_leaf_edge t v 4 hv (by decide)
      by_cases heq : v=l
      · rw [if_pos heq]; exact iff_of_false hh (by decide)
      · rw [if_neg heq]; exact iff_of_false hh (by decide)
    · have hh : ¬G.Adj v 5 := sixSpecified_no_leaf_edge t v 5 hv (by decide)
      by_cases heq : v=l
      · rw [if_pos heq]; exact iff_of_false hh (by decide)
      · rw [if_neg heq]; exact iff_of_false hh (by decide)
  ext a b
  change G.Adj a b ↔ (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨
    (3≤a.val ∧ b=(if a=l then 1 else 0)) ∨ (3≤b.val ∧ a=(if b=l then 1 else 0))
  by_cases ha : 3≤a.val
  · rw [hauth a ha]
    by_cases hb : 3≤b.val
    · have h0 : a≠0 := by intro h; subst a; omega
      have h1 : a≠1 := by intro h; subst a; omega
      have h2 : a≠2 := by intro h; subst a; omega
      by_cases h : b=l <;> simp [ha,hb,h0,h1,h2,h]
    · have h0 : a≠0 := by intro h; subst a; omega
      have h1 : a≠1 := by intro h; subst a; omega
      have h2 : a≠2 := by intro h; subst a; omega
      simp [ha,hb,h0,h1,h2]
  · by_cases hb : 3≤b.val
    · rw [G.adj_comm,hauth b hb]
      have h0 : b≠0 := by intro h; subst b; omega
      have h1 : b≠1 := by intro h; subst b; omega
      have h2 : b≠2 := by intro h; subst b; omega
      simp [ha,hb,h0,h1,h2]
    · have ha' : a=0 ∨ a=1 ∨ a=2 := by fin_cases a <;> simp_all
      have hb' : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> simp_all
      rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;>
        simp [G,hm,he.1,he.2,show ¬t.val.val.Adj 1 0 from fun h => hm h.symm,he.1.symm,he.2.symm]


/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixMissingGraph_adj (l a b : Fin 6) :
    (sixMissingGraph l).Adj a b ↔ (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨
    (3≤a.val ∧ b=(if a=l then 1 else 0)) ∨
    (3≤b.val ∧ a=(if b=l then 1 else 0)) := Iff.rfl

/-- Each candidate really has the required degree vector, by direct
enumeration of the actual adjacency definition on the six labels. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
theorem sixMissingGraph_degree (l v : Fin 6) (hl : 3≤l.val) :
    pruferDegree (sixMissingGraph l) v=pruferSixSpecifiedDegree v := by
  rw [pruferDegree,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  fin_cases l <;> norm_num [Fin.ext_iff] at hl
  all_goals fin_cases v <;> norm_num [sixMissingGraph_adj,pruferSixSpecifiedDegree,Fin.ext_iff,Fin.val_succ]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixMissingGraph_connected (l : Fin 6) : (sixMissingGraph l).Connected := by
  let G := sixMissingGraph l
  have h0 : G.Adj 2 0 := by change (sixMissingGraph l).Adj 2 0; exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have h1 : G.Adj 2 1 := by change (sixMissingGraph l).Adj 2 1; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  have hreach (v : Fin 6) : G.Reachable 2 v := by
    by_cases hv : 3≤v.val
    · have hh : G.Adj v (if v=l then 1 else 0) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv,rfl⟩))))
      by_cases he : v=l
      · rw [if_pos he] at hh
        exact h1.reachable.trans hh.symm.reachable
      · rw [if_neg he] at hh
        exact h0.reachable.trans hh.symm.reachable
    · have he : v=0 ∨ v=1 ∨ v=2 := by fin_cases v <;> simp_all
      rcases he with rfl|rfl|rfl
      · exact h0.reachable
      · exact h1.reachable
      · exact Reachable.rfl
  exact Connected.mk (fun a b => (hreach a).symm.trans (hreach b))

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixMissingGraph_isTree (l : Fin 6) (hl : 3≤l.val) :
    (sixMissingGraph l).IsTree := by
  have hsum := (sixMissingGraph l).sum_degrees_eq_twice_card_edges
  simp_rw [←pruferDegree_eq_degree,sixMissingGraph_degree l _ hl] at hsum
  have hdeg : ∑ v : Fin 6,pruferSixSpecifiedDegree v=10 := by decide
  rw [hdeg] at hsum
  rw [isTree_iff_connected_and_card]
  refine ⟨sixMissingGraph_connected l,?_⟩
  rw [Nat.card_eq_fintype_card,←edgeFinset_card,Nat.card_fin]
  omega

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixMissingGraph_no12 (l : Fin 6) : ¬(sixMissingGraph l).Adj 0 1 := by
  simp [sixMissingGraph_adj,Fin.ext_iff]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixMissingGraph_leaf_neighbor (l v : Fin 6) (hv : 3≤v.val) :
    (sixMissingGraph l).Adj v 1 ↔ v=l := by
  have hv0 : v≠0 := by intro h; subst v; omega
  have hv1 : v≠1 := by intro h; subst v; omega
  have hv2 : v≠2 := by intro h; subst v; omega
  by_cases he : v=l
  · subst l
    simp [sixMissingGraph_adj,hv,hv0,hv1,hv2]
  · simp [sixMissingGraph_adj,hv,hv0,hv1,hv2,he]

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
def SixLeafLabel := {l : Fin 6 // 3≤l.val}

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
def SixSpecifiedNo12 := {t : SixSpecifiedTree // ¬t.val.val.Adj 0 1}

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
def SixSpecifiedHas12 := {t : SixSpecifiedTree // t.val.val.Adj 0 1}

/-- Assign exactly one chosen genuine leaf to original label 2 and the
other two to label 1. Every such choice gives a genuine tree. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
noncomputable def sixMissingCandidate (l : SixLeafLabel) : SixSpecifiedNo12 :=
  ⟨⟨⟨sixMissingGraph l.val,sixMissingGraph_isTree l.val l.property⟩,
      fun v => (pruferDegree_eq_degree _ _).symm.trans (sixMissingGraph_degree l.val v l.property)⟩,
    sixMissingGraph_no12 l.val⟩

/-- Exact bijection between the missing-edge actual degree-fiber and
selection of the one original leaf attached to original label 2. 
Math Workspace anchor: h-ae6e1af94c6bde1e
-/
noncomputable def sixMissingEquiv : SixLeafLabel ≃ SixSpecifiedNo12 :=
  Equiv.ofBijective sixMissingCandidate (by
    constructor
    · intro a b h
      apply Subtype.ext
      have he : sixMissingGraph a.val=sixMissingGraph b.val :=
        congrArg (fun t : SixSpecifiedNo12 => t.val.val.val) h
      exact (sixMissingGraph_leaf_neighbor b.val a.val a.property).mp
        (he ▸ (sixMissingGraph_leaf_neighbor a.val a.val a.property).mpr rfl)
    · intro t
      obtain ⟨l,hl,hN⟩ := sixSpecified_no12_unique_leaf t.val t.property
      refine ⟨⟨l,hl⟩,Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      exact (sixSpecified_no12_graph_classification t.val t.property l hl hN).symm)

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixMissing_count : Nat.card SixSpecifiedNo12=3 := by
  rw [←Nat.card_congr sixMissingEquiv]
  unfold SixLeafLabel
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  decide

/-- Math Workspace anchor: h-ae6e1af94c6bde1e -/
theorem sixSpecified_has12_count : Nat.card SixSpecifiedHas12=9 := by
  classical
  have htotal : Nat.card SixSpecifiedTree=12 := pruferSixSpecifiedDegree_total
  have hmiss : Nat.card SixSpecifiedNo12=3 := sixMissing_count
  letI : Finite SixSpecifiedTree := Finite.of_injective (fun t : SixSpecifiedTree => t.val) Subtype.val_injective
  letI : Fintype SixSpecifiedTree := Fintype.ofFinite _
  have hc := Fintype.card_subtype_compl (α:=SixSpecifiedTree) (fun t => t.val.val.Adj 0 1)
  simp only [←Nat.card_eq_fintype_card] at hc
  change Nat.card SixSpecifiedNo12=Nat.card SixSpecifiedTree-Nat.card SixSpecifiedHas12 at hc
  omega

end MathLibrary.AnalyticCombinatorics
