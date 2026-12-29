import MathLibrary.AnalyticCombinatorics.PruferMaxDegree
import MathLibrary.AnalyticCombinatorics.TreePathSequence
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.CardEmbedding

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries SimpleGraph
open scoped Classical
noncomputable section
attribute [local instance] pruferFintype forestComponentFintype forestComponentSupportFintype

/- The actual graph metric, not an auxiliary formal random variable. -/
/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def actualTreeDistance {V : Type} (T : LabelledTree V) (a b : V) : ℕ :=
  T.val.dist a b

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem uniqueTreePath_length_dist {V : Type} (t : DoublyPointedTree V) :
    (uniqueTreePath t).length=actualTreeDistance t.1.1 t.1.2 t.2 := by
  obtain ⟨p,hp,hd⟩ := t.1.1.property.connected.exists_path_of_dist t.1.2 t.2
  have he : uniqueTreePath t=p := congrArg Subtype.val
    (t.1.1.property.isAcyclic.path_unique ⟨_,uniqueTreePath_isPath t⟩ ⟨p,hp⟩)
  rw [he]
  exact hd

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem actualTreeDistance_pos {V : Type} (T : LabelledTree V) (a b : V) (hab : a≠b) :
    0<actualTreeDistance T a b := T.property.connected.pos_dist_of_ne hab

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem actualTreeDistance_le (n : ℕ) (T : LabelledTree (Fin n)) (a b : Fin n) :
    actualTreeDistance T a b≤n-1 := by
  let t : DoublyPointedTree (Fin n) := ((T,a),b)
  have hlen := (uniqueTreePath t).length_support
  have hcard := (List.toFinset_card_of_nodup (uniqueTreePath_isPath t).support_nodup)
  have h := card_le_univ (uniqueTreePath t).support.toFinset
  rw [Fintype.card_fin,hcard,hlen,uniqueTreePath_length_dist t] at h
  change actualTreeDistance T a b+1≤n at h
  omega

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem actualTreeDistance_relabel {V W : Type} (e : V≃W) (T : LabelledTree V) (a b : V) :
    actualTreeDistance (labelledTree_relabel e T) (e a) (e b)=actualTreeDistance T a b := by
  let U := labelledTree_relabel e T
  let E : U.val≃g T.val := Iso.comap e.symm T.val
  obtain ⟨p,hp⟩ := T.property.connected.exists_walk_length_eq_dist a b
  obtain ⟨q,hq⟩ := U.property.connected.exists_walk_length_eq_dist (e a) (e b)
  have he₁ : E (e a)=a := e.symm_apply_apply a
  have he₂ : E (e b)=b := e.symm_apply_apply b
  have he₃ : E.symm a=e a := rfl
  have he₄ : E.symm b=e b := rfl
  have h₁ := dist_le (p.map E.symm.toHom)
  rw [Walk.length_map,hp] at h₁
  change U.val.dist (E.symm a) (E.symm b)≤T.val.dist a b at h₁
  rw [he₃,he₄] at h₁
  have h₂ := dist_le (q.map E.toHom)
  rw [Walk.length_map,hq] at h₂
  change T.val.dist (E (e a)) (E (e b))≤U.val.dist (e a) (e b) at h₂
  rw [he₁,he₂] at h₂
  exact le_antisymm h₁ h₂

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def TreesAtDistance {V : Type} (a b : V) (d : ℕ) :=
  {T : LabelledTree V // actualTreeDistance T a b=d}

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def DoublyPointedDistance (V : Type) (d : ℕ) :=
  {t : DoublyPointedTree V // actualTreeDistance t.1.1 t.1.2 t.2=d}

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceCount_relabel (n : ℕ) {a b i j : Fin n} (hab : a≠b) (hij : i≠j) (d : ℕ) :
    Nat.card (TreesAtDistance a b d)=Nat.card (TreesAtDistance i j d) := by
  obtain ⟨e,ha,hb⟩ := degreePair_relabel_exists hab hij
  let E : TreesAtDistance a b d ≃ TreesAtDistance i j d :=
    Equiv.subtypeEquiv (labelledTree_relabel e) (fun T => by
      have h := actualTreeDistance_relabel e T a b
      rw [ha,hb] at h
      rw [h])
  exact Nat.card_congr E

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def doublyPointedDistanceSequenceEquiv (V : Type) (d : ℕ) :
    DoublyPointedDistance V d ≃ RootedTreeSequenceLength V (d+1) :=
  Equiv.subtypeEquiv (treePathSequenceEquiv V) (fun t => by
    change actualTreeDistance t.1.1 t.1.2 t.2=d ↔ (uniqueTreePath t).support.length=d+1
    rw [Walk.length_support,uniqueTreePath_length_dist]
    omega)

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distancePointed_egf_coeff (n d : ℕ) :
    (Nat.card (DoublyPointedDistance (Fin n) d):ℚ)/(n.factorial:ℚ)=
      coeff n (rootedTreeEGF^(d+1)) := by
  rw [Nat.card_congr (doublyPointedDistanceSequenceEquiv (Fin n) d),
    rootedTreeSequenceLength_card n (d+1) (by omega)]
  rw [←show countEGF (orderedBlockCount rootedTreeClass (d+1))=rootedTreeEGF^(d+1) from
    orderedBlock_egf rootedTreeClass rootedTreeClass_zero _]
  rw [countEGF_coeff]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem rootedPathPower_coeff (n k : ℕ) (hn : 0<n) (hk : 0<k) (hkn : k≤n) :
    coeff n (rootedTreeEGF^k)=(k:ℚ)/(n:ℚ)*(n:ℚ)^(n-k)/((n-k).factorial:ℚ) := by
  have hPhi : (PowerSeries.exp ℚ).constantCoeff≠0 := by simp
  have h := lagrange_inversion_powers (PowerSeries.exp ℚ) rootedTreeEGF hPhi
    rootedTreeEGF_constant rootedTreeEGF_equation n k hn hk
  rw [if_pos hkn,PowerSeries.exp_pow_eq_rescale_exp,PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp,Algebra.algebraMap_self,RingHom.id_apply] at h
  rw [h]
  ring

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distancePointed_count (n d : ℕ) (hn : 2≤n) (hd : d≤n-1) :
    (Nat.card (DoublyPointedDistance (Fin n) d):ℚ)=
      (n.factorial:ℚ)*((d+1:ℕ):ℚ)/(n:ℚ)*(n:ℚ)^(n-d-1)/((n-d-1).factorial:ℚ) := by
  have h := distancePointed_egf_coeff n d
  rw [rootedPathPower_coeff n (d+1) (by omega) (by omega) (by omega)] at h
  rw [show n-(d+1)=n-d-1 by omega] at h
  have hf : (n.factorial:ℚ)≠0 := by positivity
  have hh := (div_eq_iff hf).mp h
  rw [hh]
  ring

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def DistinctOrderedPairs (V : Type) := {p : V×V // p.1≠p.2}

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def doublyPointedDistancePairEquiv (V : Type) (d : ℕ) (hd : 0<d) :
    DoublyPointedDistance V d ≃ (Σ p : DistinctOrderedPairs V, TreesAtDistance p.val.1 p.val.2 d) where
  toFun t := ⟨⟨(t.val.1.2,t.val.2),fun h => by
    have he := t.property
    change t.val.1.2=t.val.2 at h
    rw [actualTreeDistance,h,dist_self] at he
    omega⟩,⟨t.val.1.1,t.property⟩⟩
  invFun p := ⟨((p.2.val,p.1.val.1),p.1.val.2),p.2.property⟩
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨⟨_,_⟩,_⟩,⟨_,_⟩⟩; rfl

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def distinctOrderedPairsEquiv (V : Type) :
    DistinctOrderedPairs V ≃ (Σ a : V, AwayFromRoot a) where
  toFun p := ⟨p.val.1,⟨p.val.2,Ne.symm p.property⟩⟩
  invFun p := ⟨(p.1,p.2.val),Ne.symm p.2.property⟩
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨_,⟨_,_⟩⟩; rfl

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distinctOrderedPairs_card (n : ℕ) :
    Nat.card (DistinctOrderedPairs (Fin n))=n*(n-1) := by
  cases n with
  | zero =>
    haveI : IsEmpty (DistinctOrderedPairs (Fin 0)) := ⟨fun p => p.val.1.elim0⟩
    simp
  | succ n =>
    letI (i : Fin (n+1)) : Fintype (AwayFromRoot i) := inferInstanceAs (Fintype {v : Fin (n+1) // v≠i})
    rw [Nat.card_congr (distinctOrderedPairsEquiv (Fin (n+1))),Nat.card_eq_fintype_card,Fintype.card_sigma]
    have hc (i : Fin (n+1)) : Fintype.card (AwayFromRoot i)=n := by
      let E : Fin n ≃ AwayFromRoot i := finSuccAboveEquiv i
      exact (Fintype.card_congr E).symm.trans (Fintype.card_fin n)
    simp_rw [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel]
    rfl

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distancePointed_count_fixed (n d : ℕ) (hd : 0<d) (a b : Fin n) (hab : a≠b) :
    Nat.card (DoublyPointedDistance (Fin n) d)=n*(n-1)*Nat.card (TreesAtDistance a b d) := by
  letI : Fintype (DistinctOrderedPairs (Fin n)) :=
    inferInstanceAs (Fintype {p : Fin n×Fin n // p.1≠p.2})
  letI (p : DistinctOrderedPairs (Fin n)) : Fintype (TreesAtDistance p.val.1 p.val.2 d) :=
    inferInstanceAs (Fintype {T : LabelledTree (Fin n) // actualTreeDistance T p.val.1 p.val.2=d})
  rw [Nat.card_congr (doublyPointedDistancePairEquiv (Fin n) d hd),
    Nat.card_eq_fintype_card,Fintype.card_sigma]
  have hc (p : DistinctOrderedPairs (Fin n)) : Fintype.card (TreesAtDistance p.val.1 p.val.2 d)=
      Nat.card (TreesAtDistance a b d) := by
    rw [←Nat.card_eq_fintype_card,distanceCount_relabel n p.property hab]
  simp_rw [hc,sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,distinctOrderedPairs_card]
  rfl


/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceCount_fixed_formula (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n-1)
    (a b : Fin n) (hab : a≠b) :
    (Nat.card (TreesAtDistance a b d):ℚ)=
      ((n-2).descFactorial (d-1):ℚ)*((d+1:ℕ):ℚ)/(n:ℚ)*(n:ℚ)^(n-d-1) := by
  have h := distancePointed_count n d hn hdn
  rw [distancePointed_count_fixed n d hd a b hab] at h
  push_cast at h
  have h1 : n.factorial=n*(n-1).factorial := by
    conv_lhs => rw [show n=n-1+1 by omega,Nat.factorial_succ,show n-1+1=n by omega]
  have h2 : (n-1).factorial=(n-1)*(n-2).factorial := by
    conv_lhs => rw [show n-1=n-2+1 by omega,Nat.factorial_succ,show n-2+1=n-1 by omega]
  have hf : n.factorial=n*(n-1)*(n-2).factorial := by rw [h1,h2,mul_assoc]
  rw [hf] at h
  push_cast at h
  have hfac := Nat.factorial_mul_descFactorial (show d-1≤n-2 by omega)
  rw [show n-2-(d-1)=n-d-1 by omega] at hfac
  rw [←hfac,Nat.cast_mul] at h
  have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n-1:ℕ):ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : ((n-d-1).factorial:ℚ)≠0 := by positivity
  have he : (n:ℚ)*((n-1:ℕ):ℚ)*
        (((n-d-1).factorial:ℚ)*((n-2).descFactorial (d-1):ℚ))*
        ((d:ℚ)+1)/(n:ℚ)*(n:ℚ)^(n-d-1)/((n-d-1).factorial:ℚ) =
      ((n:ℚ)*((n-1:ℕ):ℚ))*(((n-2).descFactorial (d-1):ℚ)*((d:ℚ)+1)/(n:ℚ)*(n:ℚ)^(n-d-1)) := by
    field_simp
  rw [he] at h
  push_cast
  exact mul_left_cancel₀ (mul_ne_zero hn0 hn1) h

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceProbability_exact (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n-1)
    (a b : Fin n) (hab : a≠b) :
    uniformTreeProb n (fun T => actualTreeDistance T a b=d) =
      ((d+1:ℕ):ℚ)/(n:ℚ)*(∏ j∈range (d-1),(1-(2+(j:ℚ))/(n:ℚ))) := by
  unfold uniformTreeProb
  change (Nat.card (TreesAtDistance a b d):ℚ)/(labelledTreeCount n:ℚ)=_
  rw [distanceCount_fixed_formula n d hn hd hdn a b hab,cayley_unrooted n hn,Nat.cast_pow]
  have hP : ((n-2).descFactorial (d-1):ℚ)/(n:ℚ)^(d-1) =
      ∏ j∈range (d-1),(1-(2+(j:ℚ))/(n:ℚ)) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    rw [show (n:ℚ)^(d-1)=(∏ _j∈range (d-1),(n:ℚ)) by simp,←Finset.prod_div_distrib]
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j≤n-2),Nat.cast_sub hn]
    push_cast
    have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  rw [←hP,show n-2=(n-d-1)+(d-1) by omega,pow_add]
  have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceProbability_zero_outside (n d : ℕ) (a b : Fin n) (hab : a≠b)
    (h : d=0 ∨ n-1<d) :
    uniformTreeProb n (fun T => actualTreeDistance T a b=d)=0 := by
  haveI : IsEmpty (TreesAtDistance a b d) := ⟨fun T => by
    have hp := actualTreeDistance_pos T.val a b hab
    have hl := actualTreeDistance_le n T.val a b
    have he := T.property
    omega⟩
  unfold uniformTreeProb
  change (Nat.card (TreesAtDistance a b d):ℚ)/(labelledTreeCount n:ℚ)=0
  simp

/- Independent actual specified-path forest computation, including the case
where the path already spans all vertices. -/
/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def specifiedPathForest {V : Type} (l : List V) : SimpleGraph V :=
  chainJoin ⊥ l

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def pathForestRep {V : Type} (l : List V) (a : V) (v : V) : V :=
  if v∈l then a else v

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem specifiedPathForest_acyclic {V : Type} (l : List V) (hl : l.Nodup) :
    (specifiedPathForest l).IsAcyclic :=
  chainJoin_acyclic ⊥ isAcyclic_bot l hl (fun _ _ _ _ h => reachable_bot.mp h)

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem pathForestRep_adj {V : Type} (l : List V) (a u v : V)
    (h : (specifiedPathForest l).Adj u v) : pathForestRep l a u=pathForestRep l a v := by
  rw [specifiedPathForest,chainJoin,SimpleGraph.sup_adj,fromEdgeSet_adj,bot_adj,false_or] at h
  obtain ⟨hu,hv⟩ := chainEdges_endpoints l h.1
  simp [pathForestRep,hu,hv]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem pathForestRep_reach {V : Type} (l : List V) (hl : l.Nodup) (a : V) (ha : a∈l) (v : V) :
    (specifiedPathForest l).Reachable v (pathForestRep l a v) := by
  by_cases hv : v∈l
  · rw [pathForestRep,if_pos hv]
    obtain ⟨x,y,p,hp⟩ := chainJoin_walk (⊥ : SimpleGraph V) l (List.ne_nil_of_mem ha) hl
    have hp' : p.IsPath := (Walk.isPath_def p).mpr (hp.symm ▸ hl)
    obtain ⟨q,_,_⟩ := path_between_members p hp' v a (hp.symm ▸ hv) (hp.symm ▸ ha)
    exact q.reachable
  · simp [pathForestRep,hv]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem pathForestRep_anchor {V : Type} (l : List V) (a : V) (ha : a∈l) (v : V) :
    pathForestRep l a v=a ↔ v∈l := by
  by_cases hv : v∈l
  · simp [pathForestRep,hv]
  · have hne : v≠a := fun h => hv (h ▸ ha)
    simp [pathForestRep,hv,hne]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem specifiedPathForest_component_product (n : ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (a : Fin n) (ha : a∈l) :
    forestComponentProduct (specifiedPathForest l)=l.length := by
  have hA := pathForestRep_adj l a
  have hR := pathForestRep_reach l hl a ha
  rw [representative_product (pathForestRep l a) hA hR {a}]
  · rw [prod_singleton,representative_size (pathForestRep l a) hA hR a l.toFinset]
    · exact List.toFinset_card_of_nodup hl
    · intro v
      rw [show pathForestRep l a a=a from if_pos ha,List.mem_toFinset]
      exact pathForestRep_anchor l a ha v
  · intro v hv
    rw [mem_singleton.mp hv]
    exact if_pos ha
  · intro u hu v hv
    have hu' : u∉l := by
      intro h
      exact hu (mem_singleton.mpr (if_pos h))
    have hv' : v∉l := by
      intro h
      exact hu (mem_singleton.mpr (hv.symm.trans (if_pos h)))
    simpa [pathForestRep,hu',hv'] using hv

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem specifiedPathForest_component_count (n : ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (a : Fin n) (ha : a∈l) :
    forestComponentCount (specifiedPathForest l)=n-l.length+1 := by
  let F := specifiedPathForest l
  let r := pathForestRep l a
  let S : Finset (Fin n) := insert a l.toFinsetᶜ
  have hA := pathForestRep_adj l a
  have hR := pathForestRep_reach l hl a ha
  have hfix (v : Fin n) (hv : v∈S) : r v=v := by
    rcases mem_insert.mp hv with h|h
    · subst v
      exact if_pos ha
    · have h' : v∉l := by simpa using h
      exact if_neg h'
  have hmem (v : Fin n) : r v∈S := by
    by_cases h : v∈l
    · rw [show r v=a from if_pos h]
      exact mem_insert_self _ _
    · rw [show r v=v from if_neg h]
      exact mem_insert_of_mem (by simpa using h)
  let E : S ≃ F.ConnectedComponent := Equiv.ofBijective (fun x : S => F.connectedComponentMk x.val) (by
    constructor
    · intro x y h
      apply Subtype.ext
      have he : r x.val=r y.val := (representative_component_eq r hA hR x.val y.val).mp h
      rwa [hfix _ x.property,hfix _ y.property] at he
    · intro z
      obtain ⟨v,rfl⟩ := z.exists_rep
      exact ⟨⟨r v,hmem v⟩,ConnectedComponent.sound (hR v).symm⟩)
  unfold forestComponentCount
  rw [←Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold S
  rw [card_insert_of_notMem (by simpa using ha),card_compl,Fintype.card_fin,List.toFinset_card_of_nodup hl]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem specifiedPathForest_completion_count (n : ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (a : Fin n) (ha : a∈l) :
    (Nat.card (ForestCompletion (specifiedPathForest l)):ℚ)=
      (l.length:ℚ)/(n:ℚ)*(n:ℚ)^(n-l.length) := by
  have hn : 0<n := Fin.pos a
  have hL : 1≤l.length := List.length_pos_iff.mpr (List.ne_nil_of_mem ha)
  have hle : l.length≤n := by
    rw [←List.toFinset_card_of_nodup hl]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hc := specifiedPathForest_component_count n l hl a ha
  have hp := specifiedPathForest_component_product n l hl a ha
  have hF := specifiedPathForest_acyclic l hl
  by_cases h : l.length=n
  · have h1 : forestComponentCount (specifiedPathForest l)=1 := by omega
    rw [forestCompletion_one_component hF h1,h,Nat.sub_self,pow_zero,mul_one]
    have hn0 : (n:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [hn0]
  · have h2 : 2≤forestComponentCount (specifiedPathForest l) := by omega
    rw [forestCompletion_count_fin n _ hF h2,hc,hp]
    have he : n-l.length+1-2=n-l.length-1 := by omega
    rw [he,Nat.cast_mul,Nat.cast_pow,show n-l.length=n-l.length-1+1 by omega,pow_succ]
    have hn0 : (n:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp
    simp

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem specifiedPathForest_support_iff {V : Type} (T : LabelledTree V) (a b : V) (l : List V)
    (hl : l.Nodup) (hne : l≠[]) (ha : l.head hne=a) (hb : l.getLast hne=b) :
    specifiedPathForest l≤T.val ↔ (uniqueTreePath ((T,a),b)).support=l := by
  constructor
  · intro h
    obtain ⟨x,y,p,hp⟩ := chainJoin_walk (⊥ : SimpleGraph V) l hne hl
    have hx : x=a := by
      have hh := congrArg List.head? hp
      rw [List.head?_eq_some_head p.support_ne_nil,List.head?_eq_some_head hne,Walk.head_support,
        Option.some.injEq,ha] at hh
      exact hh
    have hy : y=b := by
      have hh := List.getLast_congr p.support_ne_nil hne hp
      rw [Walk.getLast_support,hb] at hh
      exact hh
    let q := (p.copy hx hy).mapLe h
    have hq : q.support=l := by
      change ((p.copy hx hy).mapLe h).support=l
      rw [Walk.support_mapLe_eq_support]
      exact (Walk.support_copy p hx hy).trans hp
    have hqp : q.IsPath := (Walk.isPath_def _).mpr (hq.symm ▸ hl)
    have he : uniqueTreePath ((T,a),b)=q :=
      congrArg Subtype.val (T.property.isAcyclic.path_unique ⟨_,uniqueTreePath_isPath _⟩ ⟨q,hqp⟩)
    rw [he]
    exact hq
  · intro h x y hxy
    rw [specifiedPathForest,chainJoin,SimpleGraph.sup_adj,bot_adj,false_or,fromEdgeSet_adj] at hxy
    have he : (uniqueTreePath ((T,a),b)).edges=chainEdges l := by
      rw [Walk.edges_eq_zipWith_support,h,chainEdges]
    exact (uniqueTreePath ((T,a),b)).adj_of_mem_edges (he ▸ hxy.1)

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def OtherPathLabels {V : Type} (a b : V) := {v : V // v≠a ∧ v≠b}

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def InnerPathList {V : Type} (a b : V) (d : ℕ) :=
  {l : List V // l.length=d-1 ∧ l.Nodup ∧ ∀ v∈l,v≠a ∧ v≠b}

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def innerPathListEquiv {V : Type} (a b : V) (d : ℕ) :
    (Fin (d-1) ↪ OtherPathLabels a b) ≃ InnerPathList a b d :=
  Equiv.ofBijective (fun e => ⟨List.ofFn (fun i => (e i).val),
    List.length_ofFn, List.nodup_ofFn.mpr (fun i j h => e.injective (Subtype.ext h)),
    fun v hv => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; exact (e i).property⟩) (by
      constructor
      · intro e f h
        have he := List.ofFn_injective (congrArg Subtype.val h)
        ext i
        exact Subtype.ext (congrFun he i)
      · intro l
        let f : Fin (d-1)→OtherPathLabels a b := fun i =>
          ⟨l.val.get (Fin.cast l.property.1.symm i),l.property.2.2 _
            (List.get_mem l.val _)⟩
        have hi : Function.Injective f := by
          intro i j h
          apply Fin.cast_injective l.property.1.symm
          exact (List.nodup_iff_injective_get.mp l.property.2.1) (congrArg Subtype.val h)
        refine ⟨⟨f,hi⟩,Subtype.ext ?_⟩
        change List.ofFn (fun i => (f i).val)=l.val
        rw [←List.ofFn_get l.val]
        exact (List.ofFn_congr l.property.1 l.val.get).symm)

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem otherPathLabels_card (n : ℕ) (a b : Fin n) (hab : a≠b) :
    Nat.card (OtherPathLabels a b)=n-2 := by
  letI : Fintype (OtherPathLabels a b) := inferInstanceAs (Fintype {v : Fin n // v≠a ∧ v≠b})
  have he : univ.filter (fun v : Fin n => v≠a ∧ v≠b)=(univ.erase a).erase b := by
    ext v
    simp [and_comm]
  change Nat.card {v : Fin n // v≠a ∧ v≠b}=n-2
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,he,
    card_erase_of_mem (by simpa using hab.symm),card_erase_of_mem (Finset.mem_univ _),card_univ,Fintype.card_fin]
  omega

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem innerPathList_count (n d : ℕ) (a b : Fin n) (hab : a≠b) :
    Nat.card (InnerPathList a b d)=(n-2).descFactorial (d-1) := by
  letI : Fintype (OtherPathLabels a b) := inferInstanceAs (Fintype {v : Fin n // v≠a ∧ v≠b})
  rw [←Nat.card_congr (innerPathListEquiv a b d),Nat.card_eq_fintype_card,Fintype.card_embedding_eq,
    ←Nat.card_eq_fintype_card,otherPathLabels_card n a b hab,Fintype.card_fin]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def fullPathList {V : Type} {a b : V} {d : ℕ} (l : InnerPathList a b d) : List V :=
  a::(l.val++[b])

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem fullPathList_length {V : Type} {a b : V} {d : ℕ} (hd : 0<d)
    (l : InnerPathList a b d) : (fullPathList l).length=d+1 := by
  simp [fullPathList,l.property.1]
  omega

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem fullPathList_nodup {V : Type} {a b : V} (hab : a≠b) {d : ℕ}
    (l : InnerPathList a b d) : (fullPathList l).Nodup := by
  have ha : a∉l.val := fun h => (l.property.2.2 a h).1 rfl
  have hb : b∉l.val := fun h => (l.property.2.2 b h).2 rfl
  unfold fullPathList
  apply List.nodup_cons.mpr
  refine ⟨by simp [ha,hab],?_⟩
  rw [List.nodup_append']
  exact ⟨l.property.2.1,by simp,by simpa [List.disjoint_singleton] using hb⟩

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem fullPathList_injective {V : Type} {a b : V} {d : ℕ} :
    Function.Injective (fullPathList (a:=a) (b:=b) (d:=d)) := by
  intro l j h
  apply Subtype.ext
  have h' := List.cons.inj h
  exact List.append_cancel_right h'.2

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def innerPathFromTree {V : Type} {a b : V} {d : ℕ} (hd : 0<d) (T : TreesAtDistance a b d) :
    InnerPathList a b d := by
  let p := uniqueTreePath ((T.val,a),b)
  let l := p.support
  let xs := l.tail.dropLast
  have hlen : l.length=d+1 := by
    dsimp [l,p]
    rw [Walk.length_support,uniqueTreePath_length_dist]
    exact congrArg (· + 1) T.property
  have htail : l.tail≠[] := by
    intro h
    have h' := List.length_tail (l:=l)
    rw [h,List.length_nil,hlen] at h'
    omega
  have hlne : l≠[] := p.support_ne_nil
  have hcons : a::l.tail=l := by
    have hh := List.cons_head_tail hlne
    rw [show l.head hlne=a from p.head_support] at hh
    exact hh
  have hlast : l.tail.getLast htail=b := by
    have hh := List.getLast_congr (List.cons_ne_nil a _) hlne hcons
    rw [List.getLast_cons htail] at hh
    exact hh.trans p.getLast_support
  have hxs : a::(xs++[b])=l := by
    have hh := List.dropLast_append_getLast htail
    rw [hlast] at hh
    rw [show xs++[b]=l.tail from hh,hcons]
  have hnodup : (a::(xs++[b])).Nodup := hxs.symm ▸ (uniqueTreePath_isPath ((T.val,a),b)).support_nodup
  have hlenxs : xs.length=d-1 := by
    simp [xs,List.length_dropLast,List.length_tail,hlen]
  refine ⟨xs,hlenxs,(List.nodup_append'.mp (List.nodup_cons.mp hnodup).2).1,?_⟩
  intro v hv
  constructor
  · intro h
    subst v
    exact (List.nodup_cons.mp hnodup).1 (List.mem_append_left _ hv)
  · intro h
    subst v
    exact (List.nodup_append'.mp (List.nodup_cons.mp hnodup).2).2.2 hv (by simp)

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem innerPathFromTree_support {V : Type} {a b : V} {d : ℕ} (hd : 0<d) (T : TreesAtDistance a b d) :
    fullPathList (innerPathFromTree hd T)=(uniqueTreePath ((T.val,a),b)).support := by
  let p := uniqueTreePath ((T.val,a),b)
  let l := p.support
  have hlen : l.length=d+1 := by
    dsimp [l,p]
    rw [Walk.length_support,uniqueTreePath_length_dist]
    exact congrArg (·+1) T.property
  have htail : l.tail≠[] := by
    intro h
    have h' := List.length_tail (l:=l)
    rw [h,List.length_nil,hlen] at h'
    omega
  have hlne : l≠[] := p.support_ne_nil
  have hcons : a::l.tail=l := by
    have hh := List.cons_head_tail hlne
    rw [show l.head hlne=a from p.head_support] at hh
    exact hh
  have hlast : l.tail.getLast htail=b := by
    have hh := List.getLast_congr (List.cons_ne_nil a _) hlne hcons
    rw [List.getLast_cons htail] at hh
    exact hh.trans p.getLast_support
  change a::(l.tail.dropLast++[b])=l
  rw [←hlast,List.dropLast_append_getLast,hcons]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem fullPathList_head {V : Type} {a b : V} {d : ℕ} (l : InnerPathList a b d) :
    (fullPathList l).head (by simp [fullPathList])=a := rfl

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem fullPathList_last {V : Type} {a b : V} {d : ℕ} (l : InnerPathList a b d) :
    (fullPathList l).getLast (by simp [fullPathList])=b := by
  unfold fullPathList
  rw [List.getLast_cons (by simp),List.getLast_append_singleton]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def treeDistanceForestEquiv {V : Type} {a b : V} (hab : a≠b) {d : ℕ} (hd : 0<d) :
    TreesAtDistance a b d ≃ (Σ l : InnerPathList a b d, ForestCompletion (specifiedPathForest (fullPathList l))) where
  toFun T := ⟨innerPathFromTree hd T,⟨T.val,
    (specifiedPathForest_support_iff T.val a b _ (fullPathList_nodup hab _) (by simp [fullPathList])
      (fullPathList_head _) (fullPathList_last _)).mpr (innerPathFromTree_support hd T).symm⟩⟩
  invFun p := ⟨p.2.val,by
    have hs := (specifiedPathForest_support_iff p.2.val a b _ (fullPathList_nodup hab _)
      (by simp [fullPathList]) (fullPathList_head _) (fullPathList_last _)).mp p.2.property
    have hlen := congrArg List.length hs
    rw [Walk.length_support,uniqueTreePath_length_dist,fullPathList_length hd] at hlen
    change actualTreeDistance p.2.val a b+1=d+1 at hlen
    omega⟩
  left_inv _ := rfl
  right_inv p := by
    let T : TreesAtDistance a b d := ⟨p.2.val,by
      have hs := (specifiedPathForest_support_iff p.2.val a b _ (fullPathList_nodup hab _)
        (by simp [fullPathList]) (fullPathList_head _) (fullPathList_last _)).mp p.2.property
      have hlen := congrArg List.length hs
      rw [Walk.length_support,uniqueTreePath_length_dist,fullPathList_length hd] at hlen
      change actualTreeDistance p.2.val a b+1=d+1 at hlen
      omega⟩
    have he : innerPathFromTree hd T=p.1 := fullPathList_injective (by
      rw [innerPathFromTree_support hd T]
      exact (specifiedPathForest_support_iff p.2.val a b _ (fullPathList_nodup hab _)
        (by simp [fullPathList]) (fullPathList_head _) (fullPathList_last _)).mp p.2.property)
    apply Sigma.ext he
    apply (Subtype.heq_iff_coe_eq (fun T' => by
      change specifiedPathForest (fullPathList (innerPathFromTree hd T))≤T'.val ↔ specifiedPathForest (fullPathList p.1)≤T'.val
      rw [he])).mpr
    rfl


/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceCount_fixed_forest_formula (n d : ℕ) (hd : 1≤d)
    (a b : Fin n) (hab : a≠b) :
    (Nat.card (TreesAtDistance a b d):ℚ)=
      ((n-2).descFactorial (d-1):ℚ)*((d+1:ℕ):ℚ)/(n:ℚ)*(n:ℚ)^(n-d-1) := by
  letI : Fintype (OtherPathLabels a b) := inferInstanceAs (Fintype {v : Fin n // v≠a ∧ v≠b})
  letI : Finite (InnerPathList a b d) := Finite.of_equiv _ (innerPathListEquiv a b d)
  letI : Fintype (InnerPathList a b d) := Fintype.ofFinite _
  letI (l : InnerPathList a b d) : Fintype (ForestCompletion (specifiedPathForest (fullPathList l))) :=
    inferInstanceAs (Fintype {T : LabelledTree (Fin n) // specifiedPathForest (fullPathList l)≤T.val})
  rw [Nat.card_congr (treeDistanceForestEquiv hab hd),Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  have h (l : InnerPathList a b d) :
      (Fintype.card (ForestCompletion (specifiedPathForest (fullPathList l))):ℚ)=
      ((d+1:ℕ):ℚ)/(n:ℚ)*(n:ℚ)^(n-d-1) := by
    rw [←Nat.card_eq_fintype_card,specifiedPathForest_completion_count n _ (fullPathList_nodup hab l) a
      (by simp [fullPathList]),fullPathList_length hd,show n-(d+1)=n-d-1 by omega]
  simp_rw [h,sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,innerPathList_count n d a b hab]
  ring

/- The genuinely bivariate formal generating series: its outer variable marks
distance, and its inner variable marks labelled size. -/
/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def markedTreeDistanceSeries : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk (fun d => rootedTreeEGF^(d+1))

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem markedTreeDistanceSeries_coeff (d n : ℕ) :
    coeff n (coeff d markedTreeDistanceSeries)=
      (Nat.card (DoublyPointedDistance (Fin n) d):ℚ)/(n.factorial:ℚ) := by
  rw [markedTreeDistanceSeries,PowerSeries.coeff_mk,←distancePointed_egf_coeff]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem markedTreeDistanceSeries_geometric :
    (1-PowerSeries.X*PowerSeries.C rootedTreeEGF)*markedTreeDistanceSeries =
      PowerSeries.C rootedTreeEGF := by
  apply PowerSeries.ext
  intro d
  rw [sub_mul,one_mul,map_sub,mul_assoc]
  cases d with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul,sub_zero,constantCoeff_C,
      ←coeff_zero_eq_constantCoeff,markedTreeDistanceSeries,coeff_mk,pow_one]
  | succ d =>
    rw [coeff_succ_X_mul,coeff_C_mul,coeff_C]
    simp [markedTreeDistanceSeries,pow_succ,mul_comm]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem markedTreeDistanceSeries_rational :
    markedTreeDistanceSeries = PowerSeries.C rootedTreeEGF *
      PowerSeries.invOfUnit (1-PowerSeries.X*PowerSeries.C rootedTreeEGF) 1 := by
  let B : PowerSeries (PowerSeries ℚ) := 1-PowerSeries.X*PowerSeries.C rootedTreeEGF
  have hB : B.constantCoeff=((1 : (PowerSeries ℚ)ˣ):PowerSeries ℚ) := by simp [B]
  have hInv := PowerSeries.invOfUnit_mul B 1 hB
  calc
    markedTreeDistanceSeries=1*markedTreeDistanceSeries := (one_mul _).symm
    _ = (PowerSeries.invOfUnit B 1*B)*markedTreeDistanceSeries := by rw [hInv]
    _ = PowerSeries.invOfUnit B 1*(B*markedTreeDistanceSeries) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit B 1*PowerSeries.C rootedTreeEGF := by
      rw [show B*markedTreeDistanceSeries=PowerSeries.C rootedTreeEGF from markedTreeDistanceSeries_geometric]
    _ = _ := mul_comm _ _

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem markedTreeDistanceSeries_finite_size (d n : ℕ) (h : n≤d) :
    coeff n (coeff d markedTreeDistanceSeries)=0 := by
  rw [markedTreeDistanceSeries,coeff_mk]
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_pow,rootedTreeEGF_constant,zero_pow (by omega)]
  | succ n =>
    have hPhi : (PowerSeries.exp ℚ).constantCoeff≠0 := by simp
    rw [lagrange_inversion_powers (PowerSeries.exp ℚ) rootedTreeEGF hPhi rootedTreeEGF_constant
      rootedTreeEGF_equation (n+1) (d+1) (by omega) (by omega),if_neg (by omega)]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def distanceTailProduct (n d : ℕ) : ℚ :=
  ∏ j∈range (d-1),(1-(2+(j:ℚ))/(n:ℚ))

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
def distanceTail (n : ℕ) (a b : Fin n) (d : ℕ) : ℚ :=
  uniformTreeProb n (fun T => d≤actualTreeDistance T a b)

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceTailProduct_succ (n d : ℕ) (hd : 1≤d) :
    distanceTailProduct n (d+1)=distanceTailProduct n d*(1-((d+1:ℕ):ℚ)/(n:ℚ)) := by
  unfold distanceTailProduct
  rw [show d+1-1=(d-1)+1 by omega,prod_range_succ,Nat.cast_sub hd]
  push_cast
  ring

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceTailProduct_zero (n : ℕ) (hn : 2≤n) : distanceTailProduct n n=0 := by
  unfold distanceTailProduct
  apply prod_eq_zero (i:=n-2)
  · exact mem_range.mpr (by omega)
  · rw [Nat.cast_sub hn]
    push_cast
    have hn0 : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
    field_simp
    ring

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceTail_split (n : ℕ) (a b : Fin n) (d : ℕ) :
    distanceTail n a b d=
      uniformTreeProb n (fun T => actualTreeDistance T a b=d)+distanceTail n a b (d+1) := by
  unfold distanceTail
  rw [←uniformTreeExpect_indicator,←uniformTreeExpect_indicator,←uniformTreeExpect_indicator]
  change finiteUniformMean (fun T : LabelledTree (Fin n) => if d≤actualTreeDistance T a b then 1 else 0)=
    finiteUniformMean (fun T => if actualTreeDistance T a b=d then 1 else 0)+
      finiteUniformMean (fun T => if d+1≤actualTreeDistance T a b then 1 else 0)
  rw [←finiteUniformMean_add]
  congr 1
  funext T
  by_cases h : actualTreeDistance T a b=d
  · simp [h]
  · by_cases hh : d+1≤actualTreeDistance T a b
    · simp [hh,h,show d≤actualTreeDistance T a b by omega]
    · simp [hh,h,show ¬d≤actualTreeDistance T a b by omega]

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceTail_zero_of_ge (n : ℕ) (a b : Fin n) (d : ℕ) (hd : n≤d) :
    distanceTail n a b d=0 := by
  haveI : IsEmpty {T : LabelledTree (Fin n) // d≤actualTreeDistance T a b} := ⟨fun T => by
    have hl := actualTreeDistance_le n T.val a b
    have h := T.property
    have hn := Fin.pos a
    omega⟩
  unfold distanceTail uniformTreeProb
  simp

/-- Math Workspace anchor: h-d5b8c6e8e01f640a -/
theorem distanceTail_exact (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n)
    (a b : Fin n) (hab : a≠b) : distanceTail n a b d=distanceTailProduct n d := by
  apply Nat.decreasingInduction' (P:=fun k => distanceTail n a b k=distanceTailProduct n k) _ hdn
  · rw [distanceTail_zero_of_ge n a b n le_rfl,distanceTailProduct_zero n hn]
  · intro k hkn hdk hrec
    change distanceTail n a b (k+1)=distanceTailProduct n (k+1) at hrec
    change distanceTail n a b k=distanceTailProduct n k
    rw [distanceTail_split n a b k,hrec,distanceProbability_exact n k hn (by omega) (by omega) a b hab,
      distanceTailProduct_succ n k (by omega)]
    unfold distanceTailProduct
    ring

/-- Math Workspace anchor: h-75ec2184993118dd -/
theorem distanceFive_tail_table (a b : Fin 5) (hab : a≠b) :
    distanceTail 5 a b 1=1 ∧ distanceTail 5 a b 2=3/5 ∧
    distanceTail 5 a b 3=6/25 ∧ distanceTail 5 a b 4=6/125 ∧ distanceTail 5 a b 5=0 := by
  rw [distanceTail_exact 5 1 (by omega) (by omega) (by omega) a b hab,
    distanceTail_exact 5 2 (by omega) (by omega) (by omega) a b hab,
    distanceTail_exact 5 3 (by omega) (by omega) (by omega) a b hab,
    distanceTail_exact 5 4 (by omega) (by omega) (by omega) a b hab,
    distanceTail_exact 5 5 (by omega) (by omega) (by omega) a b hab]
  norm_num [distanceTailProduct,Finset.prod_range_succ]

/-- Math Workspace anchor: h-75ec2184993118dd -/
theorem distanceFive_distribution (a b : Fin 5) (hab : a≠b) (d : ℕ) :
    uniformTreeProb 5 (fun T => actualTreeDistance T a b=d) =
      if d=1 then 50/125 else if d=2 then 45/125 else if d=3 then 24/125 else if d=4 then 6/125 else 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := distanceFive_tail_table a b hab
  by_cases hd : 1≤d ∧ d≤4
  · obtain ⟨hd1,hd2⟩ := hd
    interval_cases d
    · have h := distanceTail_split 5 a b 1
      rw [h1,h2] at h
      norm_num at h ⊢
      linarith
    · have h := distanceTail_split 5 a b 2
      rw [h2,h3] at h
      norm_num at h ⊢
      linarith
    · have h := distanceTail_split 5 a b 3
      rw [h3,h4] at h
      norm_num at h ⊢
      linarith
    · have h := distanceTail_split 5 a b 4
      rw [h4,h5] at h
      norm_num at h ⊢
      exact h.symm
  · rw [distanceProbability_zero_outside 5 d a b hab (by omega)]
    split <;> (try omega)
    split <;> (try omega)
    split <;> (try omega)
    split <;> (try omega)
    rfl

/-- Math Workspace anchor: h-75ec2184993118dd -/
theorem distanceFive_mean (a b : Fin 5) (hab : a≠b) :
    uniformTreeExpect 5 (fun T => (actualTreeDistance T a b:ℚ))=236/125 := by
  have h (x : ℕ) (hx : x≤4) : (x:ℚ)=∑ d∈range 4, if d+1≤x then 1 else 0 := by
    interval_cases x <;> simp only [Finset.sum_range_succ,Finset.sum_range_zero] <;> norm_num
  have he : (fun T : LabelledTree (Fin 5) => (actualTreeDistance T a b:ℚ)) =
      fun T => ∑ d∈range 4,if d+1≤actualTreeDistance T a b then 1 else 0 :=
    funext (fun T => h _ (actualTreeDistance_le 5 T a b))
  rw [he]
  unfold uniformTreeExpect
  rw [finiteUniformMean_sum]
  have ht (d : ℕ) : finiteUniformMean (fun T : LabelledTree (Fin 5) => if d+1≤actualTreeDistance T a b then 1 else 0)=
      distanceTail 5 a b (d+1) := uniformTreeExpect_indicator 5 _
  simp_rw [ht]
  obtain ⟨h1,h2,h3,h4,_⟩ := distanceFive_tail_table a b hab
  norm_num [Finset.sum_range_succ,h1,h2,h3,h4]

end
end MathLibrary.AnalyticCombinatorics
