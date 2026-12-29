import MathLibrary.AnalyticCombinatorics.SingletonPairPartitions
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators

/-- Actual partitions of the label set into blocks of cardinality one or two. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
def SingletonPairAll {α : Type} [DecidableEq α] (s : Finset α) : Type :=
  {p : Finpartition s // ∀ t ∈ p.parts, t.card = 1 ∨ t.card = 2}

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
noncomputable def singletonPairAll_layersEquiv {α : Type} [DecidableEq α] (s : Finset α) :
    SingletonPairAll s ≃ Σ j : Fin (s.card+1), SingletonPairPartition s j.val where
  toFun p := by
    let j := (p.val.parts.filter (fun t => t.card = 2)).card
    have hj : j ≤ s.card := (card_le_card (filter_subset _ _)).trans
      (partition_size_le (⟨p.val,rfl⟩ : PartitionsOfSize s p.val.parts.card))
    exact ⟨⟨j, by omega⟩,⟨p.val,p.property,rfl⟩⟩
  invFun p := ⟨p.2.val,p.2.property.1⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨j,hj⟩,⟨p,hsize,he⟩⟩
    change (p.parts.filter (fun t => t.card=2)).card=j at he
    subst j
    rfl

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
noncomputable def totalPairCount (n : ℕ) : ℕ :=
  Nat.card (SingletonPairAll (univ : Finset (Fin n)))

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem singletonPairAll_count_layers {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    Nat.card (SingletonPairAll s) =
      ∑ j ∈ range (s.card+1), singletonPairCount s.card j := by
  classical
  letI (j : Fin (s.card+1)) : Fintype (SingletonPairPartition s j.val) := by
    unfold SingletonPairPartition
    infer_instance
  rw [Nat.card_congr (singletonPairAll_layersEquiv s), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, singletonPairCount_actual_size,
    ← singletonPairCount_choose]
  exact Fin.sum_univ_eq_sum_range _ _

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem totalPairCount_layers (n : ℕ) :
    totalPairCount n = ∑ j ∈ range (n+1), singletonPairCount n j := by
  simpa only [totalPairCount, card_univ, Fintype.card_fin] using
    singletonPairAll_count_layers (univ : Finset (Fin n))

/-- This label-cardinality invariance uses only finite partitions and
subset counts, not a generating function or coefficient formula. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
theorem markedPairCount_by_subset_sizes {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (j : ℕ) :
    Nat.card (SingletonPairPartition s j) =
      ∑ k ∈ range (s.card+1), s.card.choose k * purePairCount k j := by
  classical
  letI (t : {t : Finset α // t ⊆ s}) :
      Fintype (PairOnlyPartition t.val j) := by
    unfold PairOnlyPartition PartitionsOfSize
    infer_instance
  rw [Nat.card_congr (singletonPairSubsetEquiv s j)]
  change Nat.card (Σ t : {t : Finset α // t ⊆ s}, PairOnlyPartition t.val j) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card,purePairCount_actual]
  rw [← Finset.sum_subtype s.powerset (fun t => mem_powerset) (fun t => purePairCount t.card j),
    Finset.sum_powerset_apply_card (fun k => purePairCount k j)]
  simp only [nsmul_eq_mul]
  rfl

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem singletonPairAll_count_combinatorial {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) :
    Nat.card (SingletonPairAll s) =
      ∑ j ∈ range (s.card+1), ∑ k ∈ range (s.card+1),
        s.card.choose k * purePairCount k j := by
  classical
  letI (j : Fin (s.card+1)) : Fintype (SingletonPairPartition s j.val) := by
    unfold SingletonPairPartition
    infer_instance
  rw [Nat.card_congr (singletonPairAll_layersEquiv s), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, markedPairCount_by_subset_sizes]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ range (s.card+1), s.card.choose k * purePairCount k j) _

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem singletonPairAll_count_invariant {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    Nat.card (SingletonPairAll s) = totalPairCount s.card := by
  rw [singletonPairAll_count_combinatorial]
  simpa only [totalPairCount, card_univ, Fintype.card_fin] using
    (singletonPairAll_count_combinatorial (univ : Finset (Fin s.card))).symm

/-- The actual distinguished block is chosen from the label set. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
def FirstBlockChoice {α : Type} [DecidableEq α] (s : Finset α) (x : α) : Type :=
  {b : Finset α // b ⊆ s ∧ x ∈ b ∧ (b.card = 1 ∨ b.card = 2)}

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
def FirstBlockSplit {α : Type} [DecidableEq α] (s : Finset α) (x : α) : Type :=
  Σ b : FirstBlockChoice s x, SingletonPairAll (s \ b.val)

/-- Removing an entire actual block leaves precisely the complementary labels. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
def removeActualBlock {α : Type} [DecidableEq α] {s : Finset α}
    (p : SingletonPairAll s) (b : Finset α) (hb : b ∈ p.val.parts) :
    SingletonPairAll (s \ b) := by
  have hsup : (p.val.parts.erase b).sup id = s \ b := by
    rw [Finset.sup_eq_biUnion]
    ext y
    simp only [mem_biUnion, mem_erase, id_eq, mem_sdiff]
    constructor
    · rintro ⟨c,⟨hcb,hc⟩,hyc⟩
      exact ⟨p.val.subset hc hyc, fun hyb => hcb (p.val.eq_of_mem_parts hc hb hyc hyb)⟩
    · rintro ⟨hys,hyb⟩
      obtain ⟨c,hc,hyc⟩ := p.val.exists_mem hys
      exact ⟨c,⟨fun hcb => hyb (hcb ▸ hyc),hc⟩,hyc⟩
  exact ⟨p.val.ofSubset (erase_subset _ _) hsup,
    fun t ht => p.property t ((mem_erase.mp ht).2)⟩

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem removeActualBlock_parts {α : Type} [DecidableEq α] {s : Finset α}
    (p : SingletonPairAll s) (b : Finset α) (hb : b ∈ p.val.parts) :
    (removeActualBlock p b hb).val.parts = p.val.parts.erase b := rfl

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
def splitFirstBlock {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s)
    (p : SingletonPairAll s) : FirstBlockSplit s x :=
  ⟨⟨p.val.part x,p.val.part_subset x,p.val.mem_part hx,
       p.property _ (p.val.part_mem.mpr hx)⟩,
     removeActualBlock p (p.val.part x) (p.val.part_mem.mpr hx)⟩

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
def joinFirstBlock {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (u : FirstBlockSplit s x) : SingletonPairAll s := by
  let b := u.1.val
  have hb : b ≠ ∅ := ne_empty_of_mem u.1.property.2.1
  have hd : Disjoint (s \ b) b := Finset.disjoint_sdiff.symm
  have hu : (s \ b) ⊔ b = s := sdiff_union_of_subset u.1.property.1
  refine ⟨u.2.val.extend hb hd hu, fun t ht => ?_⟩
  change t ∈ insert b u.2.val.parts at ht
  rcases mem_insert.mp ht with ht | ht
  · subst t
    exact u.1.property.2.2
  · exact u.2.property t ht

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem joinFirstBlock_parts {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (u : FirstBlockSplit s x) :
    (joinFirstBlock u).val.parts = insert u.1.val u.2.val.parts := rfl

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem FirstBlockSplit.ext_parts {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (u v : FirstBlockSplit s x) (ht : u.1.val = v.1.val)
    (hp : u.2.val.parts = v.2.val.parts) : u = v := by
  rcases u with ⟨⟨b,hb⟩,⟨P,hP⟩⟩
  rcases v with ⟨⟨c,hc⟩,⟨Q,hQ⟩⟩
  change b=c at ht
  subst c
  have he : P=Q := Finpartition.ext hp
  subst Q
  rfl

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem join_split_first {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s)
    (p : SingletonPairAll s) : joinFirstBlock (splitFirstBlock hx p) = p := by
  apply Subtype.ext
  apply Finpartition.ext
  rw [joinFirstBlock_parts]
  change insert (p.val.part x) (p.val.parts.erase (p.val.part x)) = p.val.parts
  exact insert_erase (p.val.part_mem.mpr hx)

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem split_join_first {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s)
    (u : FirstBlockSplit s x) : splitFirstBlock hx (joinFirstBlock u) = u := by
  have hb : (joinFirstBlock u).val.part x = u.1.val :=
    (joinFirstBlock u).val.part_eq_of_mem
      (by rw [joinFirstBlock_parts]; exact mem_insert_self _ _) u.1.property.2.1
  apply FirstBlockSplit.ext_parts
  · exact hb
  · change (joinFirstBlock u).val.parts.erase ((joinFirstBlock u).val.part x) = u.2.val.parts
    rw [hb,joinFirstBlock_parts]
    have hn : u.1.val ∉ u.2.val.parts := fun h =>
      (mem_sdiff.mp (u.2.val.subset h u.1.property.2.1)).2 u.1.property.2.1
    exact erase_insert hn

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
def distinguishedBlockEquiv {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s) :
    SingletonPairAll s ≃ FirstBlockSplit s x where
  toFun := splitFirstBlock hx
  invFun := joinFirstBlock
  left_inv := join_split_first hx
  right_inv := split_join_first hx

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
def makeFirstChoice {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s) :
    PUnit.{1} ⊕ ↥(s.erase x) → FirstBlockChoice s x
  | Sum.inl _ => ⟨{x},singleton_subset_iff.mpr hx,mem_singleton_self _,Or.inl (card_singleton _)⟩
  | Sum.inr y => ⟨{x,y.val},insert_subset hx (singleton_subset_iff.mpr (mem_erase.mp y.property).2),
       mem_insert_self _ _,Or.inr (by rw [card_insert_of_notMem,card_singleton]; simpa using
         (mem_erase.mp y.property).1.symm)⟩

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem makeFirstChoice_injective {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s) :
    Function.Injective (makeFirstChoice hx) := by
  intro a b h
  have he := congrArg Subtype.val h
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · change ({x} : Finset α) = {x,b.val} at he
    have hm : b.val ∈ ({x} : Finset α) := by rw [he]; simp
    exact False.elim ((mem_erase.mp b.property).1 (mem_singleton.mp hm))
  · change ({x,a.val} : Finset α) = {x} at he
    have hm : a.val ∈ ({x} : Finset α) := by rw [← he]; simp
    exact False.elim ((mem_erase.mp a.property).1 (mem_singleton.mp hm))
  · change ({x,a.val} : Finset α) = {x,b.val} at he
    have hm : a.val ∈ ({x,b.val} : Finset α) := by rw [← he]; simp
    apply congrArg Sum.inr
    apply Subtype.ext
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_erase.mp a.property).1)

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem makeFirstChoice_surjective {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s) :
    Function.Surjective (makeFirstChoice hx) := by
  intro b
  rcases b.property.2.2 with h1 | h2
  · obtain ⟨a,ha⟩ := card_eq_one.mp h1
    have he : x=a := mem_singleton.mp (ha ▸ b.property.2.1)
    subst a
    exact ⟨Sum.inl PUnit.unit,Subtype.ext ha.symm⟩
  · obtain ⟨a,c,hac,ha⟩ := card_eq_two.mp h2
    have hm : x ∈ ({a,c} : Finset α) := ha ▸ b.property.2.1
    rcases mem_insert.mp hm with he | he
    · subst a
      have hc : c ∈ s := b.property.1 (ha.symm ▸ (by simp : c ∈ ({x,c} : Finset α)))
      exact ⟨Sum.inr ⟨c,mem_erase.mpr ⟨hac.symm,hc⟩⟩,Subtype.ext ha.symm⟩
    · have he' : x=c := mem_singleton.mp he
      subst c
      have hA : a ∈ s := b.property.1 (ha.symm ▸ (by simp : a ∈ ({a,x} : Finset α)))
      exact ⟨Sum.inr ⟨a,mem_erase.mpr ⟨hac,hA⟩⟩,Subtype.ext (by change ({x,a} : Finset α) = b.val; rw [pair_comm]; exact ha.symm)⟩

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
noncomputable def firstChoiceEquiv {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s) :
    PUnit.{1} ⊕ ↥(s.erase x) ≃ FirstBlockChoice s x :=
  Equiv.ofBijective (makeFirstChoice hx) ⟨makeFirstChoice_injective hx,makeFirstChoice_surjective hx⟩


/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem distinguishedBlock_count {α : Type} [Fintype α] [DecidableEq α]
    {s : Finset α} {x : α} (hx : x ∈ s) :
    Nat.card (SingletonPairAll s) =
      totalPairCount (s.card-1) + (s.card-1)*totalPairCount (s.card-2) := by
  classical
  letI : Fintype (FirstBlockChoice s x) := by
    unfold FirstBlockChoice
    infer_instance
  letI (b : FirstBlockChoice s x) : Fintype (SingletonPairAll (s \ b.val)) := by
    unfold SingletonPairAll
    infer_instance
  rw [Nat.card_congr (distinguishedBlockEquiv hx)]
  change Nat.card (Σ b : FirstBlockChoice s x, SingletonPairAll (s \ b.val)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, singletonPairAll_count_invariant]
  rw [show (∑ b : FirstBlockChoice s x, totalPairCount (s \ b.val).card) =
      ∑ b : PUnit.{1} ⊕ ↥(s.erase x),
        totalPairCount (s \ (makeFirstChoice hx b).val).card from
    (Fintype.sum_equiv (firstChoiceEquiv hx) _ _ (fun _ => rfl)).symm]
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  have h1 (a : PUnit.{1}) : (s \ (makeFirstChoice hx (Sum.inl a)).val).card = s.card-1 := by
    change (s \ {x}).card = _
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),card_singleton]
  have h2 (a : ↥(s.erase x)) : (s \ (makeFirstChoice hx (Sum.inr a)).val).card = s.card-2 := by
    rw [card_sdiff_of_subset (makeFirstChoice hx (Sum.inr a)).property.1]
    change s.card - ({x,a.val}:Finset α).card = _
    rw [card_insert_of_notMem (by simpa using (mem_erase.mp a.property).1.symm),card_singleton]
  simp_rw [h1,h2]
  rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, card_erase_of_mem hx]
  rfl

/-- First proof: remove the distinguished label's actual block. No series
identity is invoked. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
theorem totalPairCount_combinatorial_recurrence (n : ℕ) :
    totalPairCount (n+2) = totalPairCount (n+1) + (n+1)*totalPairCount n := by
  have h := distinguishedBlock_count (s := (univ : Finset (Fin (n+2)))) (x := Fin.last (n+1)) (mem_univ _)
  rw [singletonPairAll_count_invariant,card_univ,Fintype.card_fin] at h
  simpa only [Nat.add_sub_cancel, show n+2-1=n+1 by omega] using h

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
noncomputable def unmarkedPairArgument : PowerSeries ℚ :=
  PowerSeries.X + PowerSeries.C (1/2 : ℚ) * PowerSeries.X^2

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem evaluate_marked_pair_series :
    (markedBlockSeries (fun j n => singletonPairCount n j)).map (Polynomial.evalRingHom (1:ℚ)) =
      countEGF totalPairCount := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, markedBlockSeries, PowerSeries.coeff_mk, map_sum,
    countEGF_coeff, totalPairCount_layers, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp [Polynomial.eval_monomial]

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem pairArgument_eval :
    singletonPairArgument.map (Polynomial.evalRingHom (1:ℚ)) = unmarkedPairArgument := by
  unfold singletonPairArgument unmarkedPairArgument
  simp only [map_add,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C]
  simp [Polynomial.eval_monomial]

/-- The mixed-coefficient substitution used by the marked structure equals
the same-ring exponential of the polynomial-coefficient argument. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
theorem pair_exp_same_ring :
    (PowerSeries.exp ℚ).subst singletonPairArgument =
      (PowerSeries.exp (Polynomial ℚ)).subst singletonPairArgument := by
  have ha : PowerSeries.HasSubst singletonPairArgument :=
    PowerSeries.HasSubst.of_constantCoeff_zero singletonPairArgument_const_zero
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_subst' ha,PowerSeries.coeff_subst' ha]
  apply finsum_congr
  intro k
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_exp, Algebra.smul_def, smul_eq_mul]
  rfl

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem pair_exp_eval :
    (PowerSeries.exp (Polynomial ℚ)).map (Polynomial.evalRingHom (1:ℚ)) = PowerSeries.exp ℚ := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_exp,PowerSeries.coeff_exp]
  simp [Polynomial.algebraMap_eq]

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem totalPairCount_egf :
    countEGF totalPairCount = (PowerSeries.exp ℚ).subst unmarkedPairArgument := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom (1:ℚ))) singletonPair_marked_egf
  rw [evaluate_marked_pair_series, pair_exp_same_ring] at h
  have ha : PowerSeries.HasSubst singletonPairArgument :=
    PowerSeries.HasSubst.of_constantCoeff_zero singletonPairArgument_const_zero
  have hm := PowerSeries.map_subst ha (h := Polynomial.evalRingHom (1:ℚ))
    (PowerSeries.exp (Polynomial ℚ))
  change PowerSeries.map (Polynomial.evalRingHom (1:ℚ)) ((PowerSeries.exp (Polynomial ℚ)).subst singletonPairArgument) =
    ((PowerSeries.exp (Polynomial ℚ)).map (Polynomial.evalRingHom (1:ℚ))).subst (singletonPairArgument.map (Polynomial.evalRingHom (1:ℚ))) at hm
  rw [hm,pair_exp_eval,pairArgument_eval] at h
  exact h

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem unmarkedPairArgument_const_zero : unmarkedPairArgument.constantCoeff = 0 := by
  simp [unmarkedPairArgument]

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem unmarkedPairArgument_derivative :
    PowerSeries.derivative ℚ unmarkedPairArgument = 1 + PowerSeries.X := by
  rw [unmarkedPairArgument, map_add,PowerSeries.derivative_X,
    Derivation.leibniz,PowerSeries.derivative_C,smul_zero,add_zero,
    Derivation.leibniz_pow,PowerSeries.derivative_X]
  simp only [Nat.reduceSubDiff, pow_one,smul_eq_mul, mul_one, nsmul_eq_mul]
  rw [← map_natCast PowerSeries.C 2,← mul_assoc,← map_mul]
  norm_num

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem totalPairCount_egf_derivative :
    PowerSeries.derivative ℚ (countEGF totalPairCount) =
      countEGF totalPairCount * (1+PowerSeries.X) := by
  rw [totalPairCount_egf,PowerSeries.derivative_subst ℚ
      (PowerSeries.HasSubst.of_constantCoeff_zero unmarkedPairArgument_const_zero),
      PowerSeries.derivative_exp,unmarkedPairArgument_derivative]

/-- Independent verification from differentiating the true EGF and
extracting a coefficient. No distinguished-block recurrence is used. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
theorem totalPairCount_egf_recurrence (n : ℕ) :
    totalPairCount (n+2) = totalPairCount (n+1) + (n+1)*totalPairCount n := by
  have h := congrArg (PowerSeries.coeff (n+1)) totalPairCount_egf_derivative
  rw [PowerSeries.coeff_derivative] at h
  conv at h =>
    rhs
    rw [mul_add,mul_one,map_add, ← pow_one (PowerSeries.X : PowerSeries ℚ),
      PowerSeries.coeff_mul_X_pow', if_pos (by omega : 1 ≤ n+1),Nat.add_sub_cancel]
  simp only [countEGF_coeff,Nat.cast_add,Nat.cast_one] at h
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n:ℚ)+1 ≠ 0 := by positivity
  have hm : (n:ℚ)+1+1 ≠ 0 := by positivity
  rw [show n+1+1 = n+2 by omega,show (n+2).factorial = (n+2)*(n+1).factorial by rw [Nat.factorial_succ],
     Nat.factorial_succ n] at h
  push_cast at h
  have h2 : (totalPairCount (n+2):ℚ) =
      (totalPairCount (n+1):ℚ) + ((n:ℚ)+1)*(totalPairCount n:ℚ) := by
    field_simp [hf,hn,hm] at h
    nlinarith
  exact_mod_cast h2

/-- Original range n ≥ 2 of the combinatorial recurrence. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
theorem totalPairCount_recurrence (n : ℕ) (hn : 2 ≤ n) :
    totalPairCount n = totalPairCount (n-1) + (n-1)*totalPairCount (n-2) := by
  simpa only [show n-2+2=n by omega,show n-2+1=n-1 by omega] using
    totalPairCount_combinatorial_recurrence (n-2)

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem singletonPairAll_small_count {α : Type} [DecidableEq α] (s : Finset α)
    (hs : s.card ≤ 1) : Nat.card (SingletonPairAll s) = 1 := by
  let b : SingletonPairAll s := ⟨⊥,fun t ht => Or.inl (by
    obtain ⟨y,_,rfl⟩ := Finpartition.mem_bot_iff.mp ht
    exact card_singleton _)⟩
  letI : Unique (SingletonPairAll s) := {
    default := b
    uniq := fun p => by
      apply Subtype.ext
      apply Finpartition.ext
      change p.val.parts = (⊥ : Finpartition s).parts
      ext t
      rw [Finpartition.mem_bot_iff]
      constructor
      · intro ht
        have ht1 : t.card=1 := by
          have hpos := card_pos.mpr (p.val.nonempty_of_mem_parts ht)
          have hle := (card_le_card (p.val.subset ht)).trans hs
          omega
        obtain ⟨y,rfl⟩ := card_eq_one.mp ht1
        exact ⟨y,p.val.subset ht (mem_singleton_self _),rfl⟩
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨c,hc,hyc⟩ := p.val.exists_mem hy
        have hc1 : c.card=1 := by
          have hpos := card_pos.mpr ⟨y,hyc⟩
          have hle := (card_le_card (p.val.subset hc)).trans hs
          omega
        obtain ⟨z,rfl⟩ := card_eq_one.mp hc1
        have he : y=z := mem_singleton.mp hyc
        simpa only [he] using hc }
  exact Nat.card_unique

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem totalPairCount_initial : totalPairCount 0 = 1 ∧ totalPairCount 1 = 1 := by
  constructor
  · exact singletonPairAll_small_count _ (by simp)
  · exact singletonPairAll_small_count _ (by simp)

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem totalPairCount_values :
    totalPairCount 2 = 2 ∧ totalPairCount 3 = 4 ∧ totalPairCount 4 = 10 ∧
    totalPairCount 5 = 26 ∧ totalPairCount 6 = 76 := by
  have h0 := totalPairCount_initial.1
  have h1 := totalPairCount_initial.2
  have h2 := totalPairCount_combinatorial_recurrence 0
  have h3 := totalPairCount_combinatorial_recurrence 1
  have h4 := totalPairCount_combinatorial_recurrence 2
  have h5 := totalPairCount_combinatorial_recurrence 3
  have h6 := totalPairCount_combinatorial_recurrence 4
  norm_num at h2 h3 h4 h5 h6
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- On four labels the choice of a partner for the distinguished label
forces the remaining pair. This is independent of the factorial formula. 
Math Workspace anchor: h-3559aef3ca4cfab4
-/
def makeFourPair {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (hs : s.card = 4) (hx : x ∈ s) (y : ↥(s.erase x)) :
    PairOnlyPartition s 2 := by
  let b := (makeFirstChoice hx (Sum.inr y)).val
  have hb : b.card = 2 := by
    change ({x,y.val}:Finset α).card = 2
    rw [card_insert_of_notMem (by simpa using (mem_erase.mp y.property).1.symm),card_singleton]
  have hsub : b ⊆ s := (makeFirstChoice hx (Sum.inr y)).property.1
  have hc : (s \ b).card = 2 := by rw [card_sdiff_of_subset hsub,hs,hb]
  have hne : s \ b ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
  have hne' : b ≠ ∅ := ne_empty_of_mem (mem_insert_self x ({y.val}:Finset α))
  let q := (Finpartition.indiscrete hne).extend hne'
    Finset.disjoint_sdiff.symm (sdiff_union_of_subset hsub)
  have hp : q.parts = {b,s \ b} := rfl
  refine ⟨⟨q,?_⟩,?_⟩
  · rw [hp,card_insert_of_notMem,card_singleton]
    exact fun h => hne' (Finset.disjoint_sdiff.eq_bot_of_le (mem_singleton.mp h).le)
  · intro t ht
    change t ∈ q.parts at ht
    rw [hp] at ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hb
    · rw [mem_singleton.mp ht,hc]

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem makeFourPair_parts {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (hs : s.card=4) (hx : x ∈ s) (y : ↥(s.erase x)) :
    (makeFourPair hs hx y).val.val.parts = {{x,y.val},s \ {x,y.val}} := rfl

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem makeFourPair_part {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (hs : s.card=4) (hx : x ∈ s) (y : ↥(s.erase x)) :
    (makeFourPair hs hx y).val.val.part x = {x,y.val} :=
  (makeFourPair hs hx y).val.val.part_eq_of_mem
    (by rw [makeFourPair_parts]; exact mem_insert_self _ _) (mem_insert_self _ _)

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem makeFourPair_bijective {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (hs : s.card=4) (hx : x ∈ s) : Function.Bijective (makeFourPair hs hx) := by
  constructor
  · intro y z h
    have he : ({x,y.val}:Finset α) = {x,z.val} := by
      rw [← makeFourPair_part hs hx y, ← makeFourPair_part hs hx z,h]
    have he' : makeFirstChoice hx (Sum.inr y) = makeFirstChoice hx (Sum.inr z) :=
      Subtype.ext he
    exact Sum.inr.inj (makeFirstChoice_injective hx he')
  · intro p
    let b := p.val.val.part x
    have hbm : b ∈ p.val.val.parts := p.val.val.part_mem.mpr hx
    have hb : b.card=2 := p.property _ hbm
    let bc : FirstBlockChoice s x :=
      ⟨b,p.val.val.part_subset x,p.val.val.mem_part hx,Or.inr hb⟩
    obtain ⟨c,hc⟩ := makeFirstChoice_surjective hx bc
    rcases c with c | y
    · have he : ({x}:Finset α)=b := congrArg Subtype.val hc
      rw [← he,card_singleton] at hb
      omega
    · have he : ({x,y.val}:Finset α)=b := congrArg Subtype.val hc
      let pp : SingletonPairAll s :=
        ⟨p.val.val,fun t ht => Or.inr (p.property t ht)⟩
      let q := removeActualBlock pp b hbm
      have hq : q.val.parts.card = 1 := by
        change (p.val.val.parts.erase b).card = 1
        rw [card_erase_of_mem hbm,p.val.property]
      obtain ⟨c,hc'⟩ := card_eq_one.mp hq
      have hc'' : c=s \ b := by
        have hsup := q.val.sup_parts
        rw [hc',Finset.sup_singleton,id_eq] at hsup
        exact hsup
      refine ⟨y,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Finpartition.ext
      rw [makeFourPair_parts,he,← hc'',← hc']
      change insert b (p.val.val.parts.erase b) = p.val.val.parts
      exact insert_erase hbm

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem purePairCount_four_combinatorial : purePairCount 4 2 = 3 := by
  let x : Fin 4 := Fin.last 3
  have hx : x ∈ (univ : Finset (Fin 4)) := mem_univ _
  have hs : (univ : Finset (Fin 4)).card=4 := by simp
  rw [purePairCount,← Nat.card_congr (Equiv.ofBijective
    (makeFourPair hs hx) (makeFourPair_bijective hs hx)),
    Nat.card_eq_fintype_card,Fintype.card_coe,card_erase_of_mem hx,hs]

/-- Math Workspace anchor: h-3559aef3ca4cfab4 -/
theorem totalPairCount_six_two_pairs :
    singletonPairCount 6 2 = 45 ∧ purePairCount 4 2 = 3 ∧
    singletonPairCount 6 2 = (6:ℕ).choose 4 * 3 := by
  have h := singletonPairCount_exact 6 2 (by decide)
  norm_num [Nat.factorial_succ] at h
  have h45 : singletonPairCount 6 2=45 := by exact_mod_cast h
  have hp3 := purePairCount_four_combinatorial
  have hh := singletonPairCount_choose 6 2
  norm_num at hh
  exact ⟨h45,hp3, by rw [hh,hp3]⟩

end MathLibrary.AnalyticCombinatorics
