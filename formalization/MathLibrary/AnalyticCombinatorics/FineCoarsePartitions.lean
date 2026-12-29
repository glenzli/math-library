import MathLibrary.AnalyticCombinatorics.StirlingPartitions
import Mathlib.Data.Setoid.Partition

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators

/-- Relabel true equivalence relations using the inverse label bijection.
On finite sets these are precisely the genuine unordered partitions. 
Math Workspace anchor: h-ad9de88e620360a7
-/
def partitionLabelledClass : LabelledClass where
  obj α := Setoid α
  finite α := Finite.of_injective (fun r : Setoid α => r.r) (by
    intro r t h
    exact Setoid.ext (fun a b => Iff.of_eq (congrFun (congrFun h a) b)))
  relabel e := {
    toFun := Setoid.comap e.symm
    invFun := Setoid.comap e
    left_inv := fun r => Setoid.ext (fun a b => by
      change r (e.symm (e a)) (e.symm (e b)) ↔ r a b
      simp)
    right_inv := fun r => Setoid.ext (fun a b => by
      change r (e (e.symm a)) (e (e.symm b)) ↔ r a b
      simp) }
  relabel_refl _ := Equiv.ext (fun r => Setoid.ext (fun a b => by rfl))
  relabel_trans _ _ := Equiv.ext (fun r => Setoid.ext (fun a b => by rfl))

/-- The actual blocks of a finite setoid and the relation of membership
in the same actual finite partition block are inverse constructions. 
Math Workspace anchor: h-ad9de88e620360a7
-/
noncomputable def setoidFinpartitionEquiv (α : Type) [Fintype α] [DecidableEq α] :
    Setoid α ≃ Finpartition (univ : Finset α) := by
  classical
  refine {
    toFun := fun r => Finpartition.ofSetoid r
    invFun := fun p => Setoid.ker p.part
    left_inv := ?_
    right_inv := ?_ }
  · intro r
    apply Setoid.ext
    intro a b
    change (Setoid.ker (Finpartition.ofSetoid r).part) a b ↔ r a b
    rw [Setoid.ker_def]
    rw [← (Finpartition.ofSetoid r).mem_part_iff_part_eq_part (mem_univ a) (mem_univ b),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨r.symm',r.symm'⟩
  · intro p
    have h (a : α) :
        (Finpartition.ofSetoid (Setoid.ker p.part)).part a = p.part a := by
      ext b
      rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def,
        p.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]
      exact eq_comm
    apply Finpartition.ext
    ext t
    constructor
    · intro ht
      obtain ⟨a,_,ha⟩ :=
        (Finpartition.ofSetoid (Setoid.ker p.part)).part_surjOn ht
      change (Finpartition.ofSetoid (Setoid.ker p.part)).part a = t at ha
      rw [h] at ha
      exact ha ▸ p.part_mem.mpr (mem_univ a)
    · intro ht
      obtain ⟨a,_,ha⟩ := p.part_surjOn ht
      have hp : (Finpartition.ofSetoid (Setoid.ker p.part)).part a ∈
          (Finpartition.ofSetoid (Setoid.ker p.part)).parts :=
        (Finpartition.ofSetoid (Setoid.ker p.part)).part_mem.mpr (mem_univ a)
      rwa [h,ha] at hp

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem partitionLabelled_count (n : ℕ) :
    partitionLabelledClass.count n = bellPartitionCount n :=
  Nat.card_congr (setoidFinpartitionEquiv (Fin n))

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem partitionLabelled_egf :
    partitionLabelledClass.egf = (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
  have h : partitionLabelledClass.count = bellPartitionCount :=
    funext partitionLabelled_count
  rw [LabelledClass.egf, h, bellPartitionCount_egf]

/-- A fine partition of the actual labels, followed by an actual partition
of its block-label set. Each coarse part is a nonempty group of fine blocks;
the fine labels and all coarse grouping information are retained. -/
def FineCoarseStructure {α : Type} [DecidableEq α] (s : Finset α) : Type :=
  Σ p : Finpartition s, Finpartition (univ : Finset ↥p.parts)

/-- Union the fine label sets which belong to a single actual coarse block
of the block-labelled partition. -/
def mergedLabelSet {α : Type} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) (b : Finset ↥p.parts) : Finset α :=
  b.biUnion Subtype.val

/-- The union retains exactly which fine blocks were merged: each of
those actual blocks is nonempty and fine blocks are disjoint. 
Math Workspace anchor: h-ad9de88e620360a7
-/
theorem mergedLabelSet_injective {α : Type} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) : Function.Injective (mergedLabelSet p) := by
  intro b c h
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts t.property
    have hm : x ∈ mergedLabelSet p b := mem_biUnion.mpr ⟨t,ht,hx⟩
    rw [h] at hm
    obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp hm
    have he : v = t := Subtype.ext (p.eq_of_mem_parts v.property t.property hxv hx)
    exact he ▸ hv
  · intro ht
    obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts t.property
    have hm : x ∈ mergedLabelSet p c := mem_biUnion.mpr ⟨t,ht,hx⟩
    rw [← h] at hm
    obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp hm
    have he : v = t := Subtype.ext (p.eq_of_mem_parts v.property t.property hxv hx)
    exact he ▸ hv

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem mergedGroup_unique {α : Type} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) (q : Finpartition (univ : Finset ↥p.parts))
    (x : α) (hx : x ∈ s) :
    ∃! b, b ∈ q.parts ∧ x ∈ mergedLabelSet p b := by
  obtain ⟨t, ⟨ht,hxt⟩, htuniq⟩ := p.existsUnique_mem hx
  let u : ↥p.parts := ⟨t,ht⟩
  obtain ⟨b, ⟨hb,hub⟩, hbuniq⟩ := q.existsUnique_mem (mem_univ u)
  refine ⟨b, ⟨hb, mem_biUnion.mpr ⟨u,hub,hxt⟩⟩, ?_⟩
  rintro c ⟨hc,hxc⟩
  obtain ⟨v,hvc,hxv⟩ := mem_biUnion.mp hxc
  have hvu : v = u := Subtype.ext (htuniq v.val ⟨v.property,hxv⟩)
  exact hbuniq _ ⟨hc,hvu ▸ hvc⟩

/-- The actual coarsened partition on the original labels, not just on the
block names. Its blocks are unions of the actual fine blocks in each group. 
Math Workspace anchor: h-ad9de88e620360a7
-/
def mergedCoarsePartition {α : Type} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) (q : Finpartition (univ : Finset ↥p.parts)) : Finpartition s := by
  refine Finpartition.ofExistsUnique (q.parts.image (mergedLabelSet p)) ?_ ?_ ?_
  · intro c hc x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hc
    obtain ⟨t,_,hxt⟩ := mem_biUnion.mp hx
    exact p.subset t.property hxt
  · intro x hx
    obtain ⟨b,⟨hb,hxb⟩,hu⟩ := mergedGroup_unique p q x hx
    refine ⟨mergedLabelSet p b, ⟨mem_image.mpr ⟨b,hb,rfl⟩,hxb⟩, ?_⟩
    rintro c ⟨hc,hxc⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    rw [hu _ ⟨hd,hxc⟩]
  · intro h
    obtain ⟨b,hb,he⟩ := mem_image.mp h
    obtain ⟨t,ht⟩ := q.nonempty_of_mem_parts hb
    obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts t.property
    have hm : x ∈ mergedLabelSet p b := mem_biUnion.mpr ⟨t,ht,hx⟩
    rw [he] at hm
    exact notMem_empty _ hm

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem mergedCoarse_coarsens {α : Type} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) (q : Finpartition (univ : Finset ↥p.parts)) :
    p ≤ mergedCoarsePartition p q := by
  intro t ht
  let u : ↥p.parts := ⟨t,ht⟩
  obtain ⟨b,hb,hub⟩ := q.exists_mem (mem_univ u)
  refine ⟨mergedLabelSet p b, mem_image.mpr ⟨b,hb,rfl⟩, ?_⟩
  intro x hx
  exact mem_biUnion.mpr ⟨u,hub,hx⟩

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem mergedCoarsePartition_injective {α : Type} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) :
    Function.Injective (mergedCoarsePartition p) := by
  intro q r h
  apply Finpartition.ext
  have hp := congrArg Finpartition.parts h
  change q.parts.image (mergedLabelSet p) = r.parts.image (mergedLabelSet p) at hp
  exact (Finset.image_inj (mergedLabelSet_injective p)).mp hp

/-- Conversely every actual coarsening groups the genuine fine blocks by
their containing coarse block. This recovers every coarse partition. 
Math Workspace anchor: h-ad9de88e620360a7
-/
theorem mergedCoarsePartition_surjective_coarsenings {α : Type} [DecidableEq α]
    {s : Finset α} (p q : Finpartition s) (hpq : p ≤ q) :
    ∃ r : Finpartition (univ : Finset ↥p.parts), mergedCoarsePartition p r = q := by
  classical
  let target : ↥p.parts → ↥q.parts := fun t =>
    ⟨Classical.choose (hpq t.property), (Classical.choose_spec (hpq t.property)).1⟩
  have hsubset (t : ↥p.parts) : t.val ⊆ (target t).val :=
    (Classical.choose_spec (hpq t.property)).2
  have hsurj : Function.Surjective target := by
    intro d
    obtain ⟨t,ht,htd⟩ := Finpartition.exists_le_of_le hpq d.property
    obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts ht
    let u : ↥p.parts := ⟨t,ht⟩
    exact ⟨u, Subtype.ext (q.eq_of_mem_parts (target u).property d.property
      (hsubset u hx) (htd hx))⟩
  let r := Finpartition.ofSetoid (Setoid.ker target)
  have hunion (u : ↥p.parts) : mergedLabelSet p (r.part u) = (target u).val := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
      have hu : target u = target t :=
        Setoid.ker_def.mp (Finpartition.mem_part_ofSetoid_iff_rel.mp ht)
      rw [hu]
      exact hsubset t hxt
    · intro hx
      obtain ⟨t,ht,hxt⟩ := p.exists_mem (q.subset (target u).property hx)
      let v : ↥p.parts := ⟨t,ht⟩
      have hvu : target u = target v := by
        apply Subtype.ext
        exact q.eq_of_mem_parts (target u).property (target v).property hx (hsubset v hxt)
      have hvr : v ∈ r.part u :=
        Finpartition.mem_part_ofSetoid_iff_rel.mpr (Setoid.ker_def.mpr hvu)
      exact mem_biUnion.mpr ⟨v,hvr,hxt⟩
  refine ⟨r, Finpartition.ext ?_⟩
  change r.parts.image (mergedLabelSet p) = q.parts
  ext d
  constructor
  · intro hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨u,hu⟩ := r.nonempty_of_mem_parts hb
    rw [← r.part_eq_of_mem hb hu, hunion]
    exact (target u).property
  · intro hd
    obtain ⟨u,hu⟩ := hsurj ⟨d,hd⟩
    refine mem_image.mpr ⟨r.part u, r.part_mem.mpr (mem_univ _), ?_⟩
    rw [hunion,hu]

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
noncomputable def mergedCoarsePartition_equiv {α : Type} [DecidableEq α]
    {s : Finset α} (p : Finpartition s) :
    Finpartition (univ : Finset ↥p.parts) ≃ {q : Finpartition s // p ≤ q} :=
  Equiv.ofBijective (fun r => ⟨mergedCoarsePartition p r, mergedCoarse_coarsens p r⟩) (by
    constructor
    · intro r t h
      exact mergedCoarsePartition_injective p (congrArg Subtype.val h)
    · intro q
      obtain ⟨r,hr⟩ := mergedCoarsePartition_surjective_coarsenings p q.val q.property
      exact ⟨r,Subtype.ext hr⟩)

/-- Consequently the block-grouping model and the literal pair of an actual
fine partition and a coarser actual partition of the original labels are
equivalent as types of structures. 
Math Workspace anchor: h-ad9de88e620360a7
-/
noncomputable def fineCoarseActualEquiv {α : Type} [DecidableEq α] (s : Finset α) :
    FineCoarseStructure s ≃ (Σ p : Finpartition s, {q : Finpartition s // p ≤ q}) :=
  Equiv.sigmaCongrRight mergedCoarsePartition_equiv

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarse_extremes {α : Type} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) :
    (⊥ : Finpartition (univ : Finset ↥p.parts)).parts.card = p.parts.card ∧
    (⊤ : Finpartition (univ : Finset ↥p.parts)).parts.card =
      (if p.parts.card = 0 then 0 else 1) := by
  constructor
  · rw [Finpartition.card_bot (univ : Finset ↥p.parts), Finset.card_univ, Fintype.card_coe]
  · by_cases h : p.parts.card = 0
    · have hu : (univ : Finset ↥p.parts) = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_univ, Fintype.card_coe, h]
      have ht := (Finpartition.parts_eq_empty_iff
        (P := (⊤ : Finpartition (univ : Finset ↥p.parts)))).2 hu
      rw [ht, Finset.card_empty, if_pos h]
    · have hu : (univ : Finset ↥p.parts) ≠ ∅ := by
        intro he
        have hc : (univ : Finset ↥p.parts).card = 0 := Finset.card_eq_zero.mpr he
        rw [Finset.card_univ, Fintype.card_coe] at hc
        exact h hc
      have hle : (⊤ : Finpartition (univ : Finset ↥p.parts)).parts.card ≤ 1 :=
        Finset.card_le_one.mpr (fun a ha b hb =>
          (Finpartition.parts_top_subsingleton (univ : Finset ↥p.parts)) ha hb)
      have hge : 1 ≤ (⊤ : Finpartition (univ : Finset ↥p.parts)).parts.card :=
        Finset.one_le_card.mpr ((⊤ : Finpartition (univ : Finset ↥p.parts)).parts_nonempty hu)
      rw [if_neg h]
      omega


def FineCoarseFixed {α : Type} [DecidableEq α] (s : Finset α) (k : ℕ) : Type :=
  Σ p : PartitionsOfSize s k, Finpartition (univ : Finset ↥p.val.parts)

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
noncomputable def fineCoarseCompositionEquiv {α : Type} [DecidableEq α] (s : Finset α) :
    CompositeStructure oneNonemptyBlockClass partitionLabelledClass s ≃ FineCoarseStructure s where
  toFun p := ⟨p.1, setoidFinpartitionEquiv _ p.2.2⟩
  invFun p := ⟨p.1, (fun t => ⟨by
    obtain ⟨x,hx⟩ := p.1.nonempty_of_mem_parts t.property
    exact ⟨⟨x,hx⟩⟩⟩), (setoidFinpartitionEquiv _).symm p.2⟩
  left_inv p := by
    rcases p with ⟨p,d,r⟩
    dsimp only
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Prod.ext
    · letI (β : Type) : Subsingleton (oneNonemptyBlockClass.obj β) := by
        change Subsingleton (PLift (Nonempty β))
        infer_instance
      apply Subsingleton.elim
    · exact (setoidFinpartitionEquiv _).symm_apply_apply r
  right_inv p := by
    rcases p with ⟨p,r⟩
    dsimp only
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    exact (setoidFinpartitionEquiv _).apply_symm_apply r

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
noncomputable def fineCoarseFixedEquiv {α : Type} [DecidableEq α] (s : Finset α) (k : ℕ) :
    CompositeFixed oneNonemptyBlockClass partitionLabelledClass s k ≃ FineCoarseFixed s k where
  toFun p := ⟨p.1, setoidFinpartitionEquiv _ p.2.2⟩
  invFun p := ⟨p.1, (fun t => ⟨by
    obtain ⟨x,hx⟩ := p.1.val.nonempty_of_mem_parts t.property
    exact ⟨⟨x,hx⟩⟩⟩), (setoidFinpartitionEquiv _).symm p.2⟩
  left_inv p := by
    rcases p with ⟨p,d,r⟩
    dsimp only
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Prod.ext
    · letI (β : Type) : Subsingleton (oneNonemptyBlockClass.obj β) := by
        change Subsingleton (PLift (Nonempty β))
        infer_instance
      apply Subsingleton.elim
    · exact (setoidFinpartitionEquiv _).symm_apply_apply r
  right_inv p := by
    rcases p with ⟨p,r⟩
    dsimp only
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    exact (setoidFinpartitionEquiv _).apply_symm_apply r

noncomputable def fineCoarseCount (n : ℕ) : ℕ :=
  Nat.card (FineCoarseStructure (univ : Finset (Fin n)))

noncomputable def fineCoarseLayerCount (n k : ℕ) : ℕ :=
  Nat.card (FineCoarseFixed (univ : Finset (Fin n)) k)

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarseCount_finite {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    Finite (FineCoarseStructure s) := by
  letI : Finite (CompositeStructure oneNonemptyBlockClass partitionLabelledClass s) :=
    compositeStructure_finite _ _ _
  exact Finite.of_injective (fineCoarseCompositionEquiv s).symm (fineCoarseCompositionEquiv s).symm.injective

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarseComposition_count (n : ℕ) :
    fineCoarseCount n = compositeCount oneNonemptyBlockClass partitionLabelledClass n :=
  (Nat.card_congr (fineCoarseCompositionEquiv _)).symm

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarseLayer_count (n k : ℕ) :
    fineCoarseLayerCount n k = partitionCount n k * bellPartitionCount k := by
  rw [fineCoarseLayerCount, ← Nat.card_congr (fineCoarseFixedEquiv _ _),
    compositeFixed_card, partitionLabelled_count]
  congr 1
  exact (partitionCount_eq_unordered n k).symm

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarseCount_layers (n : ℕ) :
    fineCoarseCount n = ∑ k ∈ range (n+1), fineCoarseLayerCount n k := by
  rw [fineCoarseComposition_count, compositeCount_eq]
  simp_rw [fineCoarseLayer_count, partitionCount_eq_unordered, partitionLabelled_count]

/-- Apply the actual composition theorem to the actual labelled partition
class; subsequently compose the actual formal exponential substitutions. 
Math Workspace anchor: h-ad9de88e620360a7
-/
theorem fineCoarse_egf :
    countEGF fineCoarseCount =
      (PowerSeries.exp ℚ).subst
        ((PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) - 1) := by
  have h : fineCoarseCount = compositeCount oneNonemptyBlockClass partitionLabelledClass :=
    funext fineCoarseComposition_count
  rw [h, labelledComposition_egf _ _ (by rw [oneNonemptyBlock_count]; rfl),
    partitionLabelled_egf, oneNonemptyBlock_egf]
  have hs : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      change (PowerSeries.exp ℚ - 1).constantCoeff = 0
      simp)
  rw [PowerSeries.subst_comp_subst_apply hs hs, PowerSeries.subst_sub hs]
  have ho : (1 : PowerSeries ℚ).subst (PowerSeries.exp ℚ - 1) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hs]
    exact map_one _
  rw [ho]

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarseCount_label_invariant {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) : Nat.card (FineCoarseStructure s) = fineCoarseCount s.card := by
  rw [← Nat.card_congr (fineCoarseCompositionEquiv s), fineCoarseComposition_count]
  exact compositeCount_label_invariant _ _ (by rw [oneNonemptyBlock_count]; rfl) s

/-- The direct classification of true three-label fine partitions uses their
actual block numbers, and the actual Bell count of each block type. 
Math Workspace anchor: h-ad9de88e620360a7
-/
theorem fineCoarse_three_fine_and_outer_counts :
    partitionCount 3 3 = 1 ∧ bellPartitionCount 3 = 5 ∧
    partitionCount 3 2 = 3 ∧ bellPartitionCount 2 = 2 ∧
    partitionCount 3 1 = 1 ∧ bellPartitionCount 1 = 1 := by
  have hf3 : partitionCount 3 3 = 1 := by
    rw [partitionCount_eq_stirlingSecond, Nat.stirlingSecond_self]
  have hf2 : partitionCount 3 2 = 3 := by
    rw [partitionCount_eq_stirlingSecond, Nat.stirlingSecond_succ_self_left]
    decide
  have hf1 : partitionCount 3 1 = 1 := by
    rw [partitionCount_eq_stirlingSecond, Nat.stirlingSecond_one_right]
  have hb3 : bellPartitionCount 3 = 5 := by
    rw [bellPartitionCount_sum_stirlingSecond]
    decide
  have hb2 : bellPartitionCount 2 = 2 := by
    rw [bellPartitionCount_sum_stirlingSecond]
    decide
  have hb1 : bellPartitionCount 1 = 1 := by
    rw [bellPartitionCount_sum_stirlingSecond]
    decide
  exact ⟨hf3,hb3,hf2,hb2,hf1,hb1⟩

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarse_three_layers :
    fineCoarseLayerCount 3 0 = 0 ∧ fineCoarseLayerCount 3 1 = 1 ∧
      fineCoarseLayerCount 3 2 = 6 ∧ fineCoarseLayerCount 3 3 = 5 := by
  obtain ⟨h3,b3,h2,b2,h1,b1⟩ := fineCoarse_three_fine_and_outer_counts
  simp [fineCoarseLayer_count, partitionCount_zero_blocks, h3,b3,h2,b2,h1,b1]

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarse_three_actual : fineCoarseCount 3 = 12 := by
  obtain ⟨h0,h1,h2,h3⟩ := fineCoarse_three_layers
  rw [fineCoarseCount_layers]
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3]

/-- Math Workspace anchor: h-ad9de88e620360a7 -/
theorem fineCoarse_three_egf_coeff :
    (Nat.factorial 3 : ℚ) * PowerSeries.coeff 3
      ((PowerSeries.exp ℚ).subst
        ((PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) - 1)) = 12 := by
  rw [← fineCoarse_egf, countEGF_coeff, fineCoarse_three_actual]
  have h : (Nat.factorial 3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  norm_num

end MathLibrary.AnalyticCombinatorics
