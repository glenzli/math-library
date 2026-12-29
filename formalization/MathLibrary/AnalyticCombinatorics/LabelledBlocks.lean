import MathLibrary.AnalyticCombinatorics.LabelledProducts
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators

/-- The actual indexed nonempty blocks partitioning the specified set of labels. -/
def IndexedBlocks {α : Type} (s : Finset α) (k : ℕ) : Type :=
  {f : Fin k → Finset α // (∀ i, f i ⊆ s) ∧
    (∀ x ∈ s, ∃! i, x ∈ f i) ∧ (∀ i, (f i).Nonempty)}

namespace IndexedBlocks
variable {α : Type} [DecidableEq α] {s : Finset α} {k : ℕ}

omit [DecidableEq α] in
/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem block_injective (p : IndexedBlocks s k) : Function.Injective p.val := by
  intro i j hij
  obtain ⟨x, hx⟩ := p.property.2.2 i
  exact (p.property.2.1 x (p.property.1 i hx)).unique hx (hij ▸ hx)

def first (p : IndexedBlocks s (k+1)) : {t : Finset α // t ⊆ s ∧ t.Nonempty} :=
  ⟨p.val 0, p.property.1 0, p.property.2.2 0⟩

def tail (p : IndexedBlocks s (k+1)) : IndexedBlocks (s \ p.val 0) k := by
  refine ⟨fun i => p.val i.succ, ?_, ?_, ?_⟩
  · intro i x hx
    refine mem_sdiff.mpr ⟨p.property.1 i.succ hx, ?_⟩
    intro h0
    exact Fin.succ_ne_zero i ((p.property.2.1 x (p.property.1 i.succ hx)).unique hx h0)
  · intro x hx
    obtain ⟨i, hi, hu⟩ := p.property.2.1 x (mem_sdiff.mp hx).1
    refine Fin.cases ?_ (fun j => ?_) i hi hu
    · intro h _
      exact False.elim ((mem_sdiff.mp hx).2 h)
    · intro hj huniq
      refine ⟨j, hj, fun l hl => ?_⟩
      exact Fin.succ_injective k (huniq l.succ hl)
  · intro i
    exact p.property.2.2 i.succ

def cons (t : {t : Finset α // t ⊆ s ∧ t.Nonempty})
    (p : IndexedBlocks (s \ t.val) k) : IndexedBlocks s (k+1) := by
  refine ⟨Fin.cons t.val p.val, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using t.property.1
    · simpa only [Fin.cons_succ] using (p.property.1 j).trans sdiff_subset
  · intro x hx
    by_cases h : x ∈ t.val
    · refine ⟨0, by simpa only [Fin.cons_zero] using h, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro _
        rfl
      · intro hj
        rw [Fin.cons_succ] at hj
        exact False.elim ((mem_sdiff.mp (p.property.1 j hj)).2 h)
    · obtain ⟨j, hj, hu⟩ := p.property.2.1 x (mem_sdiff.mpr ⟨hx,h⟩)
      refine ⟨j.succ, by simpa only [Fin.cons_succ] using hj, ?_⟩
      intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · intro hi
        exact False.elim (h (by simpa only [Fin.cons_zero] using hi))
      · intro hl
        exact congrArg Fin.succ (hu l (by simpa only [Fin.cons_succ] using hl))
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using t.property.2
    · simpa only [Fin.cons_succ] using p.property.2.2 j

/-- Split an actual indexed partition into its first nonempty block and the
remaining indexed partition on the exact set difference. 
Math Workspace anchor: h-d850830023fd6f54
-/
def splitEquiv (s : Finset α) (k : ℕ) :
    IndexedBlocks s (k+1) ≃
      Σ t : {t : Finset α // t ⊆ s ∧ t.Nonempty}, IndexedBlocks (s \ t.val) k where
  toFun p := ⟨p.first, p.tail⟩
  invFun p := cons p.1 p.2
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [cons, first, tail]
  right_inv p := by
    rcases p with ⟨t,p⟩
    refine Sigma.ext (by apply Subtype.ext; simp [first, cons]) ?_
    apply heq_of_eq
    apply Subtype.ext
    funext i
    simp [tail, cons]

end IndexedBlocks

/-- All the genuine local decorations, with their original block labels. -/
def OrderedDecorated {α : Type} (A : LabelledClass) (s : Finset α) (k : ℕ) : Type :=
  Σ p : IndexedBlocks s k, ∀ i : Fin k, A.obj (↥(p.val i))

noncomputable instance {α : Type} [Fintype α] (s : Finset α) (k : ℕ) :
    Fintype (IndexedBlocks s k) := by
  classical
  unfold IndexedBlocks
  infer_instance

noncomputable def orderedWeight {α : Type} (A : LabelledClass) {s : Finset α} {k : ℕ}
    (p : IndexedBlocks s k) : ℕ :=
  ∏ i : Fin k, A.count (p.val i).card

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedDecorated_card {α : Type} [Fintype α] (A : LabelledClass)
    (s : Finset α) (k : ℕ) :
    Nat.card (OrderedDecorated A s k) = ∑ p : IndexedBlocks s k, orderedWeight A p := by
  classical
  letI (p : IndexedBlocks s k) (i : Fin k) : Finite (A.obj ↥(p.val i)) := A.finite _
  letI (p : IndexedBlocks s k) (i : Fin k) : Fintype (A.obj ↥(p.val i)) := Fintype.ofFinite _
  change Nat.card (Σ p : IndexedBlocks s k, ∀ i : Fin k, A.obj ↥(p.val i)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.card_pi, orderedWeight]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Nat.card_eq_fintype_card, A.count_eq, Fintype.card_coe]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedDecorated_finite {α : Type} [Fintype α] (A : LabelledClass)
    (s : Finset α) (k : ℕ) : Finite (OrderedDecorated A s k) := by
  letI (p : IndexedBlocks s k) (i : Fin k) : Finite (A.obj ↥(p.val i)) := A.finite _
  change Finite (Σ p : IndexedBlocks s k, ∀ i : Fin k, A.obj ↥(p.val i))
  infer_instance

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedWeight_cons {α : Type} [DecidableEq α] (A : LabelledClass)
    {s : Finset α} {k : ℕ} (t : {t : Finset α // t ⊆ s ∧ t.Nonempty})
    (p : IndexedBlocks (s \ t.val) k) :
    orderedWeight A (IndexedBlocks.cons t p) =
      A.count t.val.card * orderedWeight A p := by
  simp [orderedWeight, Fin.prod_univ_succ, IndexedBlocks.cons]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedDecorated_card_succ {α : Type} [Fintype α] [DecidableEq α]
    (A : LabelledClass) (s : Finset α) (k : ℕ) :
    Nat.card (OrderedDecorated A s (k+1)) =
    ∑ t : {t : Finset α // t ⊆ s ∧ t.Nonempty},
        A.count t.val.card * Nat.card (OrderedDecorated A (s \ t.val) k) := by
  classical
  rw [orderedDecorated_card]
  calc
    ∑ p : IndexedBlocks s (k+1), orderedWeight A p =
      ∑ q : (Σ t : {t : Finset α // t ⊆ s ∧ t.Nonempty}, IndexedBlocks (s \ t.val) k),
        orderedWeight A ((IndexedBlocks.splitEquiv s k).symm q) := by
          exact ((IndexedBlocks.splitEquiv s k).symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      simp only [IndexedBlocks.splitEquiv, Equiv.coe_fn_symm_mk, orderedWeight_cons,
        orderedDecorated_card, Finset.mul_sum]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedDecorated_zero {α : Type} [Fintype α] [DecidableEq α] (A : LabelledClass)
    (s : Finset α) :
    Nat.card (OrderedDecorated A s 0) = if s = ∅ then 1 else 0 := by
  classical
  rw [orderedDecorated_card]
  by_cases hs : s = ∅
  · let p : IndexedBlocks s 0 := ⟨Fin.elim0, by simp [hs]⟩
    letI : Unique (IndexedBlocks s 0) :=
      ⟨⟨p⟩, fun q => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    simp [hs, orderedWeight]
  · letI : IsEmpty (IndexedBlocks s 0) := ⟨fun p => by
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      obtain ⟨i,_,_⟩ := p.property.2.1 x hx
      exact Fin.elim0 i⟩
    simp [hs]

/-- The normalized binomial convolutions which will be proved to equal the actual
decorated-partition cardinalities. -/
def blockConvolution (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => ∑ j ∈ range (n+1), n.choose j * a j * blockConvolution a k (n-j)

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedDecorated_card_eq {α : Type} [Fintype α] [DecidableEq α]
    (A : LabelledClass) (hA : A.count 0 = 0) (s : Finset α) (k : ℕ) :
    Nat.card (OrderedDecorated A s k) = blockConvolution A.count k s.card := by
  classical
  induction k generalizing s with
  | zero => simp [blockConvolution, orderedDecorated_zero, Finset.card_eq_zero]
  | succ k ih =>
    rw [orderedDecorated_card_succ, blockConvolution]
    calc
      _ = ∑ t : {t : Finset α // t ⊆ s ∧ t.Nonempty},
          A.count t.val.card * blockConvolution A.count k (s.card - t.val.card) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [ih, Finset.card_sdiff_of_subset t.property.1]
      _ = ∑ t ∈ s.powerset.filter Finset.Nonempty,
          A.count t.card * blockConvolution A.count k (s.card - t.card) := by
        symm
        exact Finset.sum_subtype _ (fun t => by simp) _
      _ = ∑ t ∈ s.powerset,
          A.count t.card * blockConvolution A.count k (s.card - t.card) := by
        apply Finset.sum_filter_of_ne
        intro t _ hnz
        by_contra h
        have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        simp [ht, hA] at hnz
      _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to' (g := Finset.card)
          (s := s.powerset) (t := range (s.card + 1))
          (fun t ht => mem_range.mpr (Nat.lt_succ_of_le
            (Finset.card_le_card (Finset.mem_powerset.mp ht))))
          (fun j => A.count j * blockConvolution A.count k (s.card-j))]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_const, nsmul_eq_mul]
        have hf : s.powerset.filter (fun t => t.card = j) = s.powersetCard j := by
          ext t
          simp
        rw [hf, Finset.card_powersetCard, mul_assoc]
        rfl


/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem blockConvolution_egf (a : ℕ → ℕ) (k : ℕ) :
    countEGF (blockConvolution a k) = countEGF a ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply PowerSeries.ext
    intro n
    rw [countEGF_coeff, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst n
      norm_num [blockConvolution]
    · simp [blockConvolution, hn]
  | succ k ih =>
    rw [pow_succ', ← ih]
    exact countEGF_binomial_product a (blockConvolution a k)

noncomputable def orderedBlockCount (A : LabelledClass) (k n : ℕ) : ℕ :=
  Nat.card (OrderedDecorated A (univ : Finset (Fin n)) k)

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedBlock_egf (A : LabelledClass) (hA : A.count 0 = 0) (k : ℕ) :
    countEGF (orderedBlockCount A k) = A.egf ^ k := by
  have h : orderedBlockCount A k = blockConvolution A.count k := by
    funext n
    simpa only [orderedBlockCount, Finset.card_univ, Fintype.card_fin] using
      orderedDecorated_card_eq A hA (univ : Finset (Fin n)) k
  rw [h]
  exact blockConvolution_egf _ _

/-- Actual unordered partitions with exactly k nonempty blocks. -/
def PartitionsOfSize {α : Type} [DecidableEq α] (s : Finset α) (k : ℕ) : Type :=
  {p : Finpartition s // p.parts.card = k}

noncomputable instance {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (k : ℕ) : Fintype (PartitionsOfSize s k) := by
  letI : Finite (PartitionsOfSize s k) :=
    Finite.of_injective (fun p : PartitionsOfSize s k => p.val.parts)
      (fun a b h => Subtype.ext (Finpartition.ext h))
  exact Fintype.ofFinite _

/-- Decorate the actual unordered blocks, retaining each exact label set. -/
def UnorderedDecorated {α : Type} [DecidableEq α] (A : LabelledClass)
    (s : Finset α) (k : ℕ) : Type :=
  Σ p : PartitionsOfSize s k, ∀ t : p.val.parts, A.obj (↥t.val)

noncomputable def unorderedWeight {α : Type} [DecidableEq α] (A : LabelledClass)
    {s : Finset α} {k : ℕ} (p : PartitionsOfSize s k) : ℕ :=
  ∏ t : p.val.parts, A.count t.val.card

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem unorderedDecorated_finite {α : Type} [Fintype α] [DecidableEq α]
    (A : LabelledClass) (s : Finset α) (k : ℕ) :
    Finite (UnorderedDecorated A s k) := by
  letI (p : PartitionsOfSize s k) (t : p.val.parts) : Finite (A.obj ↥t.val) := A.finite _
  change Finite (Σ p : PartitionsOfSize s k, ∀ t : p.val.parts, A.obj ↥t.val)
  infer_instance

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem unorderedDecorated_card {α : Type} [Fintype α] [DecidableEq α]
    (A : LabelledClass) (s : Finset α) (k : ℕ) :
    Nat.card (UnorderedDecorated A s k) = ∑ p : PartitionsOfSize s k, unorderedWeight A p := by
  classical
  letI (p : PartitionsOfSize s k) (t : p.val.parts) : Finite (A.obj ↥t.val) := A.finite _
  letI (p : PartitionsOfSize s k) (t : p.val.parts) : Fintype (A.obj ↥t.val) := Fintype.ofFinite _
  change Nat.card (Σ p : PartitionsOfSize s k, ∀ t : p.val.parts, A.obj ↥t.val) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.card_pi, unorderedWeight]
  apply Finset.prod_congr rfl
  intro t _
  rw [← Nat.card_eq_fintype_card, A.count_eq, Fintype.card_coe]

/-- An ordering of the actual blocks of a genuine partition yields the indexed
partition; the choice of block order is a bijection, not an arbitrary list. -/
def indexedFromPartition {α : Type} [DecidableEq α] {s : Finset α} {k : ℕ}
    (p : PartitionsOfSize s k) (e : Fin k ≃ ↥p.val.parts) : IndexedBlocks s k := by
  refine ⟨fun i => (e i).val, ?_, ?_, ?_⟩
  · intro i
    exact p.val.subset (e i).property
  · intro x hx
    obtain ⟨t, ⟨ht,hxt⟩, hu⟩ := p.val.existsUnique_mem hx
    refine ⟨e.symm ⟨t,ht⟩, ?_, ?_⟩
    · simpa using hxt
    · intro i hi
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext (hu _ ⟨(e i).property, hi⟩)
  · intro i
    exact p.val.nonempty_of_mem_parts (e i).property

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem indexedFromPartition_parts {α : Type} [DecidableEq α] {s : Finset α} {k : ℕ}
    (p : PartitionsOfSize s k) (e : Fin k ≃ ↥p.val.parts) :
    univ.image (indexedFromPartition p e).val = p.val.parts := by
  ext t
  constructor
  · simp only [mem_image, mem_univ, true_and]
    rintro ⟨i,rfl⟩
    exact (e i).property
  · intro ht
    exact mem_image.mpr ⟨e.symm ⟨t,ht⟩, mem_univ _, by simp [indexedFromPartition]⟩

/-- Construct the exact partition from its indexed nonempty blocks. -/
def partitionFromIndexed {α : Type} [DecidableEq α] {s : Finset α} {k : ℕ}
    (q : IndexedBlocks s k) : PartitionsOfSize s k := by
  refine ⟨Finpartition.ofExistsUnique (univ.image q.val) ?_ ?_ ?_, ?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact q.property.1 i
  · intro x hx
    obtain ⟨i,hi,hu⟩ := q.property.2.1 x hx
    refine ⟨q.val i, ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,hi⟩, ?_⟩
    rintro t ⟨ht,hxt⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    rw [hu j hxt]
  · intro he
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact (nonempty_iff_ne_empty.mp (q.property.2.2 i)) hi
  · simp only [Finpartition.ofExistsUnique_parts, Finset.card_image_of_injective _ q.block_injective,
      Finset.card_univ, Fintype.card_fin]

noncomputable def numberingFromIndexed {α : Type} [DecidableEq α] {s : Finset α} {k : ℕ}
    (q : IndexedBlocks s k) : Fin k ≃ ↥(partitionFromIndexed q).val.parts :=
  Equiv.ofBijective (fun i => ⟨q.val i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact q.block_injective (congrArg Subtype.val h)
    · intro t
      obtain ⟨i,_,hi⟩ := mem_image.mp t.property
      exact ⟨i,Subtype.ext hi⟩)

/-- Math Workspace anchor: h-d850830023fd6f54 -/
noncomputable def orderedPartitionEquiv {α : Type} [DecidableEq α]
    (s : Finset α) (k : ℕ) :
    (Σ p : PartitionsOfSize s k, Fin k ≃ ↥p.val.parts) ≃ IndexedBlocks s k :=
  Equiv.ofBijective (fun p => indexedFromPartition p.1 p.2) (by
    constructor
    · rintro ⟨p,e⟩ ⟨q,f⟩ h
      change indexedFromPartition p e = indexedFromPartition q f at h
      have hpq : p = q := by
        apply Subtype.ext
        apply Finpartition.ext
        rw [← indexedFromPartition_parts p e, ← indexedFromPartition_parts q f, h]
      subst q
      congr
      apply Equiv.ext
      intro i
      apply Subtype.ext
      exact congrFun (congrArg Subtype.val h) i
    · intro q
      refine ⟨⟨partitionFromIndexed q, numberingFromIndexed q⟩, Subtype.ext ?_⟩
      funext i
      rfl)

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem orderedWeight_partition {α : Type} [DecidableEq α] (A : LabelledClass)
    {s : Finset α} {k : ℕ} (p : PartitionsOfSize s k) (e : Fin k ≃ ↥p.val.parts) :
    orderedWeight A (indexedFromPartition p e) = unorderedWeight A p := by
  exact e.prod_comp (fun t : ↥p.val.parts => A.count t.val.card)

/-- Each actual unordered decorated partition contributes exactly k! indexed
decorations: order its distinct blocks, and keep the local decorations. 
Math Workspace anchor: h-d850830023fd6f54
-/
theorem ordered_unordered_card {α : Type} [Fintype α] [DecidableEq α]
    (A : LabelledClass) (s : Finset α) (k : ℕ) :
    Nat.card (OrderedDecorated A s k) =
      k.factorial * Nat.card (UnorderedDecorated A s k) := by
  classical
  rw [orderedDecorated_card, unorderedDecorated_card]
  calc
    _ = ∑ q : (Σ p : PartitionsOfSize s k, Fin k ≃ ↥p.val.parts),
        orderedWeight A ((orderedPartitionEquiv s k) q) :=
          ((orderedPartitionEquiv s k).sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      change (∑ e : Fin k ≃ ↥p.val.parts, orderedWeight A (indexedFromPartition p e)) = _
      simp only [orderedWeight_partition, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have hcard : Fintype.card ↥p.val.parts = k := (Fintype.card_coe _).trans p.property
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hcard).symm, Fintype.card_fin]
      rfl

noncomputable def unorderedBlockCount (A : LabelledClass) (k n : ℕ) : ℕ :=
  Nat.card (UnorderedDecorated A (univ : Finset (Fin n)) k)

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem ordered_unordered_count (A : LabelledClass) (k n : ℕ) :
    orderedBlockCount A k n = k.factorial * unorderedBlockCount A k n :=
  ordered_unordered_card A _ k

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem unorderedBlock_egf (A : LabelledClass) (hA : A.count 0 = 0) (k : ℕ) :
    countEGF (unorderedBlockCount A k) =
      A.egf ^ k * PowerSeries.C ((k.factorial : ℚ)⁻¹) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul_C, ← orderedBlock_egf A hA, countEGF_coeff, countEGF_coeff,
    ordered_unordered_count, Nat.cast_mul]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp


/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem partition_size_le {α : Type} [DecidableEq α] {s : Finset α} {k : ℕ}
    (p : PartitionsOfSize s k) : k ≤ s.card := by
  calc
    k = p.val.parts.card := p.property.symm
    _ = ∑ t ∈ p.val.parts, (1 : ℕ) := by simp
    _ ≤ ∑ t ∈ p.val.parts, t.card :=
      Finset.sum_le_sum (fun t ht => Finset.one_le_card.mpr (p.val.nonempty_of_mem_parts ht))
    _ = s.card := p.val.sum_card_parts

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem block_counts_above_size (A : LabelledClass) {n k : ℕ} (h : n < k) :
    orderedBlockCount A k n = 0 ∧ unorderedBlockCount A k n = 0 := by
  letI : IsEmpty (UnorderedDecorated A (univ : Finset (Fin n)) k) :=
    ⟨fun p => (Nat.not_le_of_lt h) (by simpa using partition_size_le p.1)⟩
  have hu : unorderedBlockCount A k n = 0 := by
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  exact ⟨by rw [ordered_unordered_count,hu,mul_zero],hu⟩

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem block_counts_zero_blocks (A : LabelledClass) (n : ℕ) :
    orderedBlockCount A 0 n = (if n = 0 then 1 else 0) ∧
      unorderedBlockCount A 0 n = (if n = 0 then 1 else 0) := by
  have ho : orderedBlockCount A 0 n = (if n = 0 then 1 else 0) := by
    simpa [orderedBlockCount, ← Finset.card_eq_zero] using
      orderedDecorated_zero A (univ : Finset (Fin n))
  have h := ordered_unordered_count A 0 n
  simp only [Nat.factorial_zero, one_mul] at h
  exact ⟨ho, h ▸ ho⟩

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem labelledEGF_const_zero (A : LabelledClass) (hA : A.count 0 = 0) :
    A.egf.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [LabelledClass.egf, hA]

/-- The two formal variables are z (power series) and u (polynomial
coefficients). This is exact since each z coefficient has finite u degree. -/
noncomputable def markedArgument (A : LabelledClass) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C A.egf

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem markedArgument_pow_coeff (A : LabelledClass) (k n : ℕ) :
    PowerSeries.coeff n (markedArgument A ^ k) =
      Polynomial.monomial k (PowerSeries.coeff n (A.egf ^ k)) := by
  rw [markedArgument, mul_pow, ← map_pow, ← map_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem markedArgument_const_zero (A : LabelledClass) (hA : A.count 0 = 0) :
    (markedArgument A).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← pow_one (markedArgument A),
    markedArgument_pow_coeff, pow_one]
  rw [show PowerSeries.coeff 0 A.egf = 0 from by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact labelledEGF_const_zero A hA, Polynomial.monomial_zero_right]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem egf_pow_coeff_zero (A : LabelledClass) (hA : A.count 0 = 0) {n k : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (A.egf ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n
    ((ENat.coe_lt_coe.mpr hnk).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (labelledEGF_const_zero A hA)))

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem marked_subst_coeff (A : LabelledClass) (hA : A.count 0 = 0)
    (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (F.subst (markedArgument A)) =
      ∑ k ∈ range (n+1),
        Polynomial.monomial k (PowerSeries.coeff k F * PowerSeries.coeff n (A.egf ^ k)) := by
  have hs : PowerSeries.HasSubst (markedArgument A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (markedArgument_const_zero A hA)
  rw [PowerSeries.coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1)) _ (by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hn
    have hnk : n < k := by omega
    exact hk (by dsimp only; rw [markedArgument_pow_coeff, egf_pow_coeff_zero A hA hnk,
      Polynomial.monomial_zero_right, smul_zero]))]
  apply Finset.sum_congr rfl
  intro k _
  rw [markedArgument_pow_coeff, Polynomial.smul_monomial, smul_eq_mul]

noncomputable def markedBlockSeries (counts : ℕ → ℕ → ℕ) :
    PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ∑ k ∈ range (n+1),
    Polynomial.monomial k ((counts k n : ℚ) / (n.factorial : ℚ))

noncomputable def geometricOuter : PowerSeries ℚ := PowerSeries.mk fun _ => 1

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem geometricOuter_inv_identity :
    geometricOuter * (1 - PowerSeries.X) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℚ),
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [geometricOuter, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num
  · simp [hn, Nat.one_le_iff_ne_zero.mpr hn]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem marked_ordered_subst (A : LabelledClass) (hA : A.count 0 = 0) :
    markedBlockSeries (orderedBlockCount A) = geometricOuter.subst (markedArgument A) := by
  apply PowerSeries.ext
  intro n
  rw [marked_subst_coeff A hA]
  rw [markedBlockSeries, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro k _
  rw [geometricOuter, PowerSeries.coeff_mk, one_mul, ← orderedBlock_egf A hA, countEGF_coeff]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem marked_ordered_inverse (A : LabelledClass) (hA : A.count 0 = 0) :
    markedBlockSeries (orderedBlockCount A) =
      (1 - markedArgument A).invOfUnit 1 := by
  have hs : PowerSeries.HasSubst (markedArgument A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (markedArgument_const_zero A hA)
  let S := PowerSeries.substAlgHom (R := ℚ) hs
  have hh := congrArg S geometricOuter_inv_identity
  simp only [map_mul, map_sub, map_one] at hh
  have hx : S PowerSeries.X = markedArgument A := PowerSeries.substAlgHom_X hs
  rw [hx] at hh
  have hm : S geometricOuter = markedBlockSeries (orderedBlockCount A) := by
    dsimp [S]
    rw [PowerSeries.coe_substAlgHom]
    exact (marked_ordered_subst A hA).symm
  rw [hm] at hh
  have hi : (1 - markedArgument A) * (1 - markedArgument A).invOfUnit 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp [markedArgument_const_zero A hA])
  calc
    _ = markedBlockSeries (orderedBlockCount A) * 1 := (mul_one _).symm
    _ = markedBlockSeries (orderedBlockCount A) *
        ((1 - markedArgument A) * (1 - markedArgument A).invOfUnit 1) :=
      congrArg (fun x => markedBlockSeries (orderedBlockCount A) * x) hi.symm
    _ = _ := by rw [← mul_assoc, hh, one_mul]

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem marked_unordered_exp (A : LabelledClass) (hA : A.count 0 = 0) :
    markedBlockSeries (unorderedBlockCount A) = (PowerSeries.exp ℚ).subst (markedArgument A) := by
  apply PowerSeries.ext
  intro n
  rw [marked_subst_coeff A hA]
  rw [markedBlockSeries, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
    ← orderedBlock_egf A hA, countEGF_coeff, ordered_unordered_count, Nat.cast_mul]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp


/-- Actual equivalence of decorated ordered blocks with a genuine unordered
partition, local decorations on those exact block labels, and a numbering of all
its blocks. No choice of ordering changes the structure on a block. 
Math Workspace anchor: h-d850830023fd6f54
-/
noncomputable def decoratedOrderEquiv {α : Type} [DecidableEq α]
    (A : LabelledClass) (s : Finset α) (k : ℕ) :
    (Σ q : (Σ p : PartitionsOfSize s k, Fin k ≃ ↥p.val.parts),
        ∀ t : q.1.val.parts, A.obj ↥t.val) ≃ OrderedDecorated A s k :=
  Equiv.sigmaCongr (orderedPartitionEquiv s k)
    (fun q => (Equiv.piCongrLeft (fun t : ↥q.1.val.parts => A.obj ↥t.val) q.2).symm)

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem markedBlockSeries_coeff (counts : ℕ → ℕ → ℕ) (n k : ℕ) :
    (PowerSeries.coeff n (markedBlockSeries counts)).coeff k =
      if k ≤ n then (counts k n : ℚ) / (n.factorial : ℚ) else 0 := by
  simp [markedBlockSeries, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']

/-- Math Workspace anchor: h-d850830023fd6f54 -/
theorem marked_block_series_actual_coefficients (A : LabelledClass) (n k : ℕ) :
    (PowerSeries.coeff n (markedBlockSeries (orderedBlockCount A))).coeff k =
      (orderedBlockCount A k n : ℚ) / (n.factorial : ℚ) ∧
    (PowerSeries.coeff n (markedBlockSeries (unorderedBlockCount A))).coeff k =
      (unorderedBlockCount A k n : ℚ) / (n.factorial : ℚ) := by
  by_cases h : k ≤ n
  · simp [markedBlockSeries_coeff,h]
  · obtain ⟨ho,hu⟩ := block_counts_above_size A (Nat.lt_of_not_ge h)
    simp [markedBlockSeries_coeff,h,ho,hu]

/-- Allowing empty blocks would permit every number of blocks on the empty
label set, and swapping two such blocks would not change the indexed list. 
Math Workspace anchor: h-d850830023fd6f54
-/
theorem empty_blocks_warning (k : ℕ) :
    (∃! f : Fin k → Finset (Fin 0), ∀ i, f i = ∅) ∧
    ∀ e : Equiv.Perm (Fin k),
      (fun _ : Fin k => (∅ : Finset (Fin 0))) ∘ e =
        (fun _ : Fin k => (∅ : Finset (Fin 0))) := by
  exact ⟨⟨fun _ => ∅, fun _ => rfl, fun f hf => funext hf⟩, fun _ => rfl⟩

end MathLibrary.AnalyticCombinatorics
