import MathLibrary.AnalyticCombinatorics.LabelledBlocks

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators

/-- The genuine structure with exactly k nonempty inner blocks. The outer
structure sees the actual block set itself as its label type. -/
def CompositeFixed {α : Type} [DecidableEq α] (A B : LabelledClass)
    (s : Finset α) (k : ℕ) : Type :=
  Σ p : PartitionsOfSize s k, (∀ t : p.val.parts, A.obj ↥t.val) × B.obj ↥p.val.parts

/-- The genuine structure with no a priori limit on the number of inner blocks. -/
def CompositeStructure {α : Type} [DecidableEq α] (A B : LabelledClass)
    (s : Finset α) : Type :=
  Σ p : Finpartition s, (∀ t : p.parts, A.obj ↥t.val) × B.obj ↥p.parts

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem compositeFixed_finite {α : Type} [Fintype α] [DecidableEq α]
    (A B : LabelledClass) (s : Finset α) (k : ℕ) : Finite (CompositeFixed A B s k) := by
  letI (p : PartitionsOfSize s k) (t : p.val.parts) : Finite (A.obj ↥t.val) := A.finite _
  letI (p : PartitionsOfSize s k) : Finite (B.obj ↥p.val.parts) := B.finite _
  change Finite (Σ p : PartitionsOfSize s k,
    (∀ t : p.val.parts, A.obj ↥t.val) × B.obj ↥p.val.parts)
  infer_instance

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem compositeFixed_card {α : Type} [Fintype α] [DecidableEq α]
    (A B : LabelledClass) (s : Finset α) (k : ℕ) :
    Nat.card (CompositeFixed A B s k) =
      Nat.card (UnorderedDecorated A s k) * B.count k := by
  classical
  letI (p : PartitionsOfSize s k) (t : p.val.parts) : Finite (A.obj ↥t.val) := A.finite _
  letI (p : PartitionsOfSize s k) (t : p.val.parts) : Fintype (A.obj ↥t.val) := Fintype.ofFinite _
  letI (p : PartitionsOfSize s k) : Finite (B.obj ↥p.val.parts) := B.finite _
  letI (p : PartitionsOfSize s k) : Fintype (B.obj ↥p.val.parts) := Fintype.ofFinite _
  change Nat.card (Σ p : PartitionsOfSize s k,
    (∀ t : p.val.parts, A.obj ↥t.val) × B.obj ↥p.val.parts) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, unorderedDecorated_card, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := B.obj ↥p.val.parts),
    B.count_eq, Fintype.card_coe, p.property, Fintype.card_pi, unorderedWeight]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  rw [← Nat.card_eq_fintype_card, A.count_eq, Fintype.card_coe]

/-- The exact generating-series contribution of an individual block-count
layer, with all outer structures actually counted. 
Math Workspace anchor: h-3af64fc8a111edd3
-/
theorem compositeFixed_egf (A B : LabelledClass) (hA : A.count 0 = 0) (k : ℕ) :
    countEGF (fun n => Nat.card (CompositeFixed A B (univ : Finset (Fin n)) k)) =
      A.egf ^ k * PowerSeries.C ((B.count k : ℚ) / (k.factorial : ℚ)) := by
  apply PowerSeries.ext
  intro n
  rw [countEGF_coeff, compositeFixed_card, Nat.cast_mul, PowerSeries.coeff_mul_C,
    ← orderedBlock_egf A hA, countEGF_coeff, ordered_unordered_count, Nat.cast_mul]
  change ((unorderedBlockCount A k n : ℚ) * (B.count k : ℚ)) / (n.factorial : ℚ) = _
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Every actual unordered partition has one definite number of nonempty
blocks, at most the number of labels. This equivalence preserves both the
inner structures and the outer structure on the unchanged block label type. 
Math Workspace anchor: h-3af64fc8a111edd3
-/
def compositeLayersEquiv {α : Type} [DecidableEq α] (A B : LabelledClass)
    (s : Finset α) :
    CompositeStructure A B s ≃
      Σ k : Fin (s.card + 1), CompositeFixed A B s k.val where
  toFun p :=
    ⟨⟨p.1.parts.card, Nat.lt_succ_of_le (partition_size_le
      (⟨p.1,rfl⟩ : PartitionsOfSize s p.1.parts.card))⟩, ⟨⟨p.1,rfl⟩, p.2⟩⟩
  invFun p := ⟨p.2.1.val, p.2.2⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨⟨p,hp⟩,d⟩⟩
    change p.parts.card = k at hp
    subst k
    rfl

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem compositeStructure_finite {α : Type} [Fintype α] [DecidableEq α]
    (A B : LabelledClass) (s : Finset α) :
    Finite (CompositeStructure A B s) := by
  letI (k : Fin (s.card + 1)) : Finite (CompositeFixed A B s k.val) :=
    compositeFixed_finite A B _ _
  exact Finite.of_injective (compositeLayersEquiv A B s) (compositeLayersEquiv A B s).injective

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem compositeStructure_card {α : Type} [Fintype α] [DecidableEq α]
    (A B : LabelledClass) (s : Finset α) :
    Nat.card (CompositeStructure A B s) =
      ∑ k ∈ range (s.card+1), Nat.card (UnorderedDecorated A s k) * B.count k := by
  classical
  letI (k : Fin (s.card + 1)) : Finite (CompositeFixed A B s k.val) :=
    compositeFixed_finite A B _ _
  letI (k : Fin (s.card + 1)) : Fintype (CompositeFixed A B s k.val) := Fintype.ofFinite _
  rw [Nat.card_congr (compositeLayersEquiv A B s),
    Nat.card_eq_fintype_card, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Nat.card_eq_fintype_card, compositeFixed_card]

noncomputable def compositeCount (A B : LabelledClass) (n : ℕ) : ℕ :=
  Nat.card (CompositeStructure A B (univ : Finset (Fin n)))

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem compositeCount_eq (A B : LabelledClass) (n : ℕ) :
    compositeCount A B n =
      ∑ k ∈ range (n+1), unorderedBlockCount A k n * B.count k := by
  simpa only [compositeCount, unorderedBlockCount, Finset.card_univ, Fintype.card_fin] using
    compositeStructure_card A B (univ : Finset (Fin n))

/-- The count of the genuine unordered decorated blocks depends only on the
number of original labels (even for an arbitrary subset of a finite type). 
Math Workspace anchor: h-3af64fc8a111edd3
-/
theorem unorderedDecorated_card_label_invariant {α : Type} [Fintype α] [DecidableEq α]
    (A : LabelledClass) (hA : A.count 0 = 0) (s : Finset α) (k : ℕ) :
    Nat.card (UnorderedDecorated A s k) = unorderedBlockCount A k s.card := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
  rw [← ordered_unordered_card, ← ordered_unordered_count, orderedDecorated_card_eq A hA]
  symm
  simpa only [orderedBlockCount, Finset.card_univ, Fintype.card_fin] using
    orderedDecorated_card_eq A hA (univ : Finset (Fin s.card)) k

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem compositeCount_label_invariant {α : Type} [Fintype α] [DecidableEq α]
    (A B : LabelledClass) (hA : A.count 0 = 0) (s : Finset α) :
    Nat.card (CompositeStructure A B s) = compositeCount A B s.card := by
  rw [compositeStructure_card, compositeCount_eq]
  simp_rw [unorderedDecorated_card_label_invariant A hA]

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem labelledComposition_coeff (A B : LabelledClass) (hA : A.count 0 = 0) (n : ℕ) :
    PowerSeries.coeff n (B.egf.subst A.egf) =
      ∑ k ∈ range (n+1), ((B.count k : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n (A.egf ^ k) := by
  have hs : PowerSeries.HasSubst A.egf :=
    PowerSeries.HasSubst.of_constantCoeff_zero (labelledEGF_const_zero A hA)
  rw [PowerSeries.coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1)) _ (by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hn
    have hnk : n < k := by omega
    exact hk (by dsimp only; rw [egf_pow_coeff_zero A hA hnk, smul_zero]))]
  simp [LabelledClass.egf, smul_eq_mul]

/-- The exact EGF substitution law for actual inner and outer structures. 
Math Workspace anchor: h-3af64fc8a111edd3
-/
theorem labelledComposition_egf (A B : LabelledClass) (hA : A.count 0 = 0) :
    countEGF (compositeCount A B) = B.egf.subst A.egf := by
  apply PowerSeries.ext
  intro n
  rw [labelledComposition_coeff A B hA, countEGF_coeff, compositeCount_eq,
    Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_mul, ← orderedBlock_egf A hA, countEGF_coeff, ordered_unordered_count, Nat.cast_mul]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Math Workspace anchor: h-3af64fc8a111edd3 -/
theorem compositeCount_zero (A B : LabelledClass) : compositeCount A B 0 = B.count 0 := by
  rw [compositeCount_eq]
  have h := (block_counts_zero_blocks A 0).2
  simp [h]

end MathLibrary.AnalyticCombinatorics
