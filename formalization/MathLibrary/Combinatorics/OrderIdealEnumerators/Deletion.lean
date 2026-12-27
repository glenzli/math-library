import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.UpperLower.Basic

namespace MathLibrary.Combinatorics.OrderIdealEnumerators

open Finset Polynomial
open scoped BigOperators Classical

noncomputable section

/-- An order ideal is a finite subset closed under moving down in the ambient order. -/
abbrev OrderIdeal (P : Type*) [LE P] := {I : Finset P // IsLowerSet (I : Set P)}

/-- The coefficient ring is `ℕ`, and each actual order ideal contributes one monomial. -/
def size_polynomial (P : Type*) [PartialOrder P] [Fintype P] : Polynomial ℕ :=
  ∑ I : OrderIdeal P, X ^ I.val.card

variable {P : Type*} [PartialOrder P]

/-- The induced subtype left after deleting the principal upper set of `p`. -/
abbrev WithoutUpper (p : P) := {x : P // ¬ p ≤ x}

/-- The induced subtype left after deleting the principal lower set of `p`. -/
abbrev WithoutLower (p : P) := {x : P // ¬ x ≤ p}

/-- Restrict an ideal to the induced order on a subset. -/
def restrict (B : P → Prop) [DecidablePred B] (I : OrderIdeal P) : OrderIdeal {x : P // B x} :=
  ⟨I.val.subtype B, fun _ _ le member =>
    mem_subtype.mpr (I.property le (mem_subtype.mp member))⟩

private theorem mem_mapped_subtype {α : Type*} {B : α → Prop}
    {J : Finset {x : α // B x}} {x : α} :
    x ∈ J.map (Function.Embedding.subtype B) ↔ ∃ hx : B x, (⟨x, hx⟩ : {y : α // B y}) ∈ J := by
  constructor
  · intro h
    obtain ⟨⟨y, hy⟩, member, equal⟩ := mem_map.mp h
    change y = x at equal
    subst y
    exact ⟨hy, member⟩
  · rintro ⟨hx, member⟩
    exact mem_map.mpr ⟨⟨x, hx⟩, member, rfl⟩

private def lift_omitting (p : P) (J : OrderIdeal (WithoutUpper p)) : OrderIdeal P :=
  ⟨J.val.map (Function.Embedding.subtype _), by
    intro x y le member
    obtain ⟨hx, hxJ⟩ := mem_mapped_subtype.mp member
    have hy : ¬ p ≤ y := fun h => hx (h.trans le)
    exact mem_mapped_subtype.mpr ⟨hy, J.property le hxJ⟩⟩

/-- Ideals omitting `p` are precisely the ideals of the induced order outside its upper set.
The inverse sends the same finite subset back into the ambient type. -/
def omit_equiv (p : P) :
    {I : OrderIdeal P // p ∉ I.val} ≃ OrderIdeal (WithoutUpper p) where
  toFun I := restrict (fun x => ¬ p ≤ x) I.val
  invFun J := ⟨lift_omitting p J, by
    intro member
    exact (mem_mapped_subtype.mp member).choose le_rfl⟩
  left_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    change ((I.val.val.subtype (fun x => ¬ p ≤ x)).map (Function.Embedding.subtype _)) = I.val.val
    rw [subtype_map, filter_eq_self.mpr]
    exact fun x hx h => I.property (I.val.property h hx)
  right_inv J := by
    apply Subtype.ext
    ext x
    change x ∈ (J.val.map (Function.Embedding.subtype _)).subtype (fun y => ¬ p ≤ y) ↔ x ∈ J.val
    rw [mem_subtype, mem_mapped_subtype]
    exact ⟨fun ⟨_, member⟩ => member, fun member => ⟨x.property, member⟩⟩

/-- Deleting the excluded upper set leaves the ideal's size unchanged. -/
theorem omit_card (p : P) (I : {I : OrderIdeal P // p ∉ I.val}) :
    (omit_equiv p I).val.card = I.val.val.card := by
  change (I.val.val.subtype (fun x => ¬ p ≤ x)).card = I.val.val.card
  rw [card_subtype, filter_eq_self.mpr]
  exact fun x hx h => I.property (I.val.property h hx)

variable [Fintype P]

/-- The principal lower set, including the given point, as a finite subset. -/
def lower_cone (p : P) : Finset P := univ.filter (fun x => x ≤ p)

@[simp]
theorem mem_lower_cone {x p : P} : x ∈ lower_cone p ↔ x ≤ p := by
  simp [lower_cone]

private def reattach_lower (p : P) (J : OrderIdeal (WithoutLower p)) : OrderIdeal P :=
  ⟨lower_cone p ∪ J.val.map (Function.Embedding.subtype _), by
    intro x y le member
    rcases mem_union.mp member with cone | rest
    · exact mem_union_left _ (mem_lower_cone.mpr (le.trans (mem_lower_cone.mp cone)))
    · obtain ⟨hx, hxJ⟩ := mem_mapped_subtype.mp rest
      by_cases hy : y ≤ p
      · exact mem_union_left _ (mem_lower_cone.mpr hy)
      · exact mem_union_right _ (mem_mapped_subtype.mpr ⟨hy, J.property le hxJ⟩)⟩

/-- Removing the principal lower set from an ideal containing `p` is invertible
by reattaching that entire set. -/
def include_equiv (p : P) :
    {I : OrderIdeal P // p ∈ I.val} ≃ OrderIdeal (WithoutLower p) where
  toFun I := restrict (fun x => ¬ x ≤ p) I.val
  invFun J := ⟨reattach_lower p J, mem_union_left _ (mem_lower_cone.mpr le_rfl)⟩
  left_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    change lower_cone p ∪ ((I.val.val.subtype (fun x => ¬ x ≤ p)).map
      (Function.Embedding.subtype _)) = I.val.val
    rw [subtype_map]
    ext x
    rw [mem_union, mem_lower_cone, mem_filter]
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · exact I.val.property hx I.property
      · exact hx
    · intro hx
      by_cases cone : x ≤ p
      · exact Or.inl cone
      · exact Or.inr ⟨hx, cone⟩
  right_inv J := by
    apply Subtype.ext
    ext x
    change x ∈ (lower_cone p ∪ J.val.map (Function.Embedding.subtype _)).subtype
      (fun y => ¬ y ≤ p) ↔ x ∈ J.val
    rw [mem_subtype, mem_union, mem_lower_cone, mem_mapped_subtype]
    exact ⟨fun h => (h.resolve_left x.property).elim (fun _ member => member),
      fun member => Or.inr ⟨x.property, member⟩⟩

/-- The size removed in the containing branch is exactly the size of the lower cone. -/
theorem include_card (p : P) (I : {I : OrderIdeal P // p ∈ I.val}) :
    I.val.val.card = (lower_cone p).card + (include_equiv p I).val.card := by
  have included : I.val.val.filter (fun x => x ≤ p) = lower_cone p := by
    ext x
    rw [mem_filter, mem_lower_cone]
    exact ⟨And.right, fun h => ⟨I.val.property h I.property, h⟩⟩
  change I.val.val.card = (lower_cone p).card +
    (I.val.val.subtype (fun x => ¬ x ≤ p)).card
  rw [card_subtype, ← included]
  exact (card_filter_add_card_filter_not (s := I.val.val) (fun x => x ≤ p)).symm

/-- The two deletion branches enumerate the ideals by whether they contain the point. -/
theorem size_polynomial_deletion (p : P) :
    size_polynomial P = size_polynomial (WithoutUpper p) +
      X ^ (lower_cone p).card * size_polynomial (WithoutLower p) := by
  let contains : OrderIdeal P → Prop := fun I => p ∈ I.val
  have split :
      (∑ I : OrderIdeal P, X ^ I.val.card : Polynomial ℕ) =
        (∑ I : {I : OrderIdeal P // p ∈ I.val}, X ^ I.val.val.card) +
          ∑ I : {I : OrderIdeal P // p ∉ I.val}, X ^ I.val.val.card := by
    let splitEquiv := Equiv.sumCompl contains
    calc
      _ = ∑ I : {I : OrderIdeal P // p ∈ I.val} ⊕ {I : OrderIdeal P // p ∉ I.val},
          X ^ (splitEquiv I).val.card :=
        (Fintype.sum_equiv splitEquiv _ _ (fun _ => rfl)).symm
      _ = _ := Fintype.sum_sum_type _
  have omitted : (∑ I : {I : OrderIdeal P // p ∉ I.val}, X ^ I.val.val.card : Polynomial ℕ) =
      size_polynomial (WithoutUpper p) :=
    Fintype.sum_equiv (omit_equiv p) _ _ (fun I => by rw [omit_card])
  have included : (∑ I : {I : OrderIdeal P // p ∈ I.val}, X ^ I.val.val.card : Polynomial ℕ) =
      X ^ (lower_cone p).card * size_polynomial (WithoutLower p) := by
    rw [size_polynomial, mul_sum]
    exact Fintype.sum_equiv (include_equiv p) _ _ (fun I => by rw [include_card, pow_add])
  rw [size_polynomial, split, omitted, included, add_comm]

/-- A coefficient counts precisely the ideals of its indicated size. -/
theorem size_polynomial_coeff (k : ℕ) :
    (size_polynomial P).coeff k =
      ((univ : Finset (OrderIdeal P)).filter (fun I => I.val.card = k)).card := by
  rw [size_polynomial, card_eq_sum_ones, sum_filter]
  simp [eq_comm]

/-- Size counts extended by zero to negative integer indices. -/
def size_count (P : Type*) [PartialOrder P] [Fintype P] (k : ℤ) : ℕ :=
  if 0 ≤ k then (size_polynomial P).coeff k.toNat else 0

/-- The coefficient form of deletion at every integer index, including indices
below the shift where the containing branch contributes zero. -/
theorem size_count_deletion (p : P) (k : ℤ) :
    size_count P k = size_count (WithoutUpper p) k +
      size_count (WithoutLower p) (k - (lower_cone p).card) := by
  by_cases nonnegative : 0 ≤ k
  · unfold size_count
    rw [if_pos nonnegative, if_pos nonnegative, size_polynomial_deletion p, coeff_add,
      coeff_X_pow_mul']
    by_cases large : (↑(lower_cone p).card : ℤ) ≤ k
    · have enough : (lower_cone p).card ≤ k.toNat := by omega
      have shifted : 0 ≤ k - (↑(lower_cone p).card : ℤ) := by omega
      have index : (k - (↑(lower_cone p).card : ℤ)).toNat =
          k.toNat - (lower_cone p).card := by omega
      rw [if_pos enough, if_pos shifted, index]
    · have small : ¬ (lower_cone p).card ≤ k.toNat := by omega
      have shifted : ¬ 0 ≤ k - (↑(lower_cone p).card : ℤ) := by omega
      rw [if_neg small, if_neg shifted]
  · have shifted : ¬ 0 ≤ k - (↑(lower_cone p).card : ℤ) := by omega
    unfold size_count
    rw [if_neg nonnegative, if_neg nonnegative, if_neg shifted, Nat.zero_add]

variable {ι : Type*}

/-- Local ideals are assembled into the finite subset of points selected in their blocks. -/
private def glue (pieces : ι → Set P)
    (partition : ∀ x : P, ∃! i, x ∈ pieces i)
    (separate : ∀ ⦃x y i j⦄, x ∈ pieces i → y ∈ pieces j → x ≤ y → i = j)
    (localIdeals : ∀ i, OrderIdeal (pieces i)) : OrderIdeal P :=
  ⟨univ.filter (fun x => ∃ i, ∃ h : x ∈ pieces i, ⟨x, h⟩ ∈ (localIdeals i).val), by
    intro x y le member
    obtain ⟨i, hx, selected⟩ := (mem_filter.mp member).2
    obtain ⟨j, hy, _⟩ := partition y
    have same := separate hy hx le
    subst j
    exact mem_filter.mpr ⟨mem_univ _, i, hy, (localIdeals i).property le selected⟩⟩

/-- Restricting to the incomparable parts is invertible by taking their union. -/
def block_equiv (pieces : ι → Set P)
    (partition : ∀ x : P, ∃! i, x ∈ pieces i)
    (separate : ∀ ⦃x y i j⦄, x ∈ pieces i → y ∈ pieces j → x ≤ y → i = j) :
    OrderIdeal P ≃ (∀ i, OrderIdeal (pieces i)) where
  toFun I i := restrict (fun x => x ∈ pieces i) I
  invFun := glue pieces partition separate
  left_inv I := by
    apply Subtype.ext
    ext x
    change x ∈ (glue pieces partition separate _).val ↔ x ∈ I.val
    simp only [glue, mem_filter, mem_univ, true_and, restrict, mem_subtype]
    constructor
    · rintro ⟨_, _, member⟩
      exact member
    · intro member
      obtain ⟨i, hx, _⟩ := partition x
      exact ⟨i, hx, member⟩
  right_inv localIdeals := by
    funext i
    apply Subtype.ext
    ext x
    change x ∈ (glue pieces partition separate localIdeals).val.subtype (fun y => y ∈ pieces i) ↔
      x ∈ (localIdeals i).val
    simp only [mem_subtype, glue, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hx, member⟩
      have same := separate hx x.property le_rfl
      subst j
      exact member
    · intro member
      exact ⟨i, x.property, member⟩

variable [Fintype ι]

/-- Since each point has a unique block, the sizes of the restrictions add. -/
theorem block_card (pieces : ι → Set P)
    (partition : ∀ x : P, ∃! i, x ∈ pieces i)
    (separate : ∀ ⦃x y i j⦄, x ∈ pieces i → y ∈ pieces j → x ≤ y → i = j)
    (I : OrderIdeal P) :
    I.val.card = ∑ i, (block_equiv pieces partition separate I i).val.card := by
  let label (x : P) : ι := Classical.choose (partition x)
  have spec (x : P) : x ∈ pieces (label x) ∧ ∀ i, x ∈ pieces i → i = label x :=
    Classical.choose_spec (partition x)
  have membership (x : P) (i : ι) : x ∈ pieces i ↔ label x = i :=
    ⟨fun h => ((spec x).2 i h).symm, fun h => h ▸ (spec x).1⟩
  calc
    _ = ∑ i : ι, (I.val.filter (fun x => label x = i)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      change _ = (I.val.subtype (fun x => x ∈ pieces i)).card
      rw [card_subtype, filter_congr (fun x _ => (membership x i).symm)]

/-- Factorization for an arbitrary finite partition into incomparable blocks,
with empty blocks and an empty index type both permitted. -/
theorem size_polynomial_blocks (pieces : ι → Set P)
    (partition : ∀ x : P, ∃! i, x ∈ pieces i)
    (separate : ∀ ⦃x y i j⦄, x ∈ pieces i → y ∈ pieces j → x ≤ y → i = j) :
    size_polynomial P = ∏ i, size_polynomial (pieces i) := by
  let e := block_equiv pieces partition separate
  calc
    _ = (∑ localIdeals : ∀ i, OrderIdeal (pieces i),
        X ^ (∑ i, (localIdeals i).val.card) : Polynomial ℕ) :=
      Fintype.sum_equiv e _ _ (fun I => congrArg (fun k : ℕ => (X : Polynomial ℕ) ^ k)
        (block_card pieces partition separate I))
    _ = ∑ localIdeals : ∀ i, OrderIdeal (pieces i), ∏ i, X ^ (localIdeals i).val.card := by
      simp only [prod_pow_eq_pow_sum]
    _ = _ := by
      symm
      simpa only [size_polynomial, Fintype.piFinset_univ] using
        (prod_univ_sum (fun i => (univ : Finset (OrderIdeal (pieces i))))
          (fun _ I => (X : Polynomial ℕ) ^ I.val.card))

/-- The unique order ideal in the empty poset is the empty finite subset. -/
theorem size_polynomial_empty [IsEmpty P] : size_polynomial P = 1 := by
  let empty : OrderIdeal P := ⟨∅, fun _ _ _ h => (notMem_empty _ h).elim⟩
  have only : (univ : Finset (OrderIdeal P)) = {empty} := by
    ext I
    simp only [mem_univ, mem_singleton, true_iff]
    exact Subtype.ext (eq_empty_of_isEmpty I.val)
  rw [size_polynomial, only, sum_singleton]
  exact pow_zero _

end

end MathLibrary.Combinatorics.OrderIdealEnumerators
