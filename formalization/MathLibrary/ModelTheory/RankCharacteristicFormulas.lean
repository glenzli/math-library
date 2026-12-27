import MathLibrary.ModelTheory.CountableInfinitarySyntax
import MathLibrary.ModelTheory.TransfiniteBackAndForth

/-!
# Characteristic formulas of countable back-and-forth ranks

The zero-level conjunct records each quantifier-free truth value. Each lower
rank contributes the two one-point extension clauses.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Ordinal
open scoped Ordinal Cardinal

namespace MathLibrary.ModelTheory

universe u v

variable {L : Language.{u,v}} [Countable L.Symbols]
variable {A B : Type} [L.Structure A] [L.Structure B]

open CountableInfinitaryFormula

private theorem countable_ordinals_below (rank : Ordinal.{0}) (hr : rank < ω₁) :
    Countable (Set.Iio rank) := by
  have small : rank.card < ℵ₁ := Cardinal.lt_ord.mp (by simpa only [Cardinal.ord_aleph] using hr)
  haveI : Countable rank.ToType := Cardinal.mk_le_aleph0_iff.mp (by
    rw [Cardinal.mk_toType]
    rw [← Cardinal.succ_aleph0, Order.lt_succ_iff] at small
    exact small)
  exact (Ordinal.ToType.mk (o := rank)).injective.countable

private noncomputable def quantifierFreeSignature {n : ℕ} (a : Fin n → A) :
    CountableInfinitaryFormula L n := by
  classical
  exact conjunction (fun φ : {φ : L.Formula (Fin n) // φ.IsQF} =>
    if φ.val.Realize a then quantifierFree φ.val φ.property else neg (quantifierFree φ.val φ.property))

private theorem realizes_quantifierFree_signature {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (quantifierFreeSignature (L := L) a).Realize b ↔
      QuantifierFreeTupleAgreement (L := L) a b := by
  classical
  rw [quantifierFreeSignature, realizes_conjunction]
  constructor
  · intro complete φ qf
    have part := complete ⟨φ, qf⟩
    by_cases trueAtA : φ.Realize a
    · exact iff_of_true trueAtA (by simpa [trueAtA, Realize] using part)
    · exact iff_of_false trueAtA (by simpa [trueAtA, Realize] using part)
  · intro agrees ⟨φ,qf⟩
    by_cases trueAtA : φ.Realize a
    · simpa [trueAtA, Realize] using (agrees φ qf).mp trueAtA
    · simpa [trueAtA, Realize] using fun truth => trueAtA ((agrees φ qf).mpr truth)

variable [Countable A]

private noncomputable def extensionClause {n : ℕ} (a : Fin n → A)
    (describes : (Fin (n + 1) → A) → CountableInfinitaryFormula L (n + 1)) :
    CountableInfinitaryFormula L n :=
  both
    (conjunction (fun x : A => ex (describes (Fin.snoc a x))))
    (all (disjunction (fun x : A => describes (Fin.snoc a x))))

omit [Countable L.Symbols] [L.Structure A] in
private theorem realizes_extension_clause {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (describes : (Fin (n + 1) → A) → CountableInfinitaryFormula L (n + 1)) :
    (extensionClause a describes).Realize b ↔
      (∀ x : A, ∃ y : B, (describes (Fin.snoc a x)).Realize (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, (describes (Fin.snoc a x)).Realize (Fin.snoc b y)) := by
  change (conjunction (fun x : A => ex (describes (Fin.snoc a x)))).Realize b ∧
    (∀ y : B, (disjunction (fun x : A => describes (Fin.snoc a x))).Realize (Fin.snoc b y)) ↔ _
  rw [realizes_conjunction]
  exact and_congr Iff.rfl (forall_congr' fun _ => realizes_disjunction _ _)

private noncomputable def characteristicStep (rank : Ordinal.{0})
    (previous : ∀ β, β < rank → β < ω₁ → ∀ n : ℕ,
      (Fin n → A) → CountableInfinitaryFormula L n)
    (hr : rank < ω₁) (n : ℕ) (a : Fin n → A) : CountableInfinitaryFormula L n :=
  letI := countable_ordinals_below rank hr
  both (quantifierFreeSignature a)
    (conjunction (fun β : Set.Iio rank =>
      extensionClause a (previous β.val β.property (β.property.trans hr) (n + 1))))

/-- The characteristic formula of a tuple at a countable ordinal. -/
noncomputable def rankCharacteristicFormula (rank : Ordinal.{0}) (hr : rank < ω₁)
    {n : ℕ} (a : Fin n → A) : CountableInfinitaryFormula L n :=
  Ordinal.lt_wf.fix (characteristicStep (L := L)) rank hr n a

private theorem rank_characteristic_equation (rank : Ordinal.{0}) (hr : rank < ω₁)
    {n : ℕ} (a : Fin n → A) :
    rankCharacteristicFormula (L := L) rank hr a =
      characteristicStep rank (fun β _ hβ _ args => rankCharacteristicFormula β hβ args) hr n a := by
  unfold rankCharacteristicFormula
  rw [WellFounded.fix_eq]

/-- The infinitary characteristic formula realizes exactly the corresponding
back-and-forth relation, in any comparison structure. -/
theorem realizes_rank_characteristic_iff (rank : Ordinal.{0}) (hr : rank < ω₁)
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (rankCharacteristicFormula (L := L) rank hr a).Realize b ↔
      BackAndForthMatches (L := L) rank a b := by
  induction rank using Ordinal.lt_wf.induction generalizing n with
  | h rank ih =>
    rw [rank_characteristic_equation]
    letI := countable_ordinals_below rank hr
    change (quantifierFreeSignature (L := L) a).Realize b ∧
      (conjunction (fun β : Set.Iio rank => extensionClause a
        (fun c => rankCharacteristicFormula β.val (β.property.trans hr) c))).Realize b ↔ _
    rw [realizes_quantifierFree_signature, realizes_conjunction, back_and_forth_unfold]
    have extension (β : Ordinal.{0}) (hβ : β < rank) :
        (extensionClause (L := L) a (fun c => rankCharacteristicFormula β (hβ.trans hr) c)).Realize b ↔
          (∀ x : A, ∃ y : B, BackAndForthMatches (L := L) β (Fin.snoc a x) (Fin.snoc b y)) ∧
          (∀ y : B, ∃ x : A, BackAndForthMatches (L := L) β (Fin.snoc a x) (Fin.snoc b y)) := by
      rw [realizes_extension_clause]
      simp only [ih β hβ]
    exact and_congr Iff.rfl ⟨fun all β hβ => (extension β hβ).mp (all ⟨β, hβ⟩),
      fun all β => (extension β.val β.property).mpr (all β.val β.property)⟩

end MathLibrary.ModelTheory
