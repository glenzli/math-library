import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Models of the equality language

A finite cardinality is expressed by a lower bound and the negation of the
next lower bound. Complete infinite equality theory gives the remaining
elementary equivalence class.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u v w z

/-- A sentence requiring exactly the specified finite cardinality. -/
def exactCardinalitySentence (L : Language.{u,v}) (n : ℕ) : L.Sentence :=
  (Sentence.cardGe L n) ⊓ (Sentence.cardGe L (n+1)).not

theorem realize_exactCardinalitySentence {L : Language.{u,v}} {M : Type w} [L.Structure M] (n : ℕ) :
    M ⊨ exactCardinalitySentence L n ↔ #M = (n : Cardinal.{w}) := by
  have both : M ⊨ exactCardinalitySentence L n ↔
      (M ⊨ Sentence.cardGe L n) ∧ (M ⊨ (Sentence.cardGe L (n+1)).not) :=
    Formula.realize_inf
  rw [both, Sentence.realize_not, Sentence.realize_cardGe, Sentence.realize_cardGe, not_le]
  have next : (↑(n+1) : Cardinal.{w}) = Order.succ (n : Cardinal.{w}) :=
    (Nat.cast_succ n).trans (Cardinal.succ_natCast n).symm
  rw [next, Order.lt_succ_iff]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩

private theorem infinite_equality_models_agree {M : Type w} {N : Type z}
    [Language.empty.Structure M] [Language.empty.Structure N] [Infinite M] [Infinite N] :
    M ≅[Language.empty] N := by
  have complete := Cardinal.empty_infinite_Theory_isComplete
  exact (complete.eq_complete_theory M).symm.trans (complete.eq_complete_theory N)

/-- Math Workspace anchor: h-2917e29f24c9ffc6 (Classification in the equality language).
Infinite equality models agree. Finite equality models agree just when
their numbers of elements coincide. -/
theorem equality_elementarilyEquivalent_iff {M : Type w} {N : Type z}
    [Language.empty.Structure M] [Language.empty.Structure N] :
    M ≅[Language.empty] N ↔
      (Infinite M ∧ Infinite N) ∨ (Finite M ∧ Finite N ∧ Nat.card M = Nat.card N) := by
  classical
  constructor
  · intro agrees
    by_cases infinite : Infinite M
    · exact Or.inl ⟨infinite,agrees.infinite_iff.mp infinite⟩
    · haveI : Finite M := not_infinite_iff_finite.mp infinite
      haveI : Finite N := not_infinite_iff_finite.mp (fun inf => infinite (agrees.infinite_iff.mpr inf))
      letI : Fintype M := Fintype.ofFinite M
      letI : Fintype N := Fintype.ofFinite N
      have exactM : M ⊨ exactCardinalitySentence Language.empty (Fintype.card M) :=
        (realize_exactCardinalitySentence _).mpr (Cardinal.mk_fintype M)
      have exactN := (realize_exactCardinalitySentence _).mp
        ((agrees.realize_sentence _).mp exactM)
      have equal : Fintype.card M = Fintype.card N := by
        rw [Cardinal.mk_fintype] at exactN
        exact (Nat.cast_inj.mp exactN).symm
      exact Or.inr ⟨inferInstance,inferInstance,by simpa only [Nat.card_eq_fintype_card] using equal⟩
  · rintro (⟨infiniteM,infiniteN⟩ | ⟨finiteM,finiteN,equal⟩)
    · letI := infiniteM
      letI := infiniteN
      exact infinite_equality_models_agree
    · letI := finiteM
      letI := finiteN
      letI : Fintype M := Fintype.ofFinite M
      letI : Fintype N := Fintype.ofFinite N
      have size : Fintype.card M = Fintype.card N := by
        simpa only [Nat.card_eq_fintype_card] using equal
      obtain ⟨equiv⟩ := Fintype.card_eq.mp size
      let iso : M ≃[Language.empty] N := { toEquiv := equiv }
      exact elementarilyEquivalent_iff.mpr (StrongHomClass.realize_sentence iso)

/-- Math Workspace anchor: h-eca80fd5657b543b (Natural numbers and their powerset).
The natural numbers and their powerset are elementarily equivalent in the
equality language, but no isomorphism can exist between them. -/
theorem naturals_powerset_equality_example :
    letI : Language.empty.Structure ℕ := emptyStructure
    letI : Language.empty.Structure (Set ℕ) := emptyStructure
    (ℕ ≅[Language.empty] Set ℕ) ∧ ¬ Nonempty (ℕ ≃[Language.empty] Set ℕ) := by
  letI : Language.empty.Structure ℕ := emptyStructure
  letI : Language.empty.Structure (Set ℕ) := emptyStructure
  haveI : Infinite (Set ℕ) :=
    Infinite.of_injective (fun n : ℕ => ({n} : Set ℕ)) Set.singleton_injective
  exact ⟨infinite_equality_models_agree, fun ⟨f⟩ => Function.cantor_surjective f f.surjective⟩

end MathLibrary.ModelTheory
