import MathLibrary.ModelTheory.RankCharacteristicFormulas
import MathLibrary.ModelTheory.CountableTupleOrbits

/-!
# Scott sentences and formulas for tuple orbits

The sentence asserts the characteristic formula of the empty tuple, and
universally closes the extension implication for each finite source tuple.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Ordinal
open scoped Ordinal

namespace MathLibrary.ModelTheory

universe u v

variable {L : Language.{u,v}} [Countable L.Symbols]
variable {A B : Type} [L.Structure A] [L.Structure B] [Countable A]

open CountableInfinitaryFormula

private theorem successor_is_countable {rank : Ordinal.{0}} (hr : rank < ω₁) :
    Order.succ rank < ω₁ :=
  (Cardinal.isSuccLimit_omega 1).succ_lt hr

/-- The empty-tuple condition and the extension clauses at a chosen countable rank. -/
noncomputable def scottSentenceAtRank (A : Type) [L.Structure A] [Countable A]
    (rank : Ordinal.{0}) (hr : rank < ω₁) : CountableInfinitaryFormula L 0 :=
  both (rankCharacteristicFormula rank hr (default : Fin 0 → A))
    (conjunction (fun tuple : Σ n : ℕ, Fin n → A =>
      universalClosure (implies
        (rankCharacteristicFormula rank hr tuple.2)
        (rankCharacteristicFormula (Order.succ rank) (successor_is_countable hr) tuple.2))))

/-- Realizing the Scott sentence at a rank is equivalent to the empty tuple
matching and every matching tuple being extendible at that rank. -/
theorem realizes_scott_sentence_at_rank_iff (rank : Ordinal.{0}) (hr : rank < ω₁) :
    (scottSentenceAtRank (L := L) A rank hr).Realize (default : Fin 0 → B) ↔
      BackAndForthMatches (L := L) rank (default : Fin 0 → A) (default : Fin 0 → B) ∧
        ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B),
          BackAndForthMatches (L := L) rank a b →
            BackAndForthMatches (L := L) (Order.succ rank) a b := by
  change (rankCharacteristicFormula (L := L) rank hr (default : Fin 0 → A)).Realize
    (default : Fin 0 → B) ∧
      (conjunction (fun tuple : Σ n : ℕ, Fin n → A => universalClosure (implies
        (rankCharacteristicFormula rank hr tuple.2)
        (rankCharacteristicFormula (Order.succ rank) (successor_is_countable hr) tuple.2)))).Realize
        (default : Fin 0 → B) ↔ _
  rw [realizes_rank_characteristic_iff, realizes_conjunction]
  apply and_congr Iff.rfl
  constructor
  · intro each n a b agreement
    have implication := (realizes_universal_closure _).mp (each ⟨n, a⟩) b
    have witnessed := (realizes_rank_characteristic_iff rank hr a b).mpr agreement
    exact (realizes_rank_characteristic_iff _ (successor_is_countable hr) a b).mp (implication witnessed)
  · intro extracts ⟨n, a⟩
    apply (realizes_universal_closure _).mpr
    intro b truth
    have matchesRank := (realizes_rank_characteristic_iff rank hr a b).mp truth
    exact (realizes_rank_characteristic_iff _ (successor_is_countable hr) a b).mpr
      (extracts a b matchesRank)

/-- The source structure realizes the sentence at a stabilization rank. -/
theorem realizes_scott_sentence_at_stable_rank (rank : Ordinal.{0}) (hr : rank < ω₁)
    (stable : ∀ {n : ℕ} (a b : Fin n → A), BackAndForthMatches (L := L) rank a b →
      BackAndForthMatches (L := L) (Order.succ rank) a b) :
    (scottSentenceAtRank (L := L) A rank hr).Realize (default : Fin 0 → A) := by
  have empty := back_and_forth_of_equiv (Language.Equiv.refl L A) rank (default : Fin 0 → A)
  rw [Unique.eq_default ((Language.Equiv.refl L A) ∘ (default : Fin 0 → A))] at empty
  exact (realizes_scott_sentence_at_rank_iff rank hr).mpr ⟨empty, stable⟩

/-- A matched tuple in a countable model of the Scott sentence extends to a
full isomorphism with the original structure. -/
theorem ScottSentence_match_extends_to_equiv [Nonempty A] [Nonempty B] [Countable B]
    (rank : Ordinal.{0}) (hr : rank < ω₁)
    (model : (scottSentenceAtRank (L := L) A rank hr).Realize (default : Fin 0 → B))
    {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (agrees : BackAndForthMatches (L := L) rank a b) :
    ∃ e : A ≃[L] B, ∀ i, e (a i) = b i := by
  have steps (m : ℕ) (x : Fin m → A) (y : Fin m → B)
      (agreement : BackAndForthMatches (L := L) rank x y) :=
    ((back_and_forth_successor_iff rank x y).mp
      (((realizes_scott_sentence_at_rank_iff rank hr).mp model).2 x y agreement)).2
  exact equiv_of_countable_back_and_forth_family
    (fun _ x y => BackAndForthMatches (L := L) rank x y)
    (fun h => h.quantifierFree)
    (fun {m} {x y} h => (steps m x y h).1)
    (fun {m} {x y} h => (steps m x y h).2)
    agrees

/-- Math Workspace anchor: h-433c2dbe12a7cba3 (可数结构的 Scott 句).
A countable structure in a countable language has an actual infinitary
sentence determining its isomorphism type among countable structures. -/
theorem scott_sentence_of_countable_structure (A : Type) [L.Structure A] [Countable A] [Nonempty A] :
    ∃ σ : CountableInfinitaryFormula L 0,
      σ.Realize (default : Fin 0 → A) ∧
      ∀ (B : Type) [L.Structure B] [Countable B] [Nonempty B],
        σ.Realize (default : Fin 0 → B) ↔ Nonempty (A ≃[L] B) := by
  obtain ⟨rank, below, stabilization⟩ := countable_back_and_forth_stabilizes (L := L) A
  let σ := scottSentenceAtRank (L := L) A rank below
  have self := realizes_scott_sentence_at_stable_rank (L := L) rank below
    (fun a b => (stabilization a b).mp)
  refine ⟨σ, self, fun B _ _ _ => ⟨?_, ?_⟩⟩
  · intro model
    have empty := ((realizes_scott_sentence_at_rank_iff rank below).mp model).1
    obtain ⟨e, _⟩ := ScottSentence_match_extends_to_equiv rank below model empty
    exact ⟨e⟩
  · rintro ⟨e⟩
    have carried := (realizes_equiv e σ (default : Fin 0 → A)).mp self
    rwa [Unique.eq_default (e ∘ (default : Fin 0 → A))] at carried

/-- Math Workspace anchor: h-2e46d47abbf906e1 (特征公式给出元组像).
In any countable model of the Scott sentence, the characteristic formula
selects exactly the images of the specified tuple under isomorphisms. -/
theorem characteristic_formula_iff_images_in_scott_model [Nonempty A] [Nonempty B] [Countable B]
    (rank : Ordinal.{0}) (hr : rank < ω₁)
    (model : (scottSentenceAtRank (L := L) A rank hr).Realize (default : Fin 0 → B))
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (rankCharacteristicFormula (L := L) rank hr a).Realize b ↔
      ∃ e : A ≃[L] B, ∀ i, e (a i) = b i := by
  rw [realizes_rank_characteristic_iff]
  refine ⟨ScottSentence_match_extends_to_equiv rank hr model, ?_⟩
  rintro ⟨e, eq⟩
  rw [← funext eq]
  exact back_and_forth_of_equiv e rank a

/-- Math Workspace anchor: h-2e46d47abbf906e1 (特征公式给出元组像).
At a stabilization rank, the characteristic formula defines the
automorphism orbit in the original countable structure. -/
theorem characteristic_formula_defines_countable_tuple_orbit (A : Type)
    [L.Structure A] [Countable A] [Nonempty A] :
    ∃ (rank : Ordinal.{0}) (hr : rank < ω₁), ∀ {n : ℕ} (a b : Fin n → A),
      (rankCharacteristicFormula (L := L) rank hr a).Realize b ↔
        ∃ e : A ≃[L] A, ∀ i, e (a i) = b i := by
  obtain ⟨rank, hr, _, orbits⟩ := countable_back_and_forth_stabilization_and_orbits (L := L) A
  exact ⟨rank, hr, fun a b => (realizes_rank_characteristic_iff rank hr a b).trans (orbits a b)⟩

end MathLibrary.ModelTheory
