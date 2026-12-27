import MathLibrary.ModelTheory.ScottSentenceConstruction
import Mathlib.Data.Set.Finite.Basic

/-!
# Rank zero and the Scott sentence in the language of equality

Finite tuples in the empty nonlogical language carry only equality data. The
empty-tuple condition alone imposes no restriction. The full rank-zero Scott
sentence of an infinite structure asserts infinitude through its extension
clauses.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Ordinal

namespace MathLibrary.ModelTheory

universe u v

private local instance (M : Type) : Language.empty.Structure M := emptyStructure

private local instance : Countable Language.empty.Symbols := by
  letI : IsEmpty Language.empty.Symbols :=
    ⟨fun x => match x with | .inl s => Empty.elim s.2 | .inr s => Empty.elim s.2⟩
  infer_instance

private def equalityTermVariable {α : Type u} : Language.empty.Term α → α
  | .var i => i
  | .func symbol _ => Empty.elim symbol

private theorem realize_equality_term {M : Type} {α : Type u} (a : α → M)
    (t : Language.empty.Term α) : t.realize a = a (equalityTermVariable t) := by
  cases t with
  | var _ => rfl
  | func symbol _ => exact Empty.elim symbol

private theorem equality_qf_realize {A B : Type} {α : Type u} {m : ℕ}
    {φ : Language.empty.BoundedFormula α m} (qf : φ.IsQF)
    (a : α → A) (b : α → B) (xs : Fin m → A) (ys : Fin m → B)
    (pattern : ∀ i j, Sum.elim a xs i = Sum.elim a xs j ↔ Sum.elim b ys i = Sum.elim b ys j) :
    φ.Realize a xs ↔ φ.Realize b ys := by
  induction qf with
  | falsum => rfl
  | of_isAtomic atom =>
    cases atom with
    | equal s t =>
      change s.realize (Sum.elim a xs) = t.realize (Sum.elim a xs) ↔
        s.realize (Sum.elim b ys) = t.realize (Sum.elim b ys)
      simp only [realize_equality_term]
      exact pattern _ _
    | rel symbol _ => exact Empty.elim symbol
  | imp _ _ hp hq => exact imp_congr hp hq

/-- In pure equality, the rank-zero relation records precisely equality of coordinates. -/
theorem equality_back_and_forth_zero_iff {A B : Type} {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    BackAndForthMatches (L := Language.empty) 0 a b ↔ ∀ i j, a i = a j ↔ b i = b j := by
  rw [back_and_forth_zero_iff]
  constructor
  · intro qf i j
    exact qf ((Term.var i).equal (.var j)) (BoundedFormula.IsAtomic.equal _ _).isQF
  · intro pattern φ qf
    apply equality_qf_realize qf a b default default
    rintro (i | i) (j | j)
    · exact pattern i j
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

private theorem fresh_outside_finite_range {M : Type} [Infinite M] {n : ℕ} (a : Fin n → M) :
    ∃ x : M, x ∉ Set.range a := by
  classical
  by_contra failure
  have full : Set.range a = Set.univ := Set.eq_univ_of_forall (fun x => by
    by_contra unseen
    exact failure ⟨x, unseen⟩)
  have finite : (Set.univ : Set M).Finite := full ▸ Set.finite_range a
  exact Set.infinite_univ finite

private theorem equality_pattern_extends {A B : Type} [Infinite B] {n : ℕ}
    {a : Fin n → A} {b : Fin n → B}
    (pattern : ∀ i j, a i = a j ↔ b i = b j) (x : A) :
    ∃ y : B, ∀ i j : Fin (n + 1), (Fin.snoc a x : Fin (n + 1) → A) i = (Fin.snoc a x : Fin (n + 1) → A) j ↔ (Fin.snoc b y : Fin (n + 1) → B) i = (Fin.snoc b y : Fin (n + 1) → B) j := by
  classical
  have assembled {y : B} (compare : ∀ i, a i = x ↔ b i = y) :
      ∀ i j : Fin (n + 1), (Fin.snoc a x : Fin (n + 1) → A) i = (Fin.snoc a x : Fin (n + 1) → A) j ↔ (Fin.snoc b y : Fin (n + 1) → B) i = (Fin.snoc b y : Fin (n + 1) → B) j := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
          (eq_comm.trans ((compare j).trans eq_comm))
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using compare i
      · simpa only [Fin.snoc_castSucc] using pattern i j
  by_cases old : x ∈ Set.range a
  · obtain ⟨i, hi⟩ := old
    exact ⟨b i, assembled (fun j => hi ▸ pattern j i)⟩
  · obtain ⟨y, fresh⟩ := fresh_outside_finite_range b
    exact ⟨y, assembled (fun i => iff_of_false (fun eq => old ⟨i, eq⟩)
      (fun eq => fresh ⟨i, eq⟩))⟩

/-- Math Workspace anchor: h-e750cda4bd9debe2 (纯等号的 Scott 句刻画无限性).
Rank zero already permits one more match between any two infinite
pure-equality structures. -/
theorem infinite_equality_rank_zero_stable {A B : Type} [Infinite A] [Infinite B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    BackAndForthMatches (L := Language.empty) 0 a b ↔
      BackAndForthMatches (L := Language.empty) (Order.succ 0) a b := by
  refine ⟨?_, fun h => h.mono (Order.le_succ _)⟩
  intro initial
  have pattern := (equality_back_and_forth_zero_iff a b).mp initial
  refine (back_and_forth_successor_iff 0 a b).mpr ⟨initial.quantifierFree, ?_, ?_⟩
  · intro x
    obtain ⟨y, agrees⟩ := equality_pattern_extends pattern x
    exact ⟨y, (equality_back_and_forth_zero_iff _ _).mpr agrees⟩
  · intro y
    obtain ⟨x, agrees⟩ := equality_pattern_extends (fun i j => (pattern i j).symm) y
    exact ⟨x, (equality_back_and_forth_zero_iff _ _).mpr (fun i j => (agrees i j).symm)⟩

/-- Math Workspace anchor: h-e750cda4bd9debe2 (纯等号的 Scott 句刻画无限性).
The empty-tuple rank-zero condition holds in every comparison structure
of the pure equality language. -/
theorem equality_empty_rank_zero_formula_accepts_every_structure
    (A B : Type) [Countable A] :
    (rankCharacteristicFormula (L := Language.empty) 0 (Ordinal.omega_pos 1)
      (default : Fin 0 → A)).Realize (default : Fin 0 → B) :=
  (realizes_rank_characteristic_iff _ _ _ _).mpr
    ((equality_back_and_forth_zero_iff _ _).mpr (fun i => Fin.elim0 i))

/-- Math Workspace anchor: h-e750cda4bd9debe2 (纯等号的 Scott 句刻画无限性).
Keeping all extension clauses gives exactly the infinite structures. -/
theorem equality_rank_zero_scott_sentence_iff_infinite
    (A B : Type) [Countable A] [Infinite A] :
    (scottSentenceAtRank (L := Language.empty) A 0 (Ordinal.omega_pos 1)).Realize
      (default : Fin 0 → B) ↔ Infinite B := by
  classical
  rw [realizes_scott_sentence_at_rank_iff]
  constructor
  · rintro ⟨_, extension⟩
    by_contra notInfinite
    letI : Finite B := not_infinite_iff_finite.mp notInfinite
    letI := Fintype.ofFinite B
    let n := Fintype.card B
    let b : Fin n ≃ B := (Fintype.equivFin B).symm
    let a : Fin n → A := Infinite.natEmbedding A ∘ Fin.val
    have initial : BackAndForthMatches (L := Language.empty) 0 a b :=
      (equality_back_and_forth_zero_iff _ _).mpr
        (fun i j => ((Infinite.natEmbedding A).injective.comp Fin.val_injective).eq_iff.trans
          b.injective.eq_iff.symm)
    obtain ⟨x, fresh⟩ := fresh_outside_finite_range a
    obtain ⟨y, extensionMatches⟩ := ((back_and_forth_successor_iff 0 a b).mp (extension a b initial)).2.1 x
    obtain ⟨i, eq⟩ := b.surjective y
    have patternExtended := (equality_back_and_forth_zero_iff _ _).mp extensionMatches
    have equalOnRight : (Fin.snoc b y : Fin (n + 1) → B) i.castSucc = (Fin.snoc b y : Fin (n + 1) → B) (Fin.last n) := by simpa using eq
    have equalOnLeft := (patternExtended i.castSucc (Fin.last n)).mpr equalOnRight
    exact fresh ⟨i, by simpa using equalOnLeft⟩
  · intro h
    letI : Infinite B := h
    refine ⟨(equality_back_and_forth_zero_iff _ _).mpr (fun i => Fin.elim0 i), ?_⟩
    intro n a b agrees
    exact (infinite_equality_rank_zero_stable a b).mp agrees

end MathLibrary.ModelTheory
