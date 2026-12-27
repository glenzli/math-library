import MathLibrary.Combinatorics.OrderDimension.AlternatingCycles.Reversibility
import MathLibrary.Combinatorics.OrderDimension.ChainProducts.RankEmbeddings
import MathLibrary.Combinatorics.OrderDimension.StandardExamples.StandardExample
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset

namespace MathLibrary.Combinatorics.OrderDimension.Exercises

open Finset

namespace ThreePointAntichain

/-- The three distinct points of the equality order. -/
inductive Point
  | a | b | c
  deriving DecidableEq

open Point

instance : Fintype Point where
  elems := {a, b, c}
  complete x := by cases x <;> decide

instance : PartialOrder Point where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp] theorem le_iff_eq {x y : Point} : x ≤ y ↔ x = y := Iff.rfl

/-- The requests are exactly `(a,b)`, `(b,c)`, and `(c,a)`. -/
def request : Point → Point → Prop
  | a, b | b, c | c, a => True
  | _, _ => False

theorem requests_incomparable {x y : Point} (h : request x y) : Incomparable x y := by
  cases x <;> cases y <;> simp_all [request, Incomparable]

private def rank (i : Fin 3) : Point → ℕ :=
  match i.val with
  | 0 => fun | c => 0 | b => 1 | a => 2
  | 1 => fun | a => 0 | c => 1 | b => 2
  | _ => fun | b => 0 | a => 1 | c => 2

private theorem rank_injective (i : Fin 3) : Function.Injective (rank i) :=
  (by decide : ∀ (i : Fin 3) (x y : Point), rank i x = rank i y → x = y) i

/-- The three explicit extensions in the order given by the answer. -/
def extension (i : Fin 3) : ExtensionOrder Point where
  rel x y := rank i x ≤ rank i y
  extends_le h := (congrArg (rank i) h).le
  trans := Nat.le_trans
  antisymm h h' := rank_injective i (Nat.le_antisymm h h')
  total x y := Nat.le_total (rank i x) (rank i y)

/-- The orders c<b<a, a<c<b, and b<a<c each reverse the indicated two requests. -/
theorem two_requests_at_a_time :
    (extension 0).Reverses a b ∧ (extension 0).Reverses b c ∧
    (extension 1).Reverses b c ∧ (extension 1).Reverses c a ∧
    (extension 2).Reverses c a ∧ (extension 2).Reverses a b := by
  simp only [ExtensionOrder.Reverses, extension]
  decide

/-- Each reversal ends where the next one starts, so all three weak links are equalities. -/
theorem three_equal_links :
    AlternatingStep request b a ∧ AlternatingStep request a c ∧ AlternatingStep request c b :=
  ⟨⟨a, trivial, le_rfl⟩, ⟨c, trivial, le_rfl⟩, ⟨b, trivial, le_rfl⟩⟩

theorem genuine_alternating_cycle : HasAlternatingCycle request := by
  obtain ⟨first, second, third⟩ := three_equal_links
  exact ⟨b, ((Relation.TransGen.single first).tail second).tail third⟩

/-- The cycle excludes a single extension reversing all three requests. -/
theorem no_common_reversal : ¬ Reversible request :=
  fun h => ((reversible_iff_no_alternating_cycle request).mp h) genuine_alternating_cycle

/-- Replacing the weak comparison by a strict one erases this obstruction. -/
theorem no_cycle_with_strict_links :
    ¬ ∃ x : Point, Relation.TransGen (fun u v => ∃ z, request z u ∧ z < v) x x := by
  have noStrict {x y : Point} (strict : x < y) : False :=
    strict.not_ge (le_iff_eq.mpr (le_iff_eq.mp strict.le).symm)
  rintro ⟨_, cycle⟩
  cases cycle with
  | single edge => exact noStrict edge.choose_spec.2
  | tail _ edge => exact noStrict edge.choose_spec.2

end ThreePointAntichain

namespace BooleanLattice

variable {n : ℕ}

/-- The membership indicator of a finite subset, valued in the two-element chain. -/
def indicator {α : Type*} [DecidableEq α] (A : Finset α) (i : α) : Bool :=
  decide (i ∈ A)

/-- Inclusion is exactly pointwise comparison of the membership indicators. -/
theorem subset_iff_indicator_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    A ≤ B ↔ ∀ i, indicator A i ≤ indicator B i := by
  constructor
  · intro included i
    by_cases inA : i ∈ A
    · have inB := included inA
      simp [indicator, inA, inB]
    · simp [indicator, inA]
  · intro included i inA
    by_contra absent
    have h := included i
    simp [indicator, inA, absent] at h
    exact (by decide : ¬ true ≤ false) h

/-- The Boolean lattice embeds into one two-element chain for each ground-set point. -/
def indicator_embedding (α : Type*) [DecidableEq α] : Finset α ↪o (α → Bool) where
  toFun A i := indicator A i
  inj' := by
    intro A B equal
    apply le_antisymm
    · exact (subset_iff_indicator_le A B).mpr (fun i => le_of_eq (congrFun equal i))
    · exact (subset_iff_indicator_le B A).mpr (fun i => le_of_eq (congrFun equal.symm i))
  map_rel_iff' := fun {A B} => (subset_iff_indicator_le A B).symm

/-- Instantiate the chain-product theorem at the actual membership coordinates. -/
theorem boolean_upper_bound (n : ℕ) :
    ∃ family : Fin n → ExtensionOrder (Finset (Fin n)), Realizes family :=
  realizer_of_chain_product_embedding (C := fun _ : Fin n => Bool) (indicator_embedding (Fin n))

private def restrict_extension {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (embed : P ↪o Q) (E : ExtensionOrder Q) : ExtensionOrder P where
  rel x y := E.rel (embed x) (embed y)
  extends_le h := E.extends_le (embed.monotone h)
  trans h h' := E.trans h h'
  antisymm h h' := embed.injective (E.antisymm h h')
  total x y := E.total (embed x) (embed y)

private theorem restrict_realizer {P Q I : Type*} [PartialOrder P] [PartialOrder Q]
    (embed : P ↪o Q) {family : I → ExtensionOrder Q} (realizes : Realizes family) :
    Realizes (fun i => restrict_extension embed (family i)) := by
  intro x y
  exact embed.le_iff_le.symm.trans (realizes (embed x) (embed y))

/-- Map the lower level to singleton sets and the upper level to their complements. -/
def standard_subsets : StandardExamples.Vertex n → Finset (Fin n)
  | .lower i => {i}
  | .upper i => ({i} : Finset (Fin n))ᶜ

private theorem standard_subsets_reflects (hn : 3 ≤ n) {x y : StandardExamples.Vertex n} :
    standard_subsets x ≤ standard_subsets y ↔ x ≤ y := by
  cases x with
  | lower i =>
    cases y with
    | lower j => simp [standard_subsets]
    | upper j => simpa [standard_subsets] using (not_congr (eq_comm : j = i ↔ i = j))
  | upper i =>
    cases y with
    | lower j =>
      have impossible : ¬ ({i} : Finset (Fin n))ᶜ ⊆ {j} := by
        intro included
        have h := card_le_card included
        simp only [card_compl, Fintype.card_fin, card_singleton] at h
        omega
      exact ⟨fun h => (impossible h).elim, fun h => (StandardExamples.not_upper_le_lower h).elim⟩
    | upper j => simp [standard_subsets, eq_comm]

/-- For at least three ground-set points these subsets induce the standard example. -/
def standard_embedding (hn : 3 ≤ n) : StandardExamples.Vertex n ↪o Finset (Fin n) where
  toFun := standard_subsets
  inj' := by
    intro x y equal
    exact le_antisymm ((standard_subsets_reflects hn).mp equal.le)
      ((standard_subsets_reflects hn).mp equal.ge)
  map_rel_iff' := standard_subsets_reflects hn

/-- Restricting any Boolean-lattice realizer to the embedded standard example gives the lower bound. -/
theorem standard_lower_bound (hn : 3 ≤ n) {I : Type*} [Fintype I]
    (family : I → ExtensionOrder (Finset (Fin n))) (realizes : Realizes family) :
    n ≤ Fintype.card I :=
  StandardExamples.realizer_card_lower_bound _ (restrict_realizer (standard_embedding hn) realizes)

/-- On two points the singleton and co-singleton levels coincide. -/
theorem two_singleton_complements :
    ({0} : Finset (Fin 2))ᶜ = {1} ∧ ({1} : Finset (Fin 2))ᶜ = {0} := by
  decide

/-- The two incomparable singleton sets require two different reversing extensions. -/
theorem two_point_lower_bound {I : Type*} [Fintype I]
    (family : I → ExtensionOrder (Finset (Fin 2))) (realizes : Realizes family) :
    2 ≤ Fintype.card I := by
  classical
  have reverser {A B : Finset (Fin 2)} (absent : ¬ A ≤ B) :
      ∃ i, (family i).Reverses A B := by
    have notAll : ¬ ∀ i, (family i).rel A B := fun all => absent ((realizes A B).mpr all)
    obtain ⟨i, h⟩ := not_forall.mp notAll
    exact ⟨i, ((family i).total A B).resolve_left h, h⟩
  obtain ⟨i, reverse₁⟩ := reverser (by decide : ¬ ({0} : Finset (Fin 2)) ≤ {1})
  obtain ⟨j, reverse₂⟩ := reverser (by decide : ¬ ({1} : Finset (Fin 2)) ≤ {0})
  have different : i ≠ j := fun equal => reverse₁.2 (equal.symm ▸ reverse₂.1)
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i, j, different⟩⟩

/-- The one-point Boolean lattice is an actual chain. -/
theorem one_point_chain (A B : Finset (Fin 1)) : A ≤ B ∨ B ≤ A :=
  (by decide : ∀ s t : Finset (Fin 1), s ≤ t ∨ t ≤ s) A B

/-- The least positive size of a realizer on the Boolean lattice on `Fin n` is `n`. -/
theorem boolean_fin_dimension (hn : 1 ≤ n) :
    IsLeast {d : ℕ | 0 < d ∧ ∃ family : Fin d → ExtensionOrder (Finset (Fin n)), Realizes family}
      n := by
  obtain ⟨family, realizes⟩ := boolean_upper_bound n
  refine ⟨⟨by omega, family, realizes⟩, ?_⟩
  rintro d ⟨positive, candidate, agrees⟩
  by_cases one : n = 1
  · omega
  by_cases two : n = 2
  · subst n
    simpa only [Fintype.card_fin] using two_point_lower_bound candidate agrees
  · simpa only [Fintype.card_fin] using standard_lower_bound (by omega) candidate agrees

private def subset_relabel {α β : Type*} (e : α ≃ β) : Finset α ≃o Finset β where
  toEquiv := e.finsetCongr
  map_rel_iff' := map_subset_map

/-- The same exact dimension holds for the inclusion order on any nonempty finite ground set. -/
theorem boolean_lattice_dimension {α : Type*} [Fintype α] (positive : 1 ≤ Fintype.card α) :
    IsLeast {d : ℕ | 0 < d ∧ ∃ family : Fin d → ExtensionOrder (Finset α), Realizes family}
      (Fintype.card α) := by
  let labels := subset_relabel (Fintype.equivFin α)
  obtain ⟨family, realizes⟩ := boolean_upper_bound (Fintype.card α)
  refine ⟨⟨by omega, (fun i => restrict_extension labels.toOrderEmbedding (family i)),
    restrict_realizer labels.toOrderEmbedding realizes⟩, ?_⟩
  rintro d ⟨hd, candidate, agrees⟩
  exact (boolean_fin_dimension positive).2
    ⟨hd, (fun i => restrict_extension labels.symm.toOrderEmbedding (candidate i)),
      restrict_realizer labels.symm.toOrderEmbedding agrees⟩

end BooleanLattice

end MathLibrary.Combinatorics.OrderDimension.Exercises
