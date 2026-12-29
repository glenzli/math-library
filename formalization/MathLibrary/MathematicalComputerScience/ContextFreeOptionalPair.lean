import MathLibrary.MathematicalComputerScience.ContextFreeLeftmostDerivations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two ordered nullable children

Each of the two A children chooses independently between the terminal
and empty productions. Enumerating those choices counts actual trees and
recovers the two leftmost derivations of the single-letter word.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

inductive OptionalNT
  | start | child
  deriving DecidableEq

open OptionalNT in
abbrev optionalPairGrammar : ContextFreeGrammar Unit where
  NT := OptionalNT
  initial := start
  rules := {⟨start, [.nonterminal child, .nonterminal child]⟩,
    ⟨child, [.terminal ()]⟩, ⟨child, []⟩}

abbrev optionalRoot : ContextFreeRule Unit OptionalNT :=
  ⟨OptionalNT.start, [.nonterminal OptionalNT.child, .nonterminal OptionalNT.child]⟩

abbrev optionalEmit : ContextFreeRule Unit OptionalNT := ⟨OptionalNT.child, [.terminal ()]⟩
abbrev optionalSkip : ContextFreeRule Unit OptionalNT := ⟨OptionalNT.child, []⟩

def optionalChild : Bool → ParseTree optionalPairGrammar (.nonterminal OptionalNT.child)
  | false => ParseTree.production (g := optionalPairGrammar) OptionalNT.child [] (by decide) .nil
  | true => ParseTree.production (g := optionalPairGrammar) OptionalNT.child [.terminal ()] (by decide) (.cons (.terminal ()) .nil)

def optionalPairTree (choices : Bool × Bool) : ParseTree optionalPairGrammar (.nonterminal OptionalNT.start) :=
  ParseTree.production (g := optionalPairGrammar) OptionalNT.start [.nonterminal OptionalNT.child, .nonterminal OptionalNT.child] (by decide)
    (.cons (optionalChild choices.1) (.cons (optionalChild choices.2) .nil))

theorem optionalChild_exhausts (tree : ParseTree optionalPairGrammar (.nonterminal OptionalNT.child)) :
    ∃ choice, optionalChild choice = tree := by
  cases tree with
  | production _ rhs present children =>
    have casesRhs : rhs = [.terminal ()] ∨ rhs = [] := by
      simpa [optionalPairGrammar, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq]
        using present
    rcases casesRhs with rfl | rfl
    · cases children with
      | cons tree tail =>
        cases tree
        cases tail
        exact ⟨true, rfl⟩
    · cases children
      exact ⟨false, rfl⟩

theorem optionalPairTree_bijective : Function.Bijective optionalPairTree := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ equal
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first | rfl | exact (by
      have rules := congrArg ParseTree.rules equal
      exact False.elim ((by decide : ¬ (_ = _)) rules))
  · intro tree
    cases tree with
    | production _ rhs present children =>
      have casesRhs : rhs = [.nonterminal OptionalNT.child, .nonterminal OptionalNT.child] := by
        simpa [optionalPairGrammar, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq]
          using present
      subst rhs
      cases children with
      | cons left remaining =>
        cases remaining with
        | cons right empty =>
          cases empty
          obtain ⟨a, rfl⟩ := optionalChild_exhausts left
          obtain ⟨b, rfl⟩ := optionalChild_exhausts right
          exact ⟨(a,b), rfl⟩

def optionMasks (word : List Unit) : Finset (Bool × Bool) :=
  Finset.univ.filter (fun choices => (optionalPairTree choices).yield = word)

noncomputable def optionalTreeFibre (word : List Unit) :
    optionMasks word ≃ {tree : ParseTree optionalPairGrammar (.nonterminal OptionalNT.start) // tree.yield = word} :=
  Equiv.ofBijective (fun choices =>
    ⟨optionalPairTree choices.val, (Finset.mem_filter.mp choices.property).2⟩) (by
     constructor
     · intro p q same
       exact Subtype.ext (optionalPairTree_bijective.injective (congrArg Subtype.val same))
     · intro t
       obtain ⟨choices, builds⟩ := optionalPairTree_bijective.surjective t.val
       have accepts : choices ∈ optionMasks word :=
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg ParseTree.yield builds).trans t.property⟩
       exact ⟨⟨choices, accepts⟩, Subtype.ext builds⟩)

theorem optional_pair_tree_count (word : List Unit) :
    Nat.card {tree : ParseTree optionalPairGrammar (.nonterminal OptionalNT.start) // tree.yield = word} =
      (optionMasks word).card := by
  rw [← Nat.card_congr (optionalTreeFibre word), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Math Workspace anchor: h-907e7a71e42c7b4e (optional pair counts empty single double). -/
theorem optional_pair_counts_empty_single_double :
    (Nat.card {tree : ParseTree optionalPairGrammar (.nonterminal OptionalNT.start) // tree.yield = []} = 1) ∧
    (Nat.card {tree : ParseTree optionalPairGrammar (.nonterminal OptionalNT.start) // tree.yield = [()]} = 2) ∧
    (Nat.card {tree : ParseTree optionalPairGrammar (.nonterminal OptionalNT.start) // tree.yield = [(), ()]} = 1) := by
  exact ⟨(optional_pair_tree_count []).trans (by decide),
    (optional_pair_tree_count [()]).trans (by decide),
    (optional_pair_tree_count [(), ()]).trans (by decide)⟩

/-- Math Workspace anchor: h-907e7a71e42c7b4e (optional pair single leftmost paths). -/
theorem optional_pair_single_leftmost_paths {trace : List (ContextFreeRule Unit OptionalNT)} :
    LeftmostPath optionalPairGrammar [.nonterminal OptionalNT.start] trace [.terminal ()] ↔
      trace = [optionalRoot, optionalEmit, optionalSkip] ∨
        trace = [optionalRoot, optionalSkip, optionalEmit] := by
  let traces := parseTreeEquivLeftmostPath (g := optionalPairGrammar) OptionalNT.start [()]
  constructor
  · intro path
    obtain ⟨t, equal⟩ := traces.surjective ⟨trace, path⟩
    obtain ⟨⟨a,b⟩, builds⟩ := optionalPairTree_bijective.surjective t.val
    have tokens : (optionalPairTree (a,b)).rules = trace :=
      (congrArg ParseTree.rules builds).trans (congrArg Subtype.val equal)
    have yields : (optionalPairTree (a,b)).yield = [()] := (congrArg ParseTree.yield builds).trans t.property
    cases a <;> cases b
    · contradiction
    · exact Or.inr tokens.symm
    · exact Or.inl tokens.symm
    · contradiction
  · rintro (rfl | rfl)
    · exact (optionalPairTree (true, false)).cursor.toPath
    · exact (optionalPairTree (false, true)).cursor.toPath

/-- Math Workspace anchor: h-907e7a71e42c7b4e (optional pair ambiguous). -/
theorem optional_pair_ambiguous : ¬ Unambiguous optionalPairGrammar := by
  intro allEqual
  have same := allEqual (optionalPairTree (true, false)) (optionalPairTree (false, true)) rfl
  have choices := optionalPairTree_bijective.injective same
  cases (Prod.mk.inj choices).1

end MathLibrary.MathematicalComputerScience.ContextFree
