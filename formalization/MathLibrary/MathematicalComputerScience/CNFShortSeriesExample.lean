import MathLibrary.MathematicalComputerScience.CNFParseGeneratingSeries
import MathLibrary.MathematicalComputerScience.CYKCountingTable
import Mathlib.Tactic.Ring

/-! The exact two polynomial series and six words from the first exercise. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PowerSeries

abbrev shortSeriesGrammar : ContextFreeGrammar Bool where
  NT := Bool
  initial := false
  rules := {⟨false,[.nonterminal true,.nonterminal true]⟩,⟨false,[.terminal true]⟩,⟨false,[]⟩,
    ⟨true,[.terminal false]⟩,⟨true,[.terminal true]⟩}

theorem shortSeriesGrammar_normal : InChomskyNormalForm shortSeriesGrammar := by
  constructor
  · unfold FreshStart
    decide
  · intro rule member
    change rule ∈ ({⟨false,[.nonterminal true,.nonterminal true]⟩,⟨false,[.terminal true]⟩,⟨false,[]⟩,
      ⟨true,[.terminal false]⟩,⟨true,[.terminal true]⟩} : Finset (ContextFreeRule Bool Bool)) at member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨true,true,rfl⟩)
    · exact Or.inr (Or.inl ⟨true,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨false,rfl⟩)
    · exact Or.inr (Or.inl ⟨true,rfl⟩)

/-- Math Workspace anchor: h-253dd6263dfe94e1 (short_series_exact_polynomials). -/
theorem short_series_exact_polynomials :
    cnfParseSeries shortSeriesGrammar true = C 2 * X ∧
      cnfParseSeries shortSeriesGrammar false = 1 + X + C 4 * X^2 := by
  have childEmpty : emptyRuleCount shortSeriesGrammar true = 0 := by decide
  have childLexical : (lexicalChoices shortSeriesGrammar true).card = 2 := by decide
  have childBinary : binaryChoices shortSeriesGrammar true = ∅ := by decide
  have startEmpty : emptyRuleCount shortSeriesGrammar false = 1 := by decide
  have startLexical : (lexicalChoices shortSeriesGrammar false).card = 1 := by decide
  have startBinary : binaryChoices shortSeriesGrammar false = {(true,true)} := by decide
  have child := cnf_parse_series_root_equations shortSeriesGrammar_normal true
  rw [cnfRootSeries,childEmpty,childLexical,childBinary] at child
  simp at child
  refine ⟨child,?_⟩
  rw [cnf_parse_series_root_equations shortSeriesGrammar_normal false,cnfRootSeries,startEmpty,startLexical,startBinary,
    Finset.sum_singleton,child,map_one,one_mul]
  simp only [map_ofNat]
  ring

def shortSeriesWords : Finset (List Bool) :=
  {[],[true],[false,false],[false,true],[true,false],[true,true]}

private theorem short_child_yield (tree : ParseTree shortSeriesGrammar (.nonterminal true)) :
    ∃ letter, tree.yield = [letter] := by
  rcases cnf_tree_cases shortSeriesGrammar_normal tree with ⟨start,_,_⟩ | ⟨letter,present,rfl⟩ |
    ⟨left,right,present,_,_,_⟩
  · contradiction
  · exact ⟨letter,lexicalTree_yield _⟩
  · have noBinary : ∀ b c : Bool, binaryProduction shortSeriesGrammar true b c ∉ shortSeriesGrammar.rules :=
      by decide
    exact (noBinary left right present).elim

/-- Math Workspace anchor: h-253dd6263dfe94e1 (short_series_exact_language). -/
theorem short_series_exact_language (word : List Bool) :
    word ∈ shortSeriesGrammar.language ↔ word ∈ shortSeriesWords := by
  constructor
  · intro member
    obtain ⟨tree,rfl⟩ := (language_iff_parse_tree word).mp member
    rcases cnf_tree_cases shortSeriesGrammar_normal tree with ⟨_,present,rfl⟩ | ⟨letter,present,rfl⟩ |
      ⟨b,c,present,left,right,rfl⟩
    · simp [shortSeriesWords]
    · have onlyB : ∀ letter : Bool, lexicalProduction shortSeriesGrammar false letter ∈
          shortSeriesGrammar.rules → letter = true := by decide
      obtain rfl := onlyB letter present
      simp [shortSeriesWords]
    · have onlyAA : ∀ b c : Bool, binaryProduction shortSeriesGrammar false b c ∈
          shortSeriesGrammar.rules → b = true ∧ c = true := by decide
      obtain ⟨rfl,rfl⟩ := onlyAA b c present
      obtain ⟨first,firstEq⟩ := short_child_yield left
      obtain ⟨second,secondEq⟩ := short_child_yield right
      rw [binaryTree_yield,firstEq,secondEq]
      cases first <;> cases second <;> decide
  · intro member
    have all : ∀ word ∈ shortSeriesWords, cykRecognizes shortSeriesGrammar word = true := by decide
    exact (cykRecognizes_spec shortSeriesGrammar_normal word).mp (all word member)

/-- Math Workspace anchor: h-253dd6263dfe94e1 (short_series_unambiguous). -/
theorem short_series_unambiguous : Unambiguous shortSeriesGrammar := by
  intro first second equal
  have accepts := (language_iff_parse_tree first.yield).mpr ⟨first,rfl⟩
  have small := (short_series_exact_language first.yield).mp accepts
  have all : ∀ word ∈ shortSeriesWords, cykCount shortSeriesGrammar word = 1 := by decide
  have card := (cykCount_spec shortSeriesGrammar_normal first.yield).symm.trans (all first.yield small)
  have unique := (Nat.card_eq_one_iff_unique.mp card).1
  exact congrArg Subtype.val (unique.elim ⟨first,rfl⟩ ⟨second,equal.symm⟩)

/-- Math Workspace anchor: h-253dd6263dfe94e1 (short_series_counts_distinct_words). -/
theorem short_series_counts_distinct_words :
    cnfParseSeries shortSeriesGrammar false =
      PowerSeries.mk (fun n => (shortSeriesWords.filter (fun word => word.length = n)).card) := by
  rw [short_series_exact_polynomials.2]
  apply PowerSeries.ext
  intro n
  simp only [map_add,coeff_one,coeff_X,coeff_C_mul,coeff_X_pow,coeff_mk]
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have small : ∀ word ∈ shortSeriesWords, List.length word ≤ 2 := by decide
        have filterEmpty : shortSeriesWords.filter (fun word => word.length = n+3) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro word member length
          have short := small word member
          omega
        simp [filterEmpty]

end MathLibrary.MathematicalComputerScience.ContextFree
