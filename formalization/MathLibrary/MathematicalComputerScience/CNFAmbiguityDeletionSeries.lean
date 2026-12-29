import MathLibrary.MathematicalComputerScience.CNFAmbiguityGrammar
import Mathlib.Tactic.Ring

/-! Root equations and exact differing counts for the two versions of the exercise grammar. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PowerSeries
local notation "F" => fun extra label => cnfParseSeries (ambiguityGrammar extra) label

private theorem ambiguity_leaf_equation (extra : Bool) (a : Fin 8)
    (oneLetter : (lexicalChoices (ambiguityGrammar extra) a).card = 1)
    (noChildren : binaryChoices (ambiguityGrammar extra) a = ∅) :
    F extra a = X := by
  have empty : ∀ a, emptyRuleCount (ambiguityGrammar extra) a = 0 := by cases extra <;> decide
  have equation := cnf_parse_series_root_equations (ambiguity_grammar_normal extra) a
  rw [cnfRootSeries,empty a,oneLetter,noChildren] at equation
  simpa using equation

private theorem ambiguity_leaf_equations (extra : Bool) :
    F extra 2 = X ∧ F extra 3 = X ∧ F extra 4 = X ∧ F extra 5 = X ∧ F extra 6 = X := by
  refine ⟨ambiguity_leaf_equation extra 2 ?_ ?_,ambiguity_leaf_equation extra 3 ?_ ?_,
    ambiguity_leaf_equation extra 4 ?_ ?_,ambiguity_leaf_equation extra 5 ?_ ?_,
    ambiguity_leaf_equation extra 6 ?_ ?_⟩ <;> cases extra <;> decide

/-- Math Workspace anchor: h-e39c384b0e17b02f (ambiguity_a_series). -/
theorem ambiguity_a_series :
    F true 1 = 2 * X^2 ∧ F false 1 = X^2 := by
  obtain ⟨_,c,d,e,f⟩ := ambiguity_leaf_equations true
  obtain ⟨_,c',d',_,_⟩ := ambiguity_leaf_equations false
  have before := cnf_parse_series_root_equations (ambiguity_grammar_normal true) 1
  have after := cnf_parse_series_root_equations (ambiguity_grammar_normal false) 1
  rw [cnfRootSeries,(by decide : emptyRuleCount (ambiguityGrammar true) 1 = 0),
    (by decide : (lexicalChoices (ambiguityGrammar true) 1).card = 0),
    (by decide : binaryChoices (ambiguityGrammar true) 1 = {(3,4),(5,6)}),
    Finset.sum_insert (by decide),Finset.sum_singleton] at before
  rw [cnfRootSeries,(by decide : emptyRuleCount (ambiguityGrammar false) 1 = 0),
    (by decide : (lexicalChoices (ambiguityGrammar false) 1).card = 0),
    (by decide : binaryChoices (ambiguityGrammar false) 1 = {(3,4)}),
    Finset.sum_singleton] at after
  change F true 1 = C 0 + C 0 * X + (F true 3 * F true 4 + F true 5 * F true 6) at before
  change F false 1 = C 0 + C 0 * X + F false 3 * F false 4 at after
  rw [c,d,e,f] at before
  rw [c',d'] at after
  constructor
  · rw [before]
    simp only [map_zero,zero_mul,zero_add]
    ring
  · rw [after,pow_two]
    simp

/-- Math Workspace anchor: h-e39c384b0e17b02f (ambiguity_start_series). -/
theorem ambiguity_start_series :
    F true 0 = X + 2 * X^3 ∧ F false 0 = X + X^3 := by
  have startEq (extra : Bool) : F extra 0 = X + F extra 1 * X := by
    have empty : emptyRuleCount (ambiguityGrammar extra) 0 = 0 := by cases extra <;> decide
    have oneLetter : (lexicalChoices (ambiguityGrammar extra) 0).card = 1 := by cases extra <;> decide
    have branch : binaryChoices (ambiguityGrammar extra) 0 = {(1,2)} := by cases extra <;> decide
    have root := cnf_parse_series_root_equations (ambiguity_grammar_normal extra) 0
    rw [cnfRootSeries,empty,oneLetter,branch,Finset.sum_singleton] at root
    change F extra 0 = C 0 + C 1 * X + F extra 1 * F extra 2 at root
    rw [(ambiguity_leaf_equations extra).1] at root
    simpa using root
  rw [startEq true,startEq false,ambiguity_a_series.1,ambiguity_a_series.2]
  constructor <;> ring

/-- Math Workspace anchor: h-e39c384b0e17b02f (ambiguity_series_changes). -/
theorem ambiguity_series_changes : F true 0 ≠ F false 0 := by
  intro equal
  have coefficient := congrArg (coeff 3) equal
  rw [ambiguity_start_series.1,ambiguity_start_series.2] at coefficient
  rw [show (2 : PowerSeries ℕ) = C 2 by simp] at coefficient
  simp only [map_add,coeff_X,coeff_C_mul,coeff_X_pow_self] at coefficient
  norm_num at coefficient

private theorem ambiguity_word_count_by_degree (extra : Bool) (word : List (Fin 5))
    (uniqueWord : ∀ v ∈ (ambiguityGrammar extra).language, v.length = word.length → v = word) :
    parseCount (ambiguityGrammar extra) 0 word = degreeParseCount (ambiguityGrammar extra) 0 word.length := by
  unfold parseCount degreeParseCount
  refine Nat.card_congr
    { toFun := fun tree => ⟨tree.val,congrArg List.length tree.property⟩
      invFun := fun tree => ⟨tree.val,uniqueWord tree.val.yield
        ((language_iff_parse_tree _).mpr ⟨tree.val,rfl⟩) tree.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Math Workspace anchor: h-e39c384b0e17b02f (ambiguity_abd_counts). -/
theorem ambiguity_abd_counts :
    parseCount (ambiguityGrammar true) 0 [0,1,3] = 2 ∧
      parseCount (ambiguityGrammar false) 0 [0,1,3] = 1 := by
  have onlyABD (extra : Bool) : ∀ v ∈ (ambiguityGrammar extra).language,
      v.length = ([0,1,3] : List (Fin 5)).length → v = [0,1,3] := by
    intro w within size
    rw [ambiguity_start_language] at within
    change w = [2] ∨ w = [0,1,3] at within
    rcases within with rfl | exactWord
    · simp at size
    · exact exactWord
  rw [ambiguity_word_count_by_degree true _ (onlyABD true),ambiguity_word_count_by_degree false _ (onlyABD false)]
  change degreeParseCount (ambiguityGrammar true) 0 3 = 2 ∧ degreeParseCount (ambiguityGrammar false) 0 3 = 1
  have before : cnfParseSeries (ambiguityGrammar true) 0 = X + 2 * X^3 := ambiguity_start_series.1
  have after : cnfParseSeries (ambiguityGrammar false) 0 = X + X^3 := ambiguity_start_series.2
  rw [← coeff_cnfParseSeries,← coeff_cnfParseSeries,before,after,show (2 : PowerSeries ℕ) = C 2 by simp]
  simp only [map_add,coeff_X,coeff_C_mul,coeff_X_pow_self]
  norm_num

/-- Math Workspace anchor: h-e39c384b0e17b02f (ambiguity_c_counts). -/
theorem ambiguity_c_counts (extra : Bool) : parseCount (ambiguityGrammar extra) 0 [2] = 1 := by
  rw [cnf_parse_count_singleton (ambiguity_grammar_normal extra)]
  cases extra <;> decide

end MathLibrary.MathematicalComputerScience.ContextFree
