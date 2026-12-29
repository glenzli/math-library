import MathLibrary.MathematicalComputerScience.CNFMatchedSeriesGrammar
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! The exact root equations and rational function for the matched-block series. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PowerSeries
local notation "F" => cnfParseSeries matchedSeriesGrammar

/-- Math Workspace anchor: h-a9cf961cc2896293 (matched_series_letter_equations). -/
theorem matched_series_letter_equations : F 3 = X ∧ F 4 = X := by
  have fromLeaf (label : Fin 5) (isLeaf : label = 3 ∨ label = 4) : F label = X := by
    have empty : emptyRuleCount matchedSeriesGrammar label = 0 := by rcases isLeaf with rfl | rfl <;> decide
    have lexical : (lexicalChoices matchedSeriesGrammar label).card = 1 := by rcases isLeaf with rfl | rfl <;> decide
    have binary : binaryChoices matchedSeriesGrammar label = ∅ := by rcases isLeaf with rfl | rfl <;> decide
    have root := cnf_parse_series_root_equations matched_series_grammar_normal label
    rw [cnfRootSeries,empty,lexical,binary] at root
    simpa using root
  exact ⟨fromLeaf 3 (Or.inl rfl),fromLeaf 4 (Or.inr rfl)⟩

/-- Math Workspace anchor: h-a9cf961cc2896293 (matched_series_tail_equation). -/
theorem matched_series_tail_equation : F 2 = F 1 * X := by
  have empty : emptyRuleCount matchedSeriesGrammar 2 = 0 := by decide
  have lexical : (lexicalChoices matchedSeriesGrammar 2).card = 0 := by decide
  have binary : binaryChoices matchedSeriesGrammar 2 = {(1,4)} := by decide
  have root := cnf_parse_series_root_equations matched_series_grammar_normal 2
  rw [cnfRootSeries,empty,lexical,binary,Finset.sum_singleton,matched_series_letter_equations.2] at root
  simpa using root

/-- Math Workspace anchor: h-a9cf961cc2896293 (matched_series_root_equation). -/
theorem matched_series_root_equation (start : Bool) : F (matchedRoot start) = X^2 + X^2 * F 1 := by
  have empty : emptyRuleCount matchedSeriesGrammar (matchedRoot start) = 0 := by cases start <;> decide
  have lexical : (lexicalChoices matchedSeriesGrammar (matchedRoot start)).card = 0 := by cases start <;> decide
  have binary : binaryChoices matchedSeriesGrammar (matchedRoot start) = {(3,4),(3,2)} := by cases start <;> decide
  have root := cnf_parse_series_root_equations matched_series_grammar_normal (matchedRoot start)
  rw [cnfRootSeries,empty,lexical,binary,Finset.sum_insert (by decide),Finset.sum_singleton] at root
  change F (matchedRoot start) = C 0 + C 0 * X + (F 3 * F 4 + F 3 * F 2) at root
  rw [matched_series_letter_equations.1,matched_series_letter_equations.2,matched_series_tail_equation] at root
  calc
    F (matchedRoot start) = X*X + X*(F 1 * X) := by simpa using root
    _ = X^2 + X^2 * F 1 := by ring

/-- Math Workspace anchor: h-a9cf961cc2896293 (matched_series_start_eq_core). -/
theorem matched_series_start_eq_core : F 0 = F 1 :=
  (matched_series_root_equation true).trans (matched_series_root_equation false).symm

/-- Math Workspace anchor: h-a9cf961cc2896293 (matched_series_positive_even). -/
theorem matched_series_positive_even (start : Bool) :
    F (matchedRoot start) =
      PowerSeries.mk (fun degree => if 0 < degree ∧ degree % 2 = 0 then 1 else 0) := by
  classical
  apply PowerSeries.ext
  intro degree
  rw [coeff_cnfParseSeries,coeff_mk,matchedRoot_degree_count]

-- In the unambiguous grammar, counting by degree is counting distinct words.
/-- Math Workspace anchor: h-a9cf961cc2896293 (matched_series_coeff_counts_words). -/
theorem matched_series_coeff_counts_words (degree : ℕ) :
    (coeff degree) (F 0) =
      Nat.card {word : List Bool // word ∈ matchedSeriesGrammar.language ∧ word.length = degree} := by
  rw [coeff_cnfParseSeries,degreeParseCount]
  let parseYield (tree : DegreeParses matchedSeriesGrammar 0 degree) :
      {word : List Bool // word ∈ matchedSeriesGrammar.language ∧ word.length = degree} :=
    ⟨tree.val.yield,(language_iff_parse_tree _).mpr ⟨tree.val,rfl⟩,tree.property⟩
  apply Nat.card_congr (Equiv.ofBijective parseYield ⟨?_,?_⟩)
  · intro first second same
    exact Subtype.ext (matched_series_grammar_unambiguous _ _ (congrArg Subtype.val same))
  · rintro ⟨word,inLanguage,length⟩
    obtain ⟨tree,yieldEq⟩ := (language_iff_parse_tree _).mp inLanguage
    exact ⟨⟨tree,by simpa only [yieldEq] using length⟩,Subtype.ext yieldEq⟩

/-- Math Workspace anchor: h-a9cf961cc2896293 (matched_series_rational_fraction). -/
theorem matched_series_rational_fraction :
    ∃ denominator : Units (PowerSeries ℚ), (denominator : PowerSeries ℚ) = 1 - X^2 ∧
      PowerSeries.map (Nat.castRingHom ℚ) (F 0) =
        X^2 * ((denominator⁻¹ : Units (PowerSeries ℚ)) : PowerSeries ℚ) := by
  have natEquation : F 0 = X^2 + X^2 * (F 0) := by
    rw [matched_series_start_eq_core]
    exact matched_series_root_equation false
  let series := PowerSeries.map (Nat.castRingHom ℚ) (F 0)
  have equation : series = X^2 + X^2 * series := by
    simpa only [series,map_add,map_pow,map_mul,map_X] using
      congrArg (PowerSeries.map (Nat.castRingHom ℚ)) natEquation
  have factor : series * (1-X^2) = X^2 := by
    calc
      series * (1-X^2) = series - X^2*series := by ring
      _ = X^2 := sub_eq_iff_eq_add.mpr equation
  have unit : IsUnit (1 - (X : PowerSeries ℚ)^2) := by
    rw [isUnit_iff_constantCoeff]
    simp
  obtain ⟨denom,description⟩ := unit
  refine ⟨denom,description,?_⟩
  change series = _
  calc
    series = series * (denom : PowerSeries ℚ) * ((denom⁻¹ : Units (PowerSeries ℚ)) : PowerSeries ℚ) := by
      simp [mul_assoc]
    _ = X^2 * ((denom⁻¹ : Units (PowerSeries ℚ)) : PowerSeries ℚ) := by rw [description,factor]

end MathLibrary.MathematicalComputerScience.ContextFree
