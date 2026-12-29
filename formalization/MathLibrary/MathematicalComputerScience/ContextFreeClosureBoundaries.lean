import MathLibrary.MathematicalComputerScience.ContextFreeTaggedUnion
import MathLibrary.MathematicalComputerScience.ContextFreeTwoChainGrammars

/-! Finite-grammar union and the exact intersection and complement counterexample. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u

def HasFiniteGrammar {T : Type u} (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, Finite g.NT ∧ g.language = L

/-- Math Workspace anchor: h-ad366d4378cb7e02 (finite_grammar_union). -/
theorem finite_grammar_union {T : Type u} {L R : Language T}
    (left : HasFiniteGrammar L) (right : HasFiniteGrammar R) : HasFiniteGrammar (L ⊔ R) := by
  classical
  obtain ⟨g,leftFinite,rfl⟩ := left
  obtain ⟨h,rightFinite,rfl⟩ := right
  letI : Finite g.NT := leftFinite
  letI : Finite h.NT := rightFinite
  exact ⟨unionGrammar g h,union_grammar_finite,union_grammar_language⟩

/-- Math Workspace anchor: h-371bf69e4d3227ed (finite_grammar_intersection_counterexample). -/
theorem finite_grammar_intersection_counterexample :
    HasFiniteGrammar matchedFirstTwoLanguage ∧ HasFiniteGrammar matchedLastTwoLanguage ∧
      ¬ HasFiniteGrammar (matchedFirstTwoLanguage ⊓ matchedLastTwoLanguage) := by
  refine ⟨⟨matchedFirstTwoGrammar,inferInstance,matched_first_two_exact⟩,
    ⟨matchedLastTwoGrammar,inferInstance,matched_last_two_exact⟩,?_⟩
  rintro ⟨g,finite,language⟩
  letI : Finite g.NT := finite
  exact equal_triple_blocks_not_generated g (language.trans matched_two_intersection_exact)

/-- Math Workspace anchor: h-ad366d4378cb7e02 (finite_grammars_not_closed_under_complement). -/
theorem finite_grammars_not_closed_under_complement :
    ¬ ∀ L : Language (Fin 3), HasFiniteGrammar L → HasFiniteGrammar Lᶜ := by
  classical
  intro closed
  obtain ⟨left,right,missing⟩ := finite_grammar_intersection_counterexample
  have outsideUnion := finite_grammar_union (closed _ left) (closed _ right)
  have doubleOutside := closed _ outsideUnion
  have deMorgan : ((matchedFirstTwoLanguageᶜ ⊔ matchedLastTwoLanguageᶜ)ᶜ : Language (Fin 3)) =
      matchedFirstTwoLanguage ⊓ matchedLastTwoLanguage := by
    ext word
    change ¬ (¬ word ∈ matchedFirstTwoLanguage ∨ ¬ word ∈ matchedLastTwoLanguage) ↔
      word ∈ matchedFirstTwoLanguage ∧ word ∈ matchedLastTwoLanguage
    tauto
  exact missing (deMorgan ▸ doubleOutside)

end MathLibrary.MathematicalComputerScience.ContextFree
