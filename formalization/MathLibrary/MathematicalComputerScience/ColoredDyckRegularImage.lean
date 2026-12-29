import MathLibrary.MathematicalComputerScience.ColoredDyckFirstReturns
import MathLibrary.MathematicalComputerScience.ContextFreeDFAIntersection
import MathLibrary.MathematicalComputerScience.ContextFreeHomomorphism

/-! The context-free inverse implication of the Dyck representation theorem. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {A : Type} {B : Type u}

def coloredBracketSumEquivalence (A : Type) : ColoredBracket A ≃ A ⊕ A where
  toFun
    | .opening a => .inl a
    | .closing a => .inr a
  invFun
    | .inl a => .opening a
    | .inr a => .closing a
  left_inv bracket := by cases bracket <;> rfl
  right_inv tagged := by cases tagged <;> rfl

def coloredDyckLanguage (A : Type) [DecidableEq A] : Language (ColoredBracket A) :=
  {word | readColored word [] = some []}

/-- Math Workspace anchor: h-46c65be1bf18f758 (dyck_regular_homomorphic_image). -/
theorem dyck_regular_homomorphic_image [Fintype A] [DecidableEq A]
    (letterImage : ColoredBracket A → List B) {R : Language (ColoredBracket A)} (regular : R.IsRegular) :
    ∃ grammar : ContextFreeGrammar B, Finite grammar.NT ∧
      (grammar.language : Set (List B)) =
        (fun word => word.flatMap letterImage) '' ((coloredDyckLanguage A ⊓ R : Language (ColoredBracket A)) :
          Set (List (ColoredBracket A))) := by
  classical
  letI : Finite (ColoredBracket A) := Finite.of_injective (coloredBracketSumEquivalence A)
    (coloredBracketSumEquivalence A).injective
  letI : Finite (coloredBracketGrammar A).NT := inferInstanceAs (Finite Unit)
  obtain ⟨product,finite,language⟩ := finite_grammar_intersection_regular (coloredBracketGrammar A) regular
  letI : Finite product.NT := finite
  have exactGrammar : (coloredBracketGrammar A).language = coloredDyckLanguage A := by
    ext word
    exact colored_grammar_language word
  refine ⟨homomorphicGrammar product letterImage,finite,?_⟩
  rw [homomorphic_language,language,exactGrammar]

end MathLibrary.MathematicalComputerScience.ContextFree
