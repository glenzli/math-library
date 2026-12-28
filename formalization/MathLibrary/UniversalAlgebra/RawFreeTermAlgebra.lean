import MathLibrary.UniversalAlgebra.SyntacticFreeQuotient
import MathLibrary.UniversalAlgebra.BoolJoinIdentities

namespace MathLibrary.UniversalAlgebra.RawFreeTermAlgebra

open FirstOrder SemanticFreeQuotient SyntacticFreeQuotient BoolJoinIdentities
attribute [local instance] termAlgebraStructure
universe u v x a

section RawFree

variable {L : Language.{u,v}} {X : Type x} {A : Type a} [L.Structure A]

/-- Math Workspace anchor: h-1167b121c8dce17d raw_term_evaluation_recursive. -/
theorem raw_term_evaluation_recursive (q : X → A) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term X) :
    termEvaluationHom q (.func f ts) =
      Language.Structure.funMap f (fun i => termEvaluationHom q (ts i)) := rfl

/-- Math Workspace anchor: h-1167b121c8dce17d raw_term_evaluation_constant. -/
theorem raw_term_evaluation_constant (q : X → A) (c : L.Functions 0) :
    termEvaluationHom q (.func c Fin.elim0) = Language.Structure.funMap c Fin.elim0 := by
  rw [raw_term_evaluation_recursive]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Math Workspace anchor: h-1167b121c8dce17d raw_term_algebra_free. -/
theorem raw_term_algebra_free (h : Nonempty X ∨ Nonempty (L.Functions 0)) (q : X → A) :
    Nonempty (L.Term X) ∧
      ∃! f : L.Term X →[L] A, (fun j : X => f (.var j)) = q := by
  refine ⟨term_nonempty_of_variables_or_constant h,termEvaluationHom q,rfl,?_⟩
  intro f hf
  apply term_hom_eq_of_generators
  intro j
  exact congrFun hf j

end RawFree

section Interpretation

/-- Math Workspace anchor: h-cfaafa88006cb15c weightedIntegerStructure. -/
@[reducible] def weightedIntegerStructure : joinLanguage.Structure ℤ where
  funMap f := match f with
    | .zero => fun _ => 0
    | .join => fun q => 2*q 0+q 1
  RelMap r := Empty.elim r

attribute [local instance] weightedIntegerStructure

local notation "T" => joinLanguage.Term Bool

/-- Math Workspace anchor: h-cfaafa88006cb15c pTerm. -/
def pTerm : T := .var false

/-- Math Workspace anchor: h-cfaafa88006cb15c qTerm. -/
def qTerm : T := .var true

/-- Math Workspace anchor: h-cfaafa88006cb15c weightedAssignment. -/
def weightedAssignment : Bool → ℤ
  | false => 1
  | true => 2

/-- Math Workspace anchor: h-cfaafa88006cb15c weightedEvaluation. -/
def weightedEvaluation : T →[joinLanguage] ℤ :=
  termEvaluationHom weightedAssignment

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_evaluation_p. -/
theorem weighted_evaluation_p : weightedEvaluation pTerm = 1 := rfl

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_evaluation_q. -/
theorem weighted_evaluation_q : weightedEvaluation qTerm = 2 := rfl

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_evaluation_zero. -/
theorem weighted_evaluation_zero : weightedEvaluation zeroTerm = 0 := rfl

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_evaluation_join. -/
theorem weighted_evaluation_join (s t : T) :
    weightedEvaluation (joinTerm s t) =
      2*weightedEvaluation s + weightedEvaluation t := rfl

/-- Math Workspace anchor: h-cfaafa88006cb15c longTerm. -/
def longTerm : T := joinTerm (joinTerm (joinTerm pTerm zeroTerm) qTerm) pTerm

/-- Math Workspace anchor: h-cfaafa88006cb15c shortTerm. -/
def shortTerm : T := joinTerm qTerm pTerm

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_first_inner_value. -/
theorem weighted_first_inner_value : weightedEvaluation (joinTerm pTerm zeroTerm) = 2 := by
  rw [weighted_evaluation_join,weighted_evaluation_p,weighted_evaluation_zero]
  decide

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_second_inner_value. -/
theorem weighted_second_inner_value :
    weightedEvaluation (joinTerm (joinTerm pTerm zeroTerm) qTerm) = 6 := by
  rw [weighted_evaluation_join,weighted_first_inner_value,weighted_evaluation_q]
  decide

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_long_term_value. -/
theorem weighted_long_term_value : weightedEvaluation longTerm = 13 := by
  rw [longTerm,weighted_evaluation_join,weighted_second_inner_value,weighted_evaluation_p]
  decide

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_short_term_value. -/
theorem weighted_short_term_value : weightedEvaluation shortTerm = 5 := by
  rw [shortTerm,weighted_evaluation_join,weighted_evaluation_q,weighted_evaluation_p]
  decide

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_long_short_not_equal. -/
theorem weighted_long_short_not_equal : weightedEvaluation longTerm ≠ weightedEvaluation shortTerm := by
  rw [weighted_long_term_value,weighted_short_term_value]
  decide

/-- Math Workspace anchor: h-cfaafa88006cb15c weighted_integer_not_join_laws. -/
theorem weighted_integer_not_join_laws : ¬ JoinSemilatticeLaws ℤ := by
  intro h
  have hi := h.2.2.1 1
  change 2 * (1 : ℤ) + 1 = 1 at hi
  exact (by decide : 2 * (1 : ℤ) + 1 ≠ 1) hi

end Interpretation

end MathLibrary.UniversalAlgebra.RawFreeTermAlgebra
