import MathLibrary.UniversalAlgebra.SemanticFreeQuotient

namespace MathLibrary.UniversalAlgebra.IntegerTermEvaluation

open FirstOrder SemanticFreeQuotient
attribute [local instance] termAlgebraStructure

/-- Math Workspace anchor: h-e70c15485adc608b EvaluationSymbol. -/
inductive EvaluationSymbol : ℕ → Type
  | e : EvaluationSymbol 0
  | s : EvaluationSymbol 1
  | star : EvaluationSymbol 2

/-- Math Workspace anchor: h-e70c15485adc608b evaluationLanguage. -/
def evaluationLanguage : Language where
  Functions := EvaluationSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_language_algebraic. -/
theorem evaluation_language_algebraic : evaluationLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-e70c15485adc608b integerStructure. -/
@[reducible] def integerStructure : evaluationLanguage.Structure ℤ where
  funMap f := match f with
    | .e => fun _ => 0
    | .s => fun q => q 0 + 1
    | .star => fun q => q 0 - q 1
  RelMap r := Empty.elim r

attribute [local instance] integerStructure
local notation "T" => evaluationLanguage.Term Bool

/-- Math Workspace anchor: h-e70c15485adc608b eTerm. -/
def eTerm : T := .func EvaluationSymbol.e Fin.elim0

/-- Math Workspace anchor: h-e70c15485adc608b sTerm. -/
def sTerm (t : T) : T := .func EvaluationSymbol.s ![t]

/-- Math Workspace anchor: h-e70c15485adc608b starTerm. -/
def starTerm (t r : T) : T := .func EvaluationSymbol.star ![t,r]

/-- Math Workspace anchor: h-e70c15485adc608b xTerm. -/
def xTerm : T := .var false

/-- Math Workspace anchor: h-e70c15485adc608b yTerm. -/
def yTerm : T := .var true

/-- Math Workspace anchor: h-e70c15485adc608b assignment. -/
def assignment : Bool → ℤ
  | false => -1
  | true => 2

/-- Math Workspace anchor: h-e70c15485adc608b evaluation. -/
def evaluation : T →[evaluationLanguage] ℤ := termEvaluationHom assignment

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_x. -/
theorem evaluation_x : evaluation xTerm = -1 := rfl

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_y. -/
theorem evaluation_y : evaluation yTerm = 2 := rfl

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_e. -/
theorem evaluation_e : evaluation eTerm = 0 := rfl

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_s. -/
theorem evaluation_s (t : T) : evaluation (sTerm t) = evaluation t + 1 := rfl

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_star. -/
theorem evaluation_star (t r : T) :
    evaluation (starTerm t r) = evaluation t - evaluation r := rfl

/-- Math Workspace anchor: h-e70c15485adc608b requested_term_evaluation. -/
theorem requested_term_evaluation :
    evaluation (starTerm (sTerm (starTerm xTerm eTerm)) yTerm) = -2 := by
  rw [evaluation_star,evaluation_s,evaluation_star,evaluation_x,evaluation_e,evaluation_y]
  decide

/-- Math Workspace anchor: h-e70c15485adc608b e_ne_s_x. -/
theorem e_ne_s_x : eTerm ≠ sTerm xTerm := by
  intro h
  have he : false ∉ eTerm.varFinset := by
    simp [eTerm, Language.Term.varFinset]
  have hs : false ∈ (sTerm xTerm).varFinset := by
    simp [sTerm,xTerm,Language.Term.varFinset]
  exact he (h.symm ▸ hs)

/-- Math Workspace anchor: h-e70c15485adc608b e_and_s_x_eval_equal. -/
theorem e_and_s_x_eval_equal : evaluation eTerm = evaluation (sTerm xTerm) := by
  rw [evaluation_e,evaluation_s,evaluation_x]
  decide

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_not_injective. -/
theorem evaluation_not_injective : ¬ Function.Injective evaluation :=
  fun h => e_ne_s_x (h e_and_s_x_eval_equal)

/-- Math Workspace anchor: h-e70c15485adc608b successorTerm. -/
def successorTerm : ℕ → T
  | 0 => eTerm
  | n+1 => sTerm (successorTerm n)

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_successors. -/
theorem evaluation_successors (n : ℕ) :
    evaluation (successorTerm n) = (n : ℤ) := by
  induction n with
  | zero => exact evaluation_e
  | succ n ih =>
    rw [successorTerm,evaluation_s,ih]
    simp

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_negative_successors. -/
theorem evaluation_negative_successors (n : ℕ) :
    evaluation (starTerm eTerm (successorTerm n)) = -(n : ℤ) := by
  rw [evaluation_star,evaluation_e,evaluation_successors]
  exact zero_sub _

/-- Math Workspace anchor: h-e70c15485adc608b evaluation_surjective. -/
theorem evaluation_surjective : Function.Surjective evaluation := by
  intro z
  cases z with
  | ofNat n => exact ⟨successorTerm n, evaluation_successors n⟩
  | negSucc n => exact ⟨starTerm eTerm (successorTerm (n+1)), by
      rw [evaluation_negative_successors]
      rfl⟩

end MathLibrary.UniversalAlgebra.IntegerTermEvaluation
