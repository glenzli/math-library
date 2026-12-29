import MathLibrary.MathematicalComputerScience.ExpressionTopLevelOperators

/-! The first return from an opening parenthesis is the end of a factor. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

private theorem expression_step_before_bottom {token : ExpressionToken} {depth : ℕ} {expects : Bool}
    {next : ExpressionScanState} (step : expressionScanStep (depth+1,expects) token = some next) :
    (depth = 0 ∧ expects = false ∧ token = closeParen ∧ next = (0,false)) ∨
      (∃ depth' expects', next = (depth'+1,expects') ∧
        expressionScanStep (depth,expects) token = some (depth',expects')) := by
  cases expects <;> cases token <;> cases depth <;>
    simp only [expressionScanStep,Option.some.injEq,reduceCtorEq] at step <;> subst next <;>
      first
      | exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
      | exact Or.inr ⟨_,_,rfl,rfl⟩

theorem expression_first_bottom_return (word : List ExpressionToken) (depth : ℕ) (expects : Bool)
    (success : expressionScan word (depth+1,expects) = some (0,false)) :
    ∃ inside tail, word = inside ++ closeParen :: tail ∧
      expressionScan inside (depth,expects) = some (0,false) ∧
      expressionScan tail (0,false) = some (0,false) := by
  induction word generalizing depth expects with
  | nil =>
    have impossible : depth+1 = 0 := congrArg Prod.fst (Option.some.inj success)
    omega
  | cons token rest ih =>
    cases advance : expressionScanStep (depth+1,expects) token with
    | none => simp [expressionScan,advance] at success
    | some next =>
      have remaining : expressionScan rest next = some (0,false) := by
        simpa only [expressionScan,advance,Option.bind_some] using success
      rcases expression_step_before_bottom advance with
        ⟨rfl,rfl,rfl,rfl⟩ | ⟨depth',expects',rfl,lower⟩
      · exact ⟨[],rest,rfl,rfl,remaining⟩
      · obtain ⟨inside,tail,split,scanned,tailRead⟩ := ih depth' expects' remaining
        refine ⟨token :: inside,tail,by rw [split,List.cons_append],?_,tailRead⟩
        simpa only [expressionScan,lower,Option.bind_some] using scanned

private theorem expression_after_complete_factor {before after : List ExpressionToken}
    (good : WellFormedExpression (before ++ after)) (first : WellFormedExpression before)
    (noPlus : ¬ HasOuterExpressionOperator plus (before ++ after))
    (noTimes : ¬ HasOuterExpressionOperator times (before ++ after)) : after = [] := by
  cases after with
  | nil => rfl
  | cons token rest =>
    unfold WellFormedExpression at good
    rw [expression_scan_append,first] at good
    change expressionScan (token :: rest) (0,false) = some (0,false) at good
    cases token with
    | atom => contradiction
    | plus => exact (noPlus ⟨Or.inl rfl,before,rest,rfl,first⟩).elim
    | times => exact (noTimes ⟨Or.inr rfl,before,rest,rfl,first⟩).elim
    | openParen => contradiction
    | closeParen => contradiction

/-- Math Workspace anchor: h-8a7b42018cbe44ff (expression_factor_alternatives). -/
theorem expression_factor_alternatives {word : List ExpressionToken} (valid : WellFormedExpression word)
    (noPlus : ¬ HasOuterExpressionOperator plus word) (noTimes : ¬ HasOuterExpressionOperator times word) :
    word = [atom] ∨ ∃ inside, word = openParen :: (inside ++ [closeParen]) ∧ WellFormedExpression inside := by
  cases word with
  | nil =>
    change some (0,true) = some (0,false) at valid
    cases valid
  | cons first rest =>
    cases first with
    | atom =>
      have remaining : rest = [] :=
        expression_after_complete_factor (before := [atom]) valid expression_wellformed_atom noPlus noTimes
      exact Or.inl (by rw [remaining])
    | plus => contradiction
    | times => contradiction
    | closeParen => contradiction
    | openParen =>
      have enters : expressionScan rest (1,true) = some (0,false) := valid
      obtain ⟨inside,tail,returns,innerOk,_⟩ := expression_first_bottom_return rest 0 true enters
      have split : openParen :: rest = (openParen :: (inside ++ [closeParen])) ++ tail := by
        rw [returns]
        simp [List.append_assoc]
      rw [split] at valid noPlus noTimes
      have remaining : tail = [] := expression_after_complete_factor valid (expression_wellformed_wrap innerOk)
        noPlus noTimes
      exact Or.inr ⟨inside,by rw [split,remaining,List.append_nil],innerOk⟩

end MathLibrary.MathematicalComputerScience.ContextFree
