import MathLibrary.MathematicalComputerScience.ContextFreeExpressionAmbiguity

/-! Scanning expression tokens with bracket depth and the expected kind of next token. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

abbrev ExpressionScanState := ℕ × Bool

def expressionScanStep : ExpressionScanState → ExpressionToken → Option ExpressionScanState
  | (depth,true), atom => some (depth,false)
  | (depth,true), openParen => some (depth+1,true)
  | (depth,false), plus => some (depth,true)
  | (depth,false), times => some (depth,true)
  | (depth+1,false), closeParen => some (depth,false)
  | _, _ => none

def expressionScan : List ExpressionToken → ExpressionScanState → Option ExpressionScanState
  | [], state => some state
  | first :: rest, state => (expressionScanStep state first).bind (expressionScan rest)

def WellFormedExpression (word : List ExpressionToken) : Prop :=
  expressionScan word (0,true) = some (0,false)

def ExpressionOperator (token : ExpressionToken) : Prop := token = plus ∨ token = times

theorem expression_scan_append (left right : List ExpressionToken) (initial : ExpressionScanState) :
    expressionScan (left ++ right) initial = (expressionScan left initial).bind (expressionScan right) := by
  induction left generalizing initial with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.cons_append,expressionScan]
    cases step : expressionScanStep initial head with
    | none => rfl
    | some next => exact ih next

private def raisedExpressionScanState (base : ℕ) (state : ExpressionScanState) : ExpressionScanState :=
  (state.1 + base,state.2)

private theorem expression_step_raises {source finish : ExpressionScanState} {token : ExpressionToken}
    (move : expressionScanStep source token = some finish) (base : ℕ) :
    expressionScanStep (raisedExpressionScanState base source) token =
      some (raisedExpressionScanState base finish) := by
  obtain ⟨n,expects⟩ := source
  cases token with
  | atom =>
    cases expects
    · contradiction
    · obtain rfl : (n,false) = finish := Option.some.inj move
      rfl
  | plus =>
    cases expects
    · obtain rfl : (n,true) = finish := Option.some.inj move
      rfl
    · contradiction
  | times =>
    cases expects
    · obtain rfl : (n,true) = finish := Option.some.inj move
      rfl
    · contradiction
  | openParen =>
    cases expects
    · contradiction
    · obtain rfl : (n+1,true) = finish := Option.some.inj move
      change some (n+base+1,true) = some (n+1+base,true)
      have same : n+base+1 = n+1+base := by omega
      rw [same]
  | closeParen =>
    cases expects
    · cases n with
      | zero => contradiction
      | succ d =>
        obtain rfl : (d,false) = finish := Option.some.inj move
        change expressionScanStep (d.succ+base,false) closeParen = some (d+base,false)
        rw [Nat.succ_add]
        rfl
    · contradiction

theorem expression_scan_raises {word : List ExpressionToken} {source finish : ExpressionScanState}
    (success : expressionScan word source = some finish) (base : ℕ) :
    expressionScan word (source.1 + base,source.2) = some (finish.1 + base,finish.2) := by
  induction word generalizing source with
  | nil =>
    have same : source = finish := Option.some.inj success
    subst source
    rfl
  | cons token tail ih =>
    cases intermediate : expressionScanStep source token with
    | none => simp [expressionScan,intermediate] at success
    | some next =>
      have step := expression_step_raises intermediate base
      change expressionScanStep (source.1+base,source.2) token = some (next.1+base,next.2) at step
      simpa only [expressionScan,step,Option.bind_some] using
        ih (by simpa only [expressionScan,intermediate,Option.bind_some] using success)

theorem expression_wellformed_atom : WellFormedExpression [atom] := rfl

theorem expression_wellformed_join {left right : List ExpressionToken} {token : ExpressionToken}
    (leftOk : WellFormedExpression left) (rightOk : WellFormedExpression right) (op : ExpressionOperator token) :
    WellFormedExpression (left ++ token :: right) := by
  unfold WellFormedExpression at *
  rw [expression_scan_append,leftOk]
  rcases op with rfl | rfl <;> exact rightOk

theorem expression_wellformed_wrap {inside : List ExpressionToken} (valid : WellFormedExpression inside) :
    WellFormedExpression (openParen :: (inside ++ [closeParen])) := by
  have lifted := expression_scan_raises valid 1
  change expressionScan (inside ++ [closeParen]) (1,true) = some (0,false)
  rw [expression_scan_append,lifted]
  rfl

theorem expression_wellformed_split_right {left right : List ExpressionToken} {token : ExpressionToken}
    (whole : WellFormedExpression (left ++ token :: right))
    (leftOk : WellFormedExpression left) (op : ExpressionOperator token) : WellFormedExpression right := by
  unfold WellFormedExpression at *
  rw [expression_scan_append,leftOk] at whole
  rcases op with rfl | rfl <;> exact whole

end MathLibrary.MathematicalComputerScience.ContextFree
