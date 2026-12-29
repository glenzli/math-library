import MathLibrary.MathematicalComputerScience.ExpressionLexicalScan

/-! Splitting a well-formed expression at its last exposed operator. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

def HasOuterExpressionOperator (token : ExpressionToken) (word : List ExpressionToken) : Prop :=
  ExpressionOperator token ∧ ∃ left right, word = left ++ token :: right ∧ WellFormedExpression left

theorem outer_operator_in_prefix {token : ExpressionToken} {word : List ExpressionToken}
    (outer : HasOuterExpressionOperator token word) (tail : List ExpressionToken) :
    HasOuterExpressionOperator token (word ++ tail) := by
  obtain ⟨op,left,right,rfl,valid⟩ := outer
  exact ⟨op,left,right ++ tail,by simp [List.append_assoc],valid⟩

theorem outer_operator_in_right {token connecting : ExpressionToken} {left right : List ExpressionToken}
    (leftOk : WellFormedExpression left) (connection : ExpressionOperator connecting)
    (outer : HasOuterExpressionOperator token right) :
    HasOuterExpressionOperator token (left ++ connecting :: right) := by
  obtain ⟨op,pre,suffix,rfl,good⟩ := outer
  exact ⟨op,left ++ connecting :: pre,suffix,by simp [List.append_assoc],
    expression_wellformed_join leftOk good connection⟩

theorem atom_has_no_outer_operator {token : ExpressionToken} :
    ¬ HasOuterExpressionOperator token [atom] := by
  rintro ⟨op,left,right,eq,valid⟩
  cases left with
  | nil =>
    have headEq : atom = token := (List.cons.inj eq).1
    subst token
    rcases op with bad | bad <;> cases bad
  | cons head rest =>
    have length := congrArg List.length eq
    simp at length

theorem wrapped_expression_has_no_outer_operator {token : ExpressionToken} {inside : List ExpressionToken}
    (insideOk : WellFormedExpression inside) :
    ¬ HasOuterExpressionOperator token (openParen :: (inside ++ [closeParen])) := by
  rintro ⟨op,part,suffix,eq,partOk⟩
  cases part with
  | nil =>
    have headEq : openParen = token := (List.cons.inj eq).1
    subst token
    rcases op with bad | bad <;> cases bad
  | cons head pre =>
    obtain ⟨rfl,insideEq⟩ := List.cons.inj eq
    change inside ++ [closeParen] = pre ++ token :: suffix at insideEq
    have lengths := congrArg List.length insideEq
    simp only [List.length_append,List.length_cons,List.length_nil] at lengths
    have bound : pre.length ≤ inside.length := by omega
    have sameHead := congrArg (List.take pre.length) insideEq
    rw [List.take_append_of_le_length bound,List.take_left] at sameHead
    have split : inside = pre ++ inside.drop pre.length :=
      (List.take_append_drop pre.length inside).symm.trans (congrArg (· ++ inside.drop pre.length) sameHead)
    have whole : expressionScan (pre ++ inside.drop pre.length) (0,true) = some (0,false) := split ▸ insideOk
    rw [expression_scan_append] at whole
    cases scanned : expressionScan pre (0,true) with
    | none => simp [scanned] at whole
    | some state =>
      have raised := expression_scan_raises scanned 1
      change expressionScan pre (1,true) = some (state.1+1,state.2) at raised
      have part : expressionScan pre (1,true) = some (0,false) := partOk
      have impossible : state.1+1 = 0 := congrArg Prod.fst (Option.some.inj (raised.symm.trans part))
      omega

theorem last_outer_expression_operator {token : ExpressionToken} {word : List ExpressionToken}
    (valid : WellFormedExpression word) (outer : HasOuterExpressionOperator token word) :
    ∃ left right, word = left ++ token :: right ∧ WellFormedExpression left ∧
      WellFormedExpression right ∧ ¬ HasOuterExpressionOperator token right := by
  classical
  have byLength (size : ℕ) : ∀ word : List ExpressionToken, word.length ≤ size → WellFormedExpression word →
      HasOuterExpressionOperator token word →
      ∃ left right, word = left ++ token :: right ∧ WellFormedExpression left ∧
        WellFormedExpression right ∧ ¬ HasOuterExpressionOperator token right := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro word bound valid found
      obtain ⟨op,left,right,rfl,leftOk⟩ := found
      have rightOk := expression_wellformed_split_right valid leftOk op
      by_cases later : HasOuterExpressionOperator token right
      · have short : right.length < size := by simp only [List.length_append,List.length_cons] at bound; omega
        obtain ⟨pre,suffix,rfl,preOk,suffixOk,last⟩ := smaller right.length short right le_rfl rightOk later
        exact ⟨left ++ token :: pre,suffix,by simp [List.append_assoc],
          expression_wellformed_join leftOk preOk op,suffixOk,last⟩
      · exact ⟨left,right,rfl,leftOk,rightOk,later⟩
  exact byLength word.length word le_rfl valid outer

private theorem compare_expression_cuts {token connector : ExpressionToken}
    {left right other suffix : List ExpressionToken}
    (same : left ++ token :: right = other ++ connector :: suffix)
    (later : left.length < other.length) :
    ∃ middle, other = left ++ token :: middle ∧ right = middle ++ connector :: suffix := by
  let leading := left ++ [token]
  have short : leading.length ≤ other.length := by simp only [leading,List.length_append,List.length_singleton]; omega
  have leadingEq : leading ++ right = other ++ connector :: suffix := by
    simpa only [leading,List.append_assoc,List.singleton_append] using same
  have front := congrArg (List.take leading.length) leadingEq
  rw [List.take_left,List.take_append_of_le_length short] at front
  let middle := other.drop leading.length
  have split : other = leading ++ middle :=
    (List.take_append_drop leading.length other).symm.trans (congrArg (· ++ middle) front.symm)
  have tailEq : right = middle ++ connector :: suffix := by
    apply List.append_cancel_left (as := leading)
    simpa only [split,List.append_assoc] using leadingEq
  exact ⟨middle,by simpa only [leading,List.append_assoc,List.singleton_append] using split,tailEq⟩

private theorem later_operator_is_in_right {token : ExpressionToken} {left right other suffix : List ExpressionToken}
    (op : ExpressionOperator token) (leftOk : WellFormedExpression left) (otherOk : WellFormedExpression other)
    (same : left ++ token :: right = other ++ token :: suffix)
    (later : left.length < other.length) : HasOuterExpressionOperator token right := by
  obtain ⟨middle,split,tailEq⟩ := compare_expression_cuts same later
  rw [split] at otherOk
  exact ⟨op,middle,suffix,tailEq,expression_wellformed_split_right otherOk leftOk op⟩

theorem outer_operator_join_cases {token connecting : ExpressionToken} {left right : List ExpressionToken}
    (leftOk : WellFormedExpression left) (connection : ExpressionOperator connecting)
    (exposed : HasOuterExpressionOperator token (left ++ connecting :: right)) :
    HasOuterExpressionOperator token left ∨ token = connecting ∨ HasOuterExpressionOperator token right := by
  obtain ⟨op,before,after,same,beforeOk⟩ := exposed
  rcases lt_trichotomy before.length left.length with earlier | sameLength | later
  · obtain ⟨middle,leftEq,_⟩ := compare_expression_cuts same.symm earlier
    exact Or.inl ⟨op,before,middle,leftEq,beforeOk⟩
  · have headEq := congrArg (List.take before.length) same
    rw [List.take_left,sameLength,List.take_left] at headEq
    rw [headEq] at same
    exact Or.inr (Or.inl (List.cons.inj (List.append_cancel_left same)).1.symm)
  · obtain ⟨middle,beforeEq,afterEq⟩ := compare_expression_cuts same later
    rw [beforeEq] at beforeOk
    exact Or.inr (Or.inr ⟨op,middle,after,afterEq,expression_wellformed_split_right beforeOk leftOk connection⟩)

/-- Math Workspace anchor: h-8a7b42018cbe44ff (last_outer_expression_split_unique). -/
theorem last_outer_expression_split_unique {token : ExpressionToken} {left right other suffix : List ExpressionToken}
    (op : ExpressionOperator token) (leftOk : WellFormedExpression left) (otherOk : WellFormedExpression other)
    (rightFree : ¬ HasOuterExpressionOperator token right)
    (suffixFree : ¬ HasOuterExpressionOperator token suffix)
    (same : left ++ token :: right = other ++ token :: suffix) :
    left = other ∧ right = suffix := by
  have sameLength : left.length = other.length := by
    have notLater : ¬ left.length < other.length := fun later =>
      rightFree (later_operator_is_in_right op leftOk otherOk same later)
    have notEarlier : ¬ other.length < left.length := fun earlier =>
      suffixFree (later_operator_is_in_right op otherOk leftOk same.symm earlier)
    omega
  have takeEqual := congrArg (List.take left.length) same
  rw [List.take_left,sameLength,List.take_left] at takeEqual
  refine ⟨takeEqual,?_⟩
  rw [takeEqual] at same
  exact (List.cons.inj (List.append_cancel_left same)).2

end MathLibrary.MathematicalComputerScience.ContextFree
