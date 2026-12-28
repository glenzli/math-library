import MathLibrary.UniversalAlgebra.SyntacticFreeQuotient
import MathLibrary.UniversalAlgebra.BoolJoinIdentities

namespace MathLibrary.UniversalAlgebra.OrdinaryTermSubstitution

open FirstOrder SemanticFreeQuotient SyntacticFreeQuotient BoolJoinIdentities
universe u v x y a
attribute [local instance] termAlgebraStructure

/-- Math Workspace anchor: h-04b0ce36feee1b62 composed_evaluation_hom. -/
theorem composed_evaluation_hom {L : Language.{u,v}} {X : Type x} {Y : Type y}
    {A : Type a} [L.Structure A] (s : X → L.Term Y) (q : Y → A) :
    termEvaluationHom (fun j => termEvaluationHom q (s j)) =
      (termEvaluationHom q).comp (termEvaluationHom s) := by
  apply term_hom_eq_of_generators
  intro j
  rfl

/-- Math Workspace anchor: h-04b0ce36feee1b62 composed_evaluation_on_actual_term. -/
theorem composed_evaluation_on_actual_term {L : Language.{u,v}} {X : Type x} {Y : Type y}
    {A : Type a} [L.Structure A] (s : X → L.Term Y) (q : Y → A) (t : L.Term X) :
    termEvaluationHom (fun j => termEvaluationHom q (s j)) t =
      termEvaluationHom q (t.subst s) := by
  rw [composed_evaluation_hom,term_subst_eq_evaluation_hom]
  rfl

/-- Math Workspace anchor: h-04b0ce36feee1b62 binary_term_subst. -/
theorem binary_term_subst {X : Type x} {Y : Type y} (s t : joinLanguage.Term X)
    (σ : X → joinLanguage.Term Y) :
    (joinTerm s t).subst σ = joinTerm (s.subst σ) (t.subst σ) := by
  unfold joinTerm
  change Language.Term.func JoinSymbol.join (fun j => (![s,t] j).subst σ) = _
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Math Workspace anchor: h-04b0ce36feee1b62 constant_term_subst. -/
theorem constant_term_subst {X : Type x} {Y : Type y} (σ : X → joinLanguage.Term Y) :
    (zeroTerm : joinLanguage.Term X).subst σ = zeroTerm := by
  unfold zeroTerm
  change Language.Term.func JoinSymbol.zero (fun j => (Fin.elim0 j : joinLanguage.Term X).subst σ) = _
  congr 1
  funext j
  exact Fin.elim0 j

local notation "T" => joinLanguage.Term Bool

/-- Math Workspace anchor: h-04b0ce36feee1b62 xTerm. -/
def xTerm : T := .var false
/-- Math Workspace anchor: h-04b0ce36feee1b62 yTerm. -/
def yTerm : T := .var true

/-- Math Workspace anchor: h-04b0ce36feee1b62 simultaneousMap. -/
def simultaneousMap : Bool → T
  | false => joinTerm yTerm zeroTerm
  | true => xTerm

/-- Math Workspace anchor: h-04b0ce36feee1b62 replaceOnlyX. -/
def replaceOnlyX : Bool → T
  | false => joinTerm yTerm zeroTerm
  | true => yTerm

/-- Math Workspace anchor: h-04b0ce36feee1b62 replaceOnlyY. -/
def replaceOnlyY : Bool → T
  | false => xTerm
  | true => xTerm

/-- Math Workspace anchor: h-04b0ce36feee1b62 simultaneous_replacement_result. -/
theorem simultaneous_replacement_result :
    termEvaluationHom simultaneousMap (joinTerm xTerm yTerm) =
      joinTerm (joinTerm yTerm zeroTerm) xTerm := by
  rw [← term_subst_eq_evaluation_hom,binary_term_subst]
  rfl

/-- Math Workspace anchor: h-04b0ce36feee1b62 first_separate_replacement_result. -/
theorem first_separate_replacement_result :
    termEvaluationHom replaceOnlyX (joinTerm xTerm yTerm) =
      joinTerm (joinTerm yTerm zeroTerm) yTerm := by
  rw [← term_subst_eq_evaluation_hom,binary_term_subst]
  rfl

/-- Math Workspace anchor: h-04b0ce36feee1b62 second_separate_replacement_result. -/
theorem second_separate_replacement_result :
    termEvaluationHom replaceOnlyY (joinTerm (joinTerm yTerm zeroTerm) yTerm) =
      joinTerm (joinTerm xTerm zeroTerm) xTerm := by
  rw [← term_subst_eq_evaluation_hom,binary_term_subst,binary_term_subst,constant_term_subst]
  rfl

/-- Math Workspace anchor: h-04b0ce36feee1b62 sequential_replacement_result. -/
theorem sequential_replacement_result :
    termEvaluationHom replaceOnlyY (termEvaluationHom replaceOnlyX (joinTerm xTerm yTerm)) =
      joinTerm (joinTerm xTerm zeroTerm) xTerm := by
  rw [first_separate_replacement_result,second_separate_replacement_result]

/-- Math Workspace anchor: h-04b0ce36feee1b62 two_results_have_distinct_support. -/
theorem two_results_have_distinct_support :
    true ∈ (joinTerm (joinTerm yTerm zeroTerm) xTerm).varFinset ∧
      true ∉ (joinTerm (joinTerm xTerm zeroTerm) xTerm).varFinset := by
  simp [joinTerm,zeroTerm,xTerm,yTerm,Language.Term.varFinset,Finset.univ_fin2]

/-- Math Workspace anchor: h-04b0ce36feee1b62 simultaneous_replacement_not_sequential. -/
theorem simultaneous_replacement_not_sequential :
    termEvaluationHom simultaneousMap (joinTerm xTerm yTerm) ≠
      termEvaluationHom replaceOnlyY (termEvaluationHom replaceOnlyX (joinTerm xTerm yTerm)) := by
  rw [simultaneous_replacement_result,sequential_replacement_result]
  intro h
  exact two_results_have_distinct_support.2 (h ▸ two_results_have_distinct_support.1)

end MathLibrary.UniversalAlgebra.OrdinaryTermSubstitution
