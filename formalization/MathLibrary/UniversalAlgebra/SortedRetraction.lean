import MathLibrary.UniversalAlgebra.ManySortedFree
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype

namespace MathLibrary.UniversalAlgebra.ManySorted.SortedRetraction

/-- Math Workspace anchor: h-e10baaf799bb214b DLSort. -/
inductive DLSort
  | D | L
  deriving DecidableEq, Fintype

/-- Math Workspace anchor: h-e10baaf799bb214b Op. -/
inductive Op
  | lambda | p

/-- Math Workspace anchor: h-e10baaf799bb214b sig. -/
@[reducible] def sig : Signature.{0,0} DLSort where
  Op := Op
  arity _ := 1
  input f _ := match f with | .lambda => .D | .p => .L
  output f := match f with | .lambda => .L | .p => .D

/-- Math Workspace anchor: h-e10baaf799bb214b lambdaTerm. -/
def lambdaTerm {X : DLSort → Type} (t : Term sig X .D) : Term sig X .L :=
  Term.app (sig:=sig) (X:=X) Op.lambda (fun _ => t)

/-- Math Workspace anchor: h-e10baaf799bb214b pTerm. -/
def pTerm {X : DLSort → Type} (t : Term sig X .L) : Term sig X .D :=
  Term.app (sig:=sig) (X:=X) Op.p (fun _ => t)

/-- Math Workspace anchor: h-e10baaf799bb214b axiomVariables. -/
@[reducible] def axiomVariables : DLSort → Type
  | .D => Unit
  | .L => Empty

/-- Math Workspace anchor: h-e10baaf799bb214b axiom_variables_finite. -/
theorem axiom_variables_finite : Finite (Sigma axiomVariables) := by
  letI : ∀ s, Fintype (axiomVariables s) := by
    intro s; cases s <;> dsimp [axiomVariables] <;> infer_instance
  infer_instance

/-- Math Workspace anchor: h-e10baaf799bb214b retractionEquation. -/
def retractionEquation : Equation.{0,0,0} sig where
  Variables := axiomVariables
  finite := axiom_variables_finite
  sort := .D
  left := pTerm (lambdaTerm (.var ()))
  right := .var ()

/-- Math Workspace anchor: h-e10baaf799bb214b equations. -/
def equations : Set (Equation.{0,0,0} sig) := {retractionEquation}

/-- Math Workspace anchor: h-e10baaf799bb214b generators. -/
abbrev generators : DLSort → Type := fun _ => Unit

/-- Math Workspace anchor: h-e10baaf799bb214b dTerm. -/
def dTerm : Term sig generators .D := .var ()
/-- Math Workspace anchor: h-e10baaf799bb214b eTerm. -/
def eTerm : Term sig generators .L := .var ()

/-- Math Workspace anchor: h-e10baaf799bb214b DRep. -/
inductive DRep
  | d | c
  deriving DecidableEq, Fintype

/-- Math Workspace anchor: h-e10baaf799bb214b LRep. -/
inductive LRep
  | e | ld | lc
  deriving DecidableEq, Fintype

/-- Math Workspace anchor: h-e10baaf799bb214b Rep. -/
@[reducible] def Rep : DLSort → Type
  | .D => DRep
  | .L => LRep

/-- Math Workspace anchor: h-e10baaf799bb214b modelLambda. -/
def modelLambda : DRep → LRep
  | .d => .ld
  | .c => .lc

/-- Math Workspace anchor: h-e10baaf799bb214b modelP. -/
def modelP : LRep → DRep
  | .e => .c
  | .ld => .d
  | .lc => .c

/-- Math Workspace anchor: h-e10baaf799bb214b finiteModel. -/
def finiteModel : Algebra.{0,0,0} sig where
  Carrier := Rep
  op f := match f with
    | .lambda => fun a => modelLambda (a 0)
    | .p => fun a => modelP (a 0)

/-- Math Workspace anchor: h-e10baaf799bb214b p_lambda_model. -/
theorem p_lambda_model (x : DRep) : modelP (modelLambda x) = x := by cases x <;> rfl

/-- Math Workspace anchor: h-e10baaf799bb214b finite_model_satisfies. -/
theorem finite_model_satisfies : Models finiteModel equations := by
  intro e he
  have he' : e = retractionEquation := he
  subst e
  intro a
  exact p_lambda_model (a .D ())

/-- Math Workspace anchor: h-e10baaf799bb214b modelAssignment. -/
def modelAssignment (s : DLSort) (_ : generators s) : finiteModel.Carrier s :=
  match s with
  | .D => .d
  | .L => .e

/-- Math Workspace anchor: h-e10baaf799bb214b normalTerm. -/
def normalTerm (s : DLSort) : Rep s → Term sig generators s :=
  match s with
  | .D => fun x => match x with
    | .d => dTerm
    | .c => pTerm eTerm
  | .L => fun x => match x with
    | .e => eTerm
    | .ld => lambdaTerm dTerm
    | .lc => lambdaTerm (pTerm eTerm)

/-- Math Workspace anchor: h-e10baaf799bb214b value. -/
def value {s : DLSort} (t : Term sig generators s) : Rep s :=
  eval finiteModel modelAssignment t

/-- Math Workspace anchor: h-e10baaf799bb214b model_value_normal. -/
theorem model_value_normal (s : DLSort) (x : Rep s) : value (normalTerm s x) = x := by
  cases s <;> cases x <;> rfl

/-- Math Workspace anchor: h-e10baaf799bb214b substitute_lambda. -/
theorem substitute_lambda {X Y : DLSort → Type} (σ : ∀ s, X s → Term sig Y s)
    (t : Term sig X .D) : substitute σ (lambdaTerm t) = lambdaTerm (substitute σ t) := rfl

/-- Math Workspace anchor: h-e10baaf799bb214b substitute_p. -/
theorem substitute_p {X Y : DLSort → Type} (σ : ∀ s, X s → Term sig Y s)
    (t : Term sig X .L) : substitute σ (pTerm t) = pTerm (substitute σ t) := rfl

/-- Math Workspace anchor: h-e10baaf799bb214b derive_retraction. -/
theorem derive_retraction {X : DLSort → Type} (t : Term sig X .D) :
    Derives equations X .D (pTerm (lambdaTerm t)) t := by
  let σ : ∀ s, retractionEquation.Variables s → Term sig X s := fun s x => by
    cases s
    · exact t
    · exact Empty.elim x
  have h := Derives.axiomInstance (E:=equations) retractionEquation rfl σ
  simpa only [retractionEquation,substitute_p,substitute_lambda,substitute_var,σ] using h

/-- Math Workspace anchor: h-e10baaf799bb214b derives_lambda. -/
theorem derives_lambda {X : DLSort → Type} {t r : Term sig X .D}
    (h : Derives equations X .D t r) :
    Derives equations X .L (lambdaTerm t) (lambdaTerm r) :=
  Derives.congr (sig:=sig) (E:=equations) Op.lambda _ _ (fun _ => h)

/-- Math Workspace anchor: h-e10baaf799bb214b derives_p. -/
theorem derives_p {X : DLSort → Type} {t r : Term sig X .L}
    (h : Derives equations X .L t r) :
    Derives equations X .D (pTerm t) (pTerm r) :=
  Derives.congr (sig:=sig) (E:=equations) Op.p _ _ (fun _ => h)

/-- Math Workspace anchor: h-e10baaf799bb214b normal_lambda_step. -/
theorem normal_lambda_step (x : DRep) :
    Derives equations generators .L (lambdaTerm (normalTerm .D x))
      (normalTerm .L (modelLambda x)) := by cases x <;> exact Derives.refl _ _

/-- Math Workspace anchor: h-e10baaf799bb214b normal_p_step. -/
theorem normal_p_step (x : LRep) :
    Derives equations generators .D (pTerm (normalTerm .L x))
      (normalTerm .D (modelP x)) := by
  cases x
  · exact Derives.refl _ _
  · exact derive_retraction _
  · exact derive_retraction _

/-- Math Workspace anchor: h-e10baaf799bb214b finite_retraction_normal_form. -/
theorem finite_retraction_normal_form {s : DLSort} (t : Term sig generators s) :
    Derives equations generators s t (normalTerm s (value t)) := by
  induction t with
  | @var s x =>
    cases s <;> cases x <;> exact Derives.refl _ _
  | app f ts ih =>
    cases f with
    | lambda =>
      have ht : ts = fun _ => ts 0 := by
        funext j
        change Fin 1 at j
        rw [Subsingleton.elim j (0 : Fin 1)]
      have hroot : Term.app (sig:=sig) (X:=generators) Op.lambda ts = lambdaTerm (ts 0) :=
        congrArg (Term.app (sig:=sig) (X:=generators) Op.lambda) ht
      rw [hroot]
      exact Derives.trans (derives_lambda (ih 0)) (normal_lambda_step (value (ts 0)))
    | p =>
      have ht : ts = fun _ => ts 0 := by
        funext j
        change Fin 1 at j
        rw [Subsingleton.elim j (0 : Fin 1)]
      have hroot : Term.app (sig:=sig) (X:=generators) Op.p ts = pTerm (ts 0) :=
        congrArg (Term.app (sig:=sig) (X:=generators) Op.p) ht
      rw [hroot]
      exact Derives.trans (derives_p (ih 0)) (normal_p_step (value (ts 0)))

/-- Math Workspace anchor: h-e10baaf799bb214b freeRetractionEquiv. -/
noncomputable def freeRetractionEquiv (s : DLSort) :
    (freeAlgebra equations generators).Carrier s ≃ Rep s where
  toFun := (freeEvaluation equations finiteModel finite_model_satisfies modelAssignment).map s
  invFun := fun x => freeClass equations (normalTerm s x)
  left_inv a := by
    obtain ⟨t,rfl⟩ := Quotient.mk_surjective a
    exact Quotient.sound (Derives.symm (finite_retraction_normal_form t))
  right_inv := model_value_normal s

/-- Math Workspace anchor: h-e10baaf799bb214b representative_class_value. -/
theorem representative_class_value (s : DLSort) (x : Rep s) :
    freeRetractionEquiv s (freeClass equations (normalTerm s x)) = x :=
  (freeRetractionEquiv s).apply_symm_apply x

/-- Math Workspace anchor: h-e10baaf799bb214b representative_classes_eq_iff. -/
theorem representative_classes_eq_iff (s : DLSort) (x y : Rep s) :
    freeClass equations (normalTerm s x) = freeClass equations (normalTerm s y) ↔ x = y :=
  (freeRetractionEquiv s).symm.injective.eq_iff

/-- Math Workspace anchor: h-e10baaf799bb214b free_D_classes. -/
theorem free_D_classes (a : (freeAlgebra equations generators).Carrier .D) :
    a = freeClass equations dTerm ∨ a = freeClass equations (pTerm eTerm) := by
  have h := (freeRetractionEquiv .D).left_inv a
  change freeClass equations (normalTerm .D (freeRetractionEquiv .D a)) = a at h
  cases hv : freeRetractionEquiv .D a with
  | d => left; rw [hv] at h; exact h.symm
  | c => right; rw [hv] at h; exact h.symm

/-- Math Workspace anchor: h-e10baaf799bb214b free_L_classes. -/
theorem free_L_classes (a : (freeAlgebra equations generators).Carrier .L) :
    a = freeClass equations eTerm ∨ a = freeClass equations (lambdaTerm dTerm) ∨
      a = freeClass equations (lambdaTerm (pTerm eTerm)) := by
  have h := (freeRetractionEquiv .L).left_inv a
  change freeClass equations (normalTerm .L (freeRetractionEquiv .L a)) = a at h
  cases hv : freeRetractionEquiv .L a with
  | e => left; rw [hv] at h; exact h.symm
  | ld => right; left; rw [hv] at h; exact h.symm
  | lc => right; right; rw [hv] at h; exact h.symm

/-- Math Workspace anchor: h-e10baaf799bb214b free_D_distinct. -/
theorem free_D_distinct :
    freeClass equations dTerm ≠ freeClass equations (pTerm eTerm) := by
  exact fun h => DRep.noConfusion ((representative_classes_eq_iff .D .d .c).mp h)

/-- Math Workspace anchor: h-e10baaf799bb214b free_L_pairwise_distinct. -/
theorem free_L_pairwise_distinct :
    freeClass equations eTerm ≠ freeClass equations (lambdaTerm dTerm) ∧
      freeClass equations eTerm ≠ freeClass equations (lambdaTerm (pTerm eTerm)) ∧
      freeClass equations (lambdaTerm dTerm) ≠ freeClass equations (lambdaTerm (pTerm eTerm)) := by
  exact ⟨fun h => LRep.noConfusion ((representative_classes_eq_iff .L .e .ld).mp h),
    fun h => LRep.noConfusion ((representative_classes_eq_iff .L .e .lc).mp h),
    fun h => LRep.noConfusion ((representative_classes_eq_iff .L .ld .lc).mp h)⟩

/-- Math Workspace anchor: h-e10baaf799bb214b free_D_card. -/
theorem free_D_card : Nat.card ((freeAlgebra equations generators).Carrier .D) = 2 := by
  rw [Nat.card_congr (freeRetractionEquiv .D)]
  change Nat.card DRep = 2
  rw [Nat.card_eq_fintype_card]
  decide

/-- Math Workspace anchor: h-e10baaf799bb214b free_L_card. -/
theorem free_L_card : Nat.card ((freeAlgebra equations generators).Carrier .L) = 3 := by
  rw [Nat.card_congr (freeRetractionEquiv .L)]
  change Nat.card LRep = 3
  rw [Nat.card_eq_fintype_card]
  decide

end MathLibrary.UniversalAlgebra.ManySorted.SortedRetraction
