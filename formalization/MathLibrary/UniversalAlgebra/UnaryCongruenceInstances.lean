import MathLibrary.UniversalAlgebra.SyntacticFreeQuotient
import Mathlib.Data.Finite.Card

namespace MathLibrary.UniversalAlgebra.UnaryCongruenceInstances

open FirstOrder HSPPreservation SemanticFreeQuotient SyntacticFreeQuotient
universe u x
attribute [local instance] termAlgebraStructure languageQuotientStructure

/-- Math Workspace anchor: h-f02a36b4a83c390c UnarySymbol. -/
inductive UnarySymbol : ℕ → Type
  | constant : UnarySymbol 0
  | step : UnarySymbol 1

/-- Math Workspace anchor: h-f02a36b4a83c390c unaryLanguage. -/
def unaryLanguage : Language where
  Functions := UnarySymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-f02a36b4a83c390c unary_language_algebraic. -/
theorem unary_language_algebraic : unaryLanguage.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-f02a36b4a83c390c unaryStructure. -/
@[reducible] def unaryStructure (A : Type u) (e : A) (s : A → A) : unaryLanguage.Structure A where
  funMap f := match f with
    | .constant => fun _ => e
    | .step => fun q => s (q 0)
  RelMap r := Empty.elim r

/-- Math Workspace anchor: h-f02a36b4a83c390c eTerm. -/
def eTerm {X : Type x} : unaryLanguage.Term X :=
  .func UnarySymbol.constant Fin.elim0

/-- Math Workspace anchor: h-f02a36b4a83c390c stepTerm. -/
def stepTerm {X : Type x} (t : unaryLanguage.Term X) : unaryLanguage.Term X :=
  .func UnarySymbol.step ![t]

/-- Math Workspace anchor: h-f02a36b4a83c390c actualE. -/
def actualE {A : Type u} [unaryLanguage.Structure A] : A :=
  Language.Structure.funMap (L:=unaryLanguage) UnarySymbol.constant Fin.elim0

/-- Math Workspace anchor: h-f02a36b4a83c390c actualStep. -/
def actualStep {A : Type u} [unaryLanguage.Structure A] (a : A) : A :=
  Language.Structure.funMap (L:=unaryLanguage) UnarySymbol.step ![a]

/-- Math Workspace anchor: h-f02a36b4a83c390c e_term_realize. -/
theorem e_term_realize {A : Type u} [unaryLanguage.Structure A] {X : Type x} (q : X → A) :
    (eTerm : unaryLanguage.Term X).realize q = actualE := by
  unfold eTerm actualE
  change Language.Structure.funMap (L:=unaryLanguage) UnarySymbol.constant
    (fun i => (Fin.elim0 i : unaryLanguage.Term X).realize q) = _
  congr 1
  funext i
  exact Fin.elim0 i

/-- Math Workspace anchor: h-f02a36b4a83c390c step_term_realize. -/
theorem step_term_realize {A : Type u} [unaryLanguage.Structure A] {X : Type x}
    (t : unaryLanguage.Term X) (q : X → A) :
    (stepTerm t).realize q = actualStep (t.realize q) := by
  unfold stepTerm actualStep
  change Language.Structure.funMap (L:=unaryLanguage) UnarySymbol.step
    (fun i => (![t] i).realize q) = _
  congr 1
  funext i
  fin_cases i
  rfl

/-- Math Workspace anchor: h-f02a36b4a83c390c step_term_subst. -/
theorem step_term_subst {X : Type x} {Y : Type u}
    (t : unaryLanguage.Term X) (σ : X → unaryLanguage.Term Y) :
    (stepTerm t).subst σ = stepTerm (t.subst σ) := by
  unfold stepTerm
  change Language.Term.func UnarySymbol.step (fun i => (![t] i).subst σ) = _
  congr 1
  funext i
  fin_cases i
  rfl

/-- Math Workspace anchor: h-f02a36b4a83c390c xTerm. -/
def xTerm : unaryLanguage.Term Unit := .var ()

/-- Math Workspace anchor: h-f02a36b4a83c390c unaryIdentity. -/
def unaryIdentity : FixedEquations unaryLanguage Unit := {(stepTerm xTerm,xTerm)}

/-- Math Workspace anchor: h-f02a36b4a83c390c unary_identity_iff_step_id. -/
theorem unary_identity_iff_step_id {A : Type u} [unaryLanguage.Structure A] :
    ModelsFixedEquations unaryIdentity A ↔ ∀ a : A, actualStep a = a := by
  constructor
  · intro h a
    have he := h (stepTerm xTerm) xTerm (by simp [unaryIdentity]) (fun _ => a)
    simpa only [step_term_realize,xTerm,Language.Term.realize_var] using he
  · intro h s t hst q
    have he : (s,t) = (stepTerm xTerm,xTerm) := by simpa [unaryIdentity] using hst
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [step_term_realize,h]

local notation "T" => unaryLanguage.Term Unit
local notation "TermCon" => AlgebraCongruence (interpretedFinitaryOperations unaryLanguage T)

/-- Math Workspace anchor: h-f02a36b4a83c390c rho. -/
def rho : TermCon :=
  AlgebraCongruence.generated _ (fun r t => r = stepTerm xTerm ∧ t = xTerm)

/-- Math Workspace anchor: h-f02a36b4a83c390c theta. -/
def theta : TermCon := syntacticCongruence unaryIdentity Unit

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_contains_nominal_pair. -/
theorem rho_contains_nominal_pair : rho.val.r (stepTerm xTerm) xTerm :=
  (AlgebraCongruence.generated_le_iff _ _ rho).1 le_rfl _ _ ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_minimal. -/
theorem rho_minimal (C : TermCon) (hC : C.val.r (stepTerm xTerm) xTerm) : rho ≤ C := by
  apply (AlgebraCongruence.generated_le_iff _ _ C).2
  intro r t h
  rcases h with ⟨rfl,rfl⟩
  exact hC

/-- Math Workspace anchor: h-f02a36b4a83c390c RhoQuotient. -/
abbrev RhoQuotient := Quotient rho.val
/-- Math Workspace anchor: h-f02a36b4a83c390c ThetaQuotient. -/
abbrev ThetaQuotient := SyntacticFree unaryIdentity Unit

/-- Math Workspace anchor: h-f02a36b4a83c390c constantZeroModel. -/
@[reducible] def constantZeroModel : unaryLanguage.Structure Bool := unaryStructure Bool true (fun _ => false)

/-- Math Workspace anchor: h-f02a36b4a83c390c idStepModel. -/
@[reducible] def idStepModel : unaryLanguage.Structure Bool := unaryStructure Bool true id

/-- Math Workspace anchor: h-f02a36b4a83c390c rhoTestHom. -/
def rhoTestHom : @Language.Hom unaryLanguage T Bool _ constantZeroModel := by
  letI : unaryLanguage.Structure Bool := constantZeroModel
  exact termEvaluationHom (fun _ : Unit => false)

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_test_nominal_pair. -/
theorem rho_test_nominal_pair :
    rhoTestHom (stepTerm xTerm) = rhoTestHom xTerm := rfl

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_le_test_kernel. -/
theorem rho_le_test_kernel : rho ≤ @languageHomKernel unaryLanguage T _ Bool constantZeroModel rhoTestHom :=
  rho_minimal _ rho_test_nominal_pair

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_test_separates_e. -/
theorem rho_test_separates_e :
    rhoTestHom (stepTerm eTerm) = false ∧ rhoTestHom eTerm = true := ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_e_and_step_e_distinct. -/
theorem rho_e_and_step_e_distinct :
    (Quotient.mk rho.val (stepTerm eTerm)) ≠ Quotient.mk rho.val eTerm := by
  intro h
  have he : rhoTestHom (stepTerm eTerm) = rhoTestHom eTerm :=
    (AlgebraCongruence.le_iff _).1 rho_le_test_kernel _ _ (Quotient.exact h)
  exact Bool.false_ne_true he

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_e_assignment_fails. -/
theorem rho_e_assignment_fails :
    let q : Unit → RhoQuotient := fun _ => Quotient.mk rho.val eTerm
    (stepTerm xTerm).realize q ≠ xTerm.realize q := by
  intro q
  have h : (stepTerm xTerm).realize q = Quotient.mk rho.val (stepTerm eTerm) := by
    let f := languageQuotientProjection unary_language_algebraic rho.property
    have hf : f ∘ (fun _ : Unit => (eTerm : T)) = q := rfl
    have he := Language.HomClass.realize_term f (t:=stepTerm xTerm) (v:=fun _ => eTerm)
    rw [hf] at he
    change _ = f (termEvaluationHom (fun _ : Unit => (eTerm : T)) (stepTerm xTerm)) at he
    rw [← term_subst_eq_evaluation_hom,step_term_subst] at he
    exact he
  rw [h]
  exact rho_e_and_step_e_distinct

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_quotient_not_models. -/
theorem rho_quotient_not_models : ¬ ModelsFixedEquations unaryIdentity RhoQuotient := by
  intro h
  exact rho_e_assignment_fails (h _ _ (by simp [unaryIdentity]) (fun _ => Quotient.mk rho.val eTerm))

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_quotient_models. -/
theorem theta_quotient_models : ModelsFixedEquations unaryIdentity ThetaQuotient :=
  syntactic_quotient_models unaryIdentity unary_language_algebraic Unit

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_step_class_eq. -/
theorem theta_step_class_eq (r : T) :
    (Quotient.mk theta.val (stepTerm r)) = Quotient.mk theta.val r := by
  have h := syntactic_congruence_contains_instances unaryIdentity (stepTerm xTerm) xTerm
    (by simp [unaryIdentity]) (fun _ => r)
  rw [step_term_subst] at h
  exact Quotient.sound (show theta.val.r (stepTerm r) r from h)

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_le_theta. -/
theorem rho_le_theta : rho ≤ theta :=
  rho_minimal theta (Quotient.exact (theta_step_class_eq xTerm))

/-- Math Workspace anchor: h-f02a36b4a83c390c rho_lt_theta. -/
theorem rho_lt_theta : rho < theta := by
  apply lt_of_le_of_ne rho_le_theta
  intro he
  exact rho_e_and_step_e_distinct (Quotient.sound (he.symm ▸ Quotient.exact (theta_step_class_eq eTerm)))

/-- Math Workspace anchor: h-f02a36b4a83c390c iteratedStep. -/
def iteratedStep {X : Type x} (t : unaryLanguage.Term X) : ℕ → unaryLanguage.Term X
  | 0 => t
  | n+1 => stepTerm (iteratedStep t n)

/-- Math Workspace anchor: h-f02a36b4a83c390c unary_term_normal_shape. -/
theorem unary_term_normal_shape (t : T) :
    ∃ n : ℕ, t = iteratedStep xTerm n ∨ t = iteratedStep eTerm n := by
  induction t with
  | var j =>
    cases j
    exact ⟨0,Or.inl rfl⟩
  | func f ts ih =>
    cases f with
    | constant =>
      have ht : ts = Fin.elim0 := funext fun i => Fin.elim0 i
      subst ts
      exact ⟨0,Or.inr rfl⟩
    | step =>
      have ht : ts = ![ts 0] := by funext i; fin_cases i; rfl
      obtain ⟨n,hn|hn⟩ := ih 0
      · exact ⟨n+1,Or.inl (by rw [ht]; change stepTerm (ts 0) = stepTerm (iteratedStep xTerm n); rw [hn])⟩
      · exact ⟨n+1,Or.inr (by rw [ht]; change stepTerm (ts 0) = stepTerm (iteratedStep eTerm n); rw [hn])⟩

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_iterated_step_class_eq. -/
theorem theta_iterated_step_class_eq (r : T) (n : ℕ) :
    Quotient.mk theta.val (iteratedStep r n) = Quotient.mk theta.val r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (theta_step_class_eq (iteratedStep r n)).trans ih

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_classes_exhausted. -/
theorem theta_classes_exhausted (z : ThetaQuotient) :
    z = Quotient.mk theta.val xTerm ∨ z = Quotient.mk theta.val eTerm := by
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  obtain ⟨n,hn|hn⟩ := unary_term_normal_shape t
  · exact Or.inl (by rw [hn]; exact theta_iterated_step_class_eq xTerm n)
  · exact Or.inr (by rw [hn]; exact theta_iterated_step_class_eq eTerm n)

/-- Math Workspace anchor: h-f02a36b4a83c390c id_step_model_satisfies_identity. -/
theorem id_step_model_satisfies_identity : @ModelsFixedEquations unaryLanguage Unit unaryIdentity Bool idStepModel := by
  letI : unaryLanguage.Structure Bool := idStepModel
  exact unary_identity_iff_step_id.2 (fun _ => rfl)

/-- Math Workspace anchor: h-f02a36b4a83c390c thetaTestHom. -/
noncomputable def thetaTestHom : @Language.Hom unaryLanguage ThetaQuotient Bool _ idStepModel := by
  letI : unaryLanguage.Structure Bool := idStepModel
  exact syntacticExtension unaryIdentity id_step_model_satisfies_identity (fun _ => false)

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_test_on_x. -/
theorem theta_test_on_x : thetaTestHom (Quotient.mk theta.val xTerm) = false := rfl

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_test_on_e. -/
theorem theta_test_on_e : thetaTestHom (Quotient.mk theta.val eTerm) = true := rfl

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_x_and_e_distinct. -/
theorem theta_x_and_e_distinct : Quotient.mk theta.val xTerm ≠ Quotient.mk theta.val eTerm := by
  intro he
  exact Bool.false_ne_true (congrArg thetaTestHom he)

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_test_bijective. -/
theorem theta_test_bijective : Function.Bijective thetaTestHom := by
  constructor
  · intro a b h
    rcases theta_classes_exhausted a with rfl|rfl <;> rcases theta_classes_exhausted b with rfl|rfl
    · rfl
    · exact (Bool.false_ne_true h).elim
    · exact (Bool.false_ne_true h.symm).elim
    · rfl
  · intro b
    cases b
    · exact ⟨Quotient.mk theta.val xTerm,rfl⟩
    · exact ⟨Quotient.mk theta.val eTerm,rfl⟩

/-- Math Workspace anchor: h-f02a36b4a83c390c thetaTwoPointEquiv. -/
noncomputable def thetaTwoPointEquiv : @Language.Equiv unaryLanguage ThetaQuotient Bool _ idStepModel := by
  letI : unaryLanguage.Structure Bool := idStepModel
  exact algebraHomEquivOfBijective unary_language_algebraic thetaTestHom theta_test_bijective

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_card_two. -/
theorem theta_card_two : Nat.card ThetaQuotient = 2 := by
  letI : unaryLanguage.Structure Bool := idStepModel
  rw [Nat.card_congr thetaTwoPointEquiv.toEquiv,Nat.card_eq_fintype_card]
  rfl

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_actual_e. -/
theorem theta_actual_e : (actualE : ThetaQuotient) = Quotient.mk theta.val eTerm := by
  unfold actualE eTerm
  have he := language_quotient_funMap_mk theta.property UnarySymbol.constant Fin.elim0
  have hq : (fun i : Fin 0 => Quotient.mk theta.val (Fin.elim0 i : T)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [hq] at he
  exact he

/-- Math Workspace anchor: h-f02a36b4a83c390c theta_actual_step_identity. -/
theorem theta_actual_step_identity (a : ThetaQuotient) : actualStep a = a :=
  unary_identity_iff_step_id.1 theta_quotient_models a

end MathLibrary.UniversalAlgebra.UnaryCongruenceInstances
