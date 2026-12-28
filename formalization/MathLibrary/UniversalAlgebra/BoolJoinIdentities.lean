import MathLibrary.UniversalAlgebra.HSPPreservation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Bool.Basic

namespace MathLibrary.UniversalAlgebra.BoolJoinIdentities

open FirstOrder HSPPreservation
universe u x

/-- Math Workspace anchor: h-f21931bce4d5a951 JoinSymbol. -/
inductive JoinSymbol : ℕ → Type
  | zero : JoinSymbol 0
  | join : JoinSymbol 2

/-- Math Workspace anchor: h-f21931bce4d5a951 joinLanguage. -/
def joinLanguage : Language where
  Functions := JoinSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-f21931bce4d5a951 joinStructure. -/
@[reducible] def joinStructure (A : Type u) [SemilatticeSup A] [OrderBot A] :
    joinLanguage.Structure A where
  funMap f := match f with
    | .zero => fun _ => ⊥
    | .join => fun v => v 0 ⊔ v 1
  RelMap r := Empty.elim r

attribute [local instance] joinStructure

/-- Math Workspace anchor: h-f21931bce4d5a951 zeroTerm. -/
def zeroTerm {X : Type x} : joinLanguage.Term X :=
  Language.Term.func JoinSymbol.zero Fin.elim0

/-- Math Workspace anchor: h-f21931bce4d5a951 joinTerm. -/
def joinTerm {X : Type x} (s t : joinLanguage.Term X) : joinLanguage.Term X :=
  Language.Term.func JoinSymbol.join ![s,t]

/-- Math Workspace anchor: h-f21931bce4d5a951 actualJoin. -/
def actualJoin {A : Type u} [joinLanguage.Structure A] (a b : A) : A :=
  Language.Structure.funMap (L:=joinLanguage) JoinSymbol.join ![a,b]

/-- Math Workspace anchor: h-f21931bce4d5a951 actualZero. -/
def actualZero {A : Type u} [joinLanguage.Structure A] : A :=
  Language.Structure.funMap (L:=joinLanguage) JoinSymbol.zero Fin.elim0

/-- Math Workspace anchor: h-f21931bce4d5a951 actual_join_term_realize. -/
theorem actual_join_term_realize {A : Type u} [joinLanguage.Structure A]
    {X : Type x} (s t : joinLanguage.Term X) (q : X → A) :
    (joinTerm s t).realize q = actualJoin (s.realize q) (t.realize q) := by
  unfold joinTerm actualJoin
  change Language.Structure.funMap (L:=joinLanguage) JoinSymbol.join (fun i => (![s,t] i).realize q) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Math Workspace anchor: h-f21931bce4d5a951 actual_zero_term_realize. -/
theorem actual_zero_term_realize {A : Type u} [joinLanguage.Structure A]
    {X : Type x} (q : X → A) : (zeroTerm : joinLanguage.Term X).realize q = actualZero := by
  unfold zeroTerm actualZero
  change Language.Structure.funMap (L:=joinLanguage) JoinSymbol.zero (fun i => (Fin.elim0 i : joinLanguage.Term X).realize q) = _
  congr 1
  funext i
  exact Fin.elim0 i

/-- Math Workspace anchor: h-f21931bce4d5a951 term_realize_support_sup_of_operations. -/
theorem term_realize_support_sup_of_operations {A : Type u} [SemilatticeSup A] [OrderBot A]
    [joinLanguage.Structure A] (h0 : (actualZero : A) = ⊥)
    (hj : ∀ a b : A, actualJoin a b = a ⊔ b)
    {X : Type x} [DecidableEq X] (t : joinLanguage.Term X) (q : X → A) :
    t.realize q = t.varFinset.sup q := by
  induction t with
  | var i => simp [Language.Term.varFinset]
  | func f ts ih =>
    cases f with
    | zero =>
      have ht : ts = Fin.elim0 := funext fun i => Fin.elim0 i
      subst ts
      rw [show (Language.Term.func JoinSymbol.zero Fin.elim0 : joinLanguage.Term X) = zeroTerm from rfl,
        actual_zero_term_realize,h0]
      simp [zeroTerm,Language.Term.varFinset]
    | join =>
      have ht : ts = ![ts 0,ts 1] := by
        funext i
        fin_cases i <;> rfl
      have hs : (Language.Term.func JoinSymbol.join ts).varFinset =
          (ts 0).varFinset ∪ (ts 1).varFinset := by
        simp [Language.Term.varFinset,Finset.univ_fin2]
      rw [hs,Finset.sup_union]
      conv_lhs => rw [ht]
      rw [show (Language.Term.func JoinSymbol.join ![ts 0,ts 1]) = joinTerm (ts 0) (ts 1) from rfl,
        actual_join_term_realize,hj,ih 0,ih 1]

/-- Math Workspace anchor: h-f21931bce4d5a951 join_term_realize_support. -/
theorem join_term_realize_support {A : Type u} [SemilatticeSup A] [OrderBot A]
    {X : Type x} [DecidableEq X] (t : joinLanguage.Term X) (q : X → A) :
    t.realize q = t.varFinset.sup q :=
  term_realize_support_sup_of_operations rfl (fun _ _ => rfl) t q

/-- Math Workspace anchor: h-f21931bce4d5a951 bool_term_realize_true_iff. -/
theorem bool_term_realize_true_iff {X : Type x} [DecidableEq X]
    (t : joinLanguage.Term X) (q : X → Bool) :
    t.realize q = true ↔ ∃ i ∈ t.varFinset, q i = true := by
  rw [join_term_realize_support]
  constructor
  · intro h
    by_contra! hn
    have h0 : t.varFinset.sup q = ⊥ := (Finset.sup_eq_bot_iff q t.varFinset).2 (by
      intro i hi
      cases he : q i
      · rfl
      · exact False.elim (hn i hi he))
    rw [h] at h0
    exact Bool.noConfusion h0
  · rintro ⟨i,hi,hq⟩
    have hle : q i ≤ t.varFinset.sup q := Finset.le_sup (f:=q) hi
    rw [hq] at hle
    cases he : t.varFinset.sup q
    · rw [he] at hle
      exact False.elim ((by decide : ¬ (true ≤ false)) hle)
    · rfl

/-- Math Workspace anchor: h-f21931bce4d5a951 singletonProbe. -/
def singletonProbe {X : Type x} [DecidableEq X] (i : X) : X → Bool := fun j => decide (j=i)

/-- Math Workspace anchor: h-f21931bce4d5a951 bool_term_singleton_probe. -/
theorem bool_term_singleton_probe {X : Type x} [DecidableEq X] (t : joinLanguage.Term X) (i : X) :
    t.realize (singletonProbe i) = true ↔ i ∈ t.varFinset := by
  rw [bool_term_realize_true_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have he : j=i := of_decide_eq_true h
    exact he ▸ hj
  · intro h
    exact ⟨i,h,by simp [singletonProbe]⟩

/-- Math Workspace anchor: h-f21931bce4d5a951 bool_identity_iff_same_support. -/
theorem bool_identity_iff_same_support {X : Type x} [DecidableEq X] (s t : joinLanguage.Term X) :
    IdentityHolds s t Bool ↔ s.varFinset = t.varFinset := by
  constructor
  · intro h
    ext i
    rw [← bool_term_singleton_probe s i,← bool_term_singleton_probe t i,h (singletonProbe i)]
  · intro h q
    rw [join_term_realize_support,join_term_realize_support,h]

/-- Math Workspace anchor: h-f21931bce4d5a951 boolJoinTheory. -/
def boolJoinTheory : EquationalTheory joinLanguage :=
  fun _ => {p | IdentityHolds p.1 p.2 Bool}

/-- Math Workspace anchor: h-f21931bce4d5a951 JoinSemilatticeLaws. -/
def JoinSemilatticeLaws (A : Type u) [joinLanguage.Structure A] : Prop :=
  (∀ x y z : A, actualJoin (actualJoin x y) z = actualJoin x (actualJoin y z)) ∧
  (∀ x y : A, actualJoin x y = actualJoin y x) ∧
  (∀ x : A, actualJoin x x = x) ∧
  (∀ x : A, actualJoin actualZero x = x)

/-- Math Workspace anchor: h-f21931bce4d5a951 lawSemilattice. -/
@[reducible] def lawSemilattice {A : Type u} [joinLanguage.Structure A] (h : JoinSemilatticeLaws A) :
    SemilatticeSup A :=
  letI : Max A := ⟨actualJoin⟩
  SemilatticeSup.mk' h.2.1 h.1 h.2.2.1

/-- Math Workspace anchor: h-f21931bce4d5a951 lawOrderBot. -/
@[reducible] def lawOrderBot {A : Type u} [joinLanguage.Structure A] (h : JoinSemilatticeLaws A) :
    letI := lawSemilattice h; OrderBot A := by
  letI := lawSemilattice h
  exact { bot := actualZero, bot_le := h.2.2.2 }

/-- Math Workspace anchor: h-f21931bce4d5a951 join_laws_support_identity. -/
theorem join_laws_support_identity {A : Type u} [joinLanguage.Structure A]
    (h : JoinSemilatticeLaws A) {X : Type x} [DecidableEq X]
    (s t : joinLanguage.Term X) (hs : s.varFinset = t.varFinset) : IdentityHolds s t A := by
  letI := lawSemilattice h
  letI := lawOrderBot h
  intro q
  rw [term_realize_support_sup_of_operations rfl (fun _ _ => rfl),
    term_realize_support_sup_of_operations rfl (fun _ _ => rfl), hs]

/-- Math Workspace anchor: h-f21931bce4d5a951 join_laws_models_bool_theory. -/
theorem join_laws_models_bool_theory {A : Type u} [joinLanguage.Structure A]
    (h : JoinSemilatticeLaws A) : SatisfiesEquations boolJoinTheory A := by
  intro n s t hst
  exact join_laws_support_identity h s t ((bool_identity_iff_same_support s t).1 hst)

/-- Math Workspace anchor: h-f21931bce4d5a951 bool_join_is_max. -/
theorem bool_join_is_max (a b : Bool) : actualJoin a b = max a b := rfl

/-- Math Workspace anchor: h-f21931bce4d5a951 bool_zero_is_false. -/
theorem bool_zero_is_false : (actualZero : Bool) = false := rfl

/-- Math Workspace anchor: h-f21931bce4d5a951 bool_theory_models_join_laws. -/
theorem bool_theory_models_join_laws {A : Type u} [joinLanguage.Structure A]
    (hA : SatisfiesEquations boolJoinTheory A) : JoinSemilatticeLaws A := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z
    let s : joinLanguage.Term (Fin 3) :=
      joinTerm (joinTerm (.var 0) (.var 1)) (.var 2)
    let t : joinLanguage.Term (Fin 3) :=
      joinTerm (.var 0) (joinTerm (.var 1) (.var 2))
    have hst : (s,t) ∈ boolJoinTheory 3 := by
      intro q
      simp only [s,t,actual_join_term_realize,Language.Term.realize_var]
      exact sup_assoc _ _ _
    simpa [s,t,actual_join_term_realize] using hA 3 s t hst ![x,y,z]
  · intro x y
    let s : joinLanguage.Term (Fin 2) := joinTerm (.var 0) (.var 1)
    let t : joinLanguage.Term (Fin 2) := joinTerm (.var 1) (.var 0)
    have hst : (s,t) ∈ boolJoinTheory 2 := by
      intro q
      simp only [s,t,actual_join_term_realize,Language.Term.realize_var]
      exact sup_comm _ _
    simpa [s,t,actual_join_term_realize] using hA 2 s t hst ![x,y]
  · intro x
    let s : joinLanguage.Term (Fin 1) := joinTerm (.var 0) (.var 0)
    let t : joinLanguage.Term (Fin 1) := .var 0
    have hst : (s,t) ∈ boolJoinTheory 1 := by
      intro q
      simp only [s,t,actual_join_term_realize,Language.Term.realize_var]
      change q 0 ⊔ q 0 = q 0
      exact sup_idem (q 0)
    simpa [s,t,actual_join_term_realize] using hA 1 s t hst ![x]
  · intro x
    let s : joinLanguage.Term (Fin 1) := joinTerm zeroTerm (.var 0)
    let t : joinLanguage.Term (Fin 1) := .var 0
    have hst : (s,t) ∈ boolJoinTheory 1 := by
      intro q
      simp only [s,t,actual_join_term_realize,actual_zero_term_realize,Language.Term.realize_var]
      change ⊥ ⊔ q 0 = q 0
      exact bot_sup_eq _
    simpa [s,t,actual_join_term_realize,actual_zero_term_realize] using hA 1 s t hst ![x]

/-- Math Workspace anchor: h-f21931bce4d5a951 join_laws_right_zero. -/
theorem join_laws_right_zero {A : Type u} [joinLanguage.Structure A] (h : JoinSemilatticeLaws A)
    (a : A) : actualJoin a actualZero = a :=
  (h.2.1 a actualZero).trans (h.2.2.2 a)

/-- Math Workspace anchor: h-f21931bce4d5a951 models_bool_join_iff_join_semilattice_laws. -/
theorem models_bool_join_iff_join_semilattice_laws (A : Type u) [joinLanguage.Structure A] :
    SatisfiesEquations boolJoinTheory A ↔ JoinSemilatticeLaws A :=
  ⟨bool_theory_models_join_laws,join_laws_models_bool_theory⟩

end MathLibrary.UniversalAlgebra.BoolJoinIdentities

