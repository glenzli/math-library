import MathLibrary.UniversalAlgebra.ManySortedFree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace MathLibrary.UniversalAlgebra.ManySorted.SortedListTerms

/-- Math Workspace anchor: h-2297e2a0d789446e ListSort. -/
inductive ListSort
  | element | list

/-- Math Workspace anchor: h-2297e2a0d789446e ListOp. -/
inductive ListOp (extra : Bool)
  | nil
  | cons
  | atom (allowed : extra = true)

/-- Math Workspace anchor: h-2297e2a0d789446e listSignature. -/
@[reducible] def listSignature (extra : Bool) : Signature.{0,0} ListSort where
  Op := ListOp extra
  arity f := match f with
    | .nil => 0
    | .cons => 2
    | .atom _ => 0
  input f := match f with
    | .nil => Fin.elim0
    | .cons => ![ListSort.element,ListSort.list]
    | .atom _ => Fin.elim0
  output f := match f with
    | .nil => .list
    | .cons => .list
    | .atom _ => .element

/-- Math Workspace anchor: h-2297e2a0d789446e genera. -/
@[reducible] def genera : ListSort → Type
  | .element => Empty
  | .list => Unit

/-- Math Workspace anchor: h-2297e2a0d789446e listVar. -/
def listVar (extra : Bool) : Term (listSignature extra) genera .list := .var ()

/-- Math Workspace anchor: h-2297e2a0d789446e nilTerm. -/
def nilTerm (extra : Bool) : Term (listSignature extra) genera .list :=
  Term.app (sig:=listSignature extra) (X:=genera) ListOp.nil (fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-2297e2a0d789446e atomTerm. -/
def atomTerm : Term (listSignature true) genera .element :=
  Term.app (sig:=listSignature true) (X:=genera) (ListOp.atom rfl) (fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-2297e2a0d789446e consArgs. -/
def consArgs {extra : Bool} (a : Term (listSignature extra) genera .element)
    (t : Term (listSignature extra) genera .list) :
    ∀ i : Fin 2, Term (listSignature extra) genera (listSignature extra |>.input ListOp.cons i) :=
  fun i => Fin.cases a (fun j => by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact t) i

/-- Math Workspace anchor: h-2297e2a0d789446e consTerm. -/
def consTerm {extra : Bool} (a : Term (listSignature extra) genera .element)
    (t : Term (listSignature extra) genera .list) :
    Term (listSignature extra) genera .list :=
  Term.app (sig:=listSignature extra) (X:=genera) ListOp.cons (consArgs a t)

/-- Math Workspace anchor: h-2297e2a0d789446e base_no_element_term. -/
theorem base_no_element_term : IsEmpty (Term (listSignature false) genera .element) := by
  have h : ∀ (s : ListSort) (t : Term (listSignature false) genera s), s = .element → False := by
    intro s t
    induction t with
    | @var s x =>
      intro hs
      subst s
      exact Empty.elim x
    | app f ts ih =>
      cases f with
      | nil => intro h; cases h
      | cons => intro h; cases h
      | atom h => cases h
  exact ⟨fun t => h .element t rfl⟩

/-- Math Workspace anchor: h-2297e2a0d789446e base_list_terms. -/
theorem base_list_terms (t : Term (listSignature false) genera .list) :
    t = listVar false ∨ t = nilTerm false := by
  have h : ∀ (s : ListSort) (t : Term (listSignature false) genera s), ∀ hs : s = .list,
      hs ▸ t = listVar false ∨ hs ▸ t = nilTerm false := by
    intro s t
    induction t with
    | @var s x =>
      intro hs
      subst s
      cases x
      exact Or.inl rfl
    | app f ts ih =>
      cases f with
      | nil =>
        intro hs
        cases hs
        have ht : ts = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
        subst ts
        exact Or.inr rfl
      | cons =>
        exact False.elim (base_no_element_term.false (ts 0))
      | atom h => cases h
  exact h .list t rfl

/-- Math Workspace anchor: h-2297e2a0d789446e baseCarrier. -/
@[reducible] def baseCarrier : ListSort → Type
  | .element => Empty
  | .list => Bool

/-- Math Workspace anchor: h-2297e2a0d789446e baseModel. -/
def baseModel : Algebra.{0,0,0} (listSignature false) where
  Carrier := baseCarrier
  op f := match f with
    | .nil => fun _ => false
    | .cons => fun a => Empty.elim (a 0)
    | .atom h => False.elim (Bool.noConfusion h)

/-- Math Workspace anchor: h-2297e2a0d789446e baseAssignment. -/
def baseAssignment (s : ListSort) : genera s → baseModel.Carrier s :=
  match s with
  | .element => Empty.elim
  | .list => fun _ => true

/-- Math Workspace anchor: h-2297e2a0d789446e base_list_distinct. -/
theorem base_list_distinct : listVar false ≠ nilTerm false := by
  intro h
  have h' := congrArg (eval baseModel baseAssignment) h
  change true = false at h'
  contradiction

/-- Math Workspace anchor: h-2297e2a0d789446e extended_element_unique. -/
theorem extended_element_unique (t : Term (listSignature true) genera .element) :
    t = atomTerm := by
  have h : ∀ (s : ListSort) (t : Term (listSignature true) genera s), ∀ hs : s = .element,
      hs ▸ t = atomTerm := by
    intro s t
    induction t with
    | @var s x =>
      intro hs
      subst s
      exact Empty.elim x
    | app f ts ih =>
      cases f with
      | nil => intro h; cases h
      | cons => intro h; cases h
      | atom h =>
        intro hs
        cases hs
        have ht : ts = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
        subst ts
        rfl
  exact h .element t rfl

/-- Math Workspace anchor: h-2297e2a0d789446e extendedListChain. -/
def extendedListChain (start : Bool) : ℕ → Term (listSignature true) genera .list
  | 0 => if start then listVar true else nilTerm true
  | n + 1 => consTerm atomTerm (extendedListChain start n)

/-- Math Workspace anchor: h-2297e2a0d789446e extendedCarrier. -/
@[reducible] def extendedCarrier : ListSort → Type
  | .element => Unit
  | .list => Bool × ℕ

/-- Math Workspace anchor: h-2297e2a0d789446e extendedModel. -/
def extendedModel : Algebra.{0,0,0} (listSignature true) where
  Carrier := extendedCarrier
  op f := match f with
    | .nil => fun _ => (false,0)
    | .cons => fun a => ((a 1).1,(a 1).2 + 1)
    | .atom _ => fun _ => ()

/-- Math Workspace anchor: h-2297e2a0d789446e extendedAssignment. -/
def extendedAssignment (s : ListSort) : genera s → extendedModel.Carrier s :=
  match s with
  | .element => Empty.elim
  | .list => fun _ => (true,0)

/-- Math Workspace anchor: h-2297e2a0d789446e extendedValue. -/
def extendedValue (t : Term (listSignature true) genera .list) : Bool × ℕ :=
  eval extendedModel extendedAssignment t

/-- Math Workspace anchor: h-2297e2a0d789446e extended_value_chain. -/
theorem extended_value_chain (start : Bool) (n : ℕ) :
    extendedValue (extendedListChain start n) = (start,n) := by
  induction n with
  | zero => cases start <;> rfl
  | succ n ih =>
    change ((extendedValue (extendedListChain start n)).1,
      (extendedValue (extendedListChain start n)).2 + 1) = (start,n+1)
    rw [ih]

/-- Math Workspace anchor: h-2297e2a0d789446e extended_list_complete. -/
theorem extended_list_complete (t : Term (listSignature true) genera .list) :
    t = extendedListChain (extendedValue t).1 (extendedValue t).2 := by
  have h : ∀ (s : ListSort) (t : Term (listSignature true) genera s), ∀ hs : s = .list,
      hs ▸ t = extendedListChain (extendedValue (hs ▸ t)).1 (extendedValue (hs ▸ t)).2 := by
    intro s t
    induction t with
    | @var s x =>
      intro hs
      subst s
      cases x
      rfl
    | app f ts ih =>
      cases f with
      | nil =>
        intro hs
        cases hs
        have ht : ts = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
        subst ts
        rfl
      | atom h =>
        intro hs
        cases hs
      | cons =>
        intro hs
        cases hs
        have ht : ts = consArgs (ts 0) (ts 1) := by
          funext i
          change Fin 2 at i
          fin_cases i <;> rfl
        have he : Term.app (sig:=listSignature true) (X:=genera) ListOp.cons ts =
            consTerm (ts 0) (ts 1) :=
          congrArg (Term.app (sig:=listSignature true) (X:=genera) ListOp.cons) ht
        rw [he]
        have hval : extendedValue (consTerm (ts 0) (ts 1)) =
            ((extendedValue (ts 1)).1, (extendedValue (ts 1)).2 + 1) := rfl
        rw [hval]
        change consTerm (ts 0) (ts 1) =
          consTerm atomTerm (extendedListChain (extendedValue (ts 1)).1 (extendedValue (ts 1)).2)
        rw [extended_element_unique (ts 0)]
        exact congrArg (consTerm atomTerm) (ih 1 rfl)
  exact h .list t rfl

/-- Math Workspace anchor: h-2297e2a0d789446e baseListEquiv. -/
def baseListEquiv : Term (listSignature false) genera .list ≃ Bool where
  toFun := eval baseModel baseAssignment
  invFun b := if b then listVar false else nilTerm false
  left_inv t := by
    rcases base_list_terms t with h|h <;> rw [h] <;> rfl
  right_inv b := by cases b <;> rfl

/-- Math Workspace anchor: h-2297e2a0d789446e extendedElementEquiv. -/
def extendedElementEquiv : Term (listSignature true) genera .element ≃ Unit where
  toFun _ := ()
  invFun _ := atomTerm
  left_inv t := (extended_element_unique t).symm
  right_inv t := by cases t; rfl

/-- Math Workspace anchor: h-2297e2a0d789446e extendedListEquiv. -/
def extendedListEquiv :
    Term (listSignature true) genera .list ≃ Bool × ℕ where
  toFun := extendedValue
  invFun v := extendedListChain v.1 v.2
  left_inv t := (extended_list_complete t).symm
  right_inv v := by
    rcases v with ⟨start,n⟩
    exact extended_value_chain start n

/-- Math Workspace anchor: h-2297e2a0d789446e extended_chain_eq_iff. -/
theorem extended_chain_eq_iff (b c : Bool) (n m : ℕ) :
    extendedListChain b n = extendedListChain c m ↔ b = c ∧ n = m := by
  constructor
  · intro h
    have hp := congrArg extendedValue h
    rw [extended_value_chain,extended_value_chain] at hp
    exact Prod.mk.inj hp
  · rintro ⟨rfl,rfl⟩; rfl

/-- Math Workspace anchor: h-2297e2a0d789446e no_axioms_free_class_eq_iff. -/
theorem no_axioms_free_class_eq_iff (extra : Bool) {s : ListSort}
    (t r : Term (listSignature extra) genera s) :
    freeClass (∅ : Set (Equation.{0,0,0} (listSignature extra))) t =
      freeClass (∅ : Set (Equation.{0,0,0} (listSignature extra))) r ↔ t = r := by
  constructor
  · intro h
    have hmodel : Models (termAlgebra (listSignature extra) genera)
      (∅ : Set (Equation.{0,0,0} (listSignature extra))) := by
      intro e he; exact False.elim he
    have he := congrArg ((freeEvaluation (∅ : Set (Equation.{0,0,0} (listSignature extra)))
      (termAlgebra (listSignature extra) genera) hmodel (fun _ x => .var x)).map s) h
    change eval (termAlgebra (listSignature extra) genera) (fun _ x => .var x) t =
      eval (termAlgebra (listSignature extra) genera) (fun _ x => .var x) r at he
    have hi : ∀ (s : ListSort) (u : Term (listSignature extra) genera s),
        eval (termAlgebra (listSignature extra) genera) (fun _ x => .var x) u = u := by
      intro s u
      induction u with
      | var x => rfl
      | app f ts ih =>
        change Term.app f (fun i => eval (termAlgebra (listSignature extra) genera)
          (fun _ x => .var x) (ts i)) = Term.app f ts
        exact congrArg (Term.app f) (funext ih)
    rw [hi,hi] at he
    exact he
  · rintro rfl
    rfl

end MathLibrary.UniversalAlgebra.ManySorted.SortedListTerms
