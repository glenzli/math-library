import MathLibrary.ModelTheory.GraphNeighborhoods
import Mathlib.Tactic.FinCases

/-!
# Concrete first-order evaluations

The same binary-relation language can describe a path or an order. Quantifier
order and the scope of a bound variable change which witnesses are required.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u

@[implicit_reducible] private def relationStructure {V : Type u} (R : V → V → Prop) : Language.graph.Structure V where
  RelMap | .adj => fun x => R (x 0) (x 1)

private def holdsIn {L : Language} {V : Type u} (str : L.Structure V) (φ : L.Sentence) : Prop :=
  letI := str
  V ⊨ φ

private def pathRelation (a b : Fin 3) : Prop := a.val+1 = b.val ∨ b.val+1 = a.val

private def twoBoundTerms (i : Fin 2) : Language.graph.Term (Empty ⊕ Fin 2) := .var (Sum.inr i)

/-- For every point, some outgoing target exists. -/
def allHaveSuccessors : Language.graph.Sentence :=
  ((adj.boundedFormula₂ (twoBoundTerms 0) (twoBoundTerms 1)).ex).all

/-- Some target is reached from every other point. Equality at the target is allowed. -/
def commonTargetAllowingSelf : Language.graph.Sentence :=
  (((BoundedFormula.equal (twoBoundTerms 1) (twoBoundTerms 0)) ⊔
      (adj.boundedFormula₂ (twoBoundTerms 1) (twoBoundTerms 0))).all).ex

/-- Some target is reached from every point, including the target itself. -/
def commonTargetWithoutEquality : Language.graph.Sentence :=
  ((adj.boundedFormula₂ (twoBoundTerms 1) (twoBoundTerms 0)).all).ex

private theorem realize_allHaveSuccessors {V : Type u} (R : V → V → Prop) :
    holdsIn (relationStructure R) allHaveSuccessors ↔ ∀ a : V, ∃ b : V, R a b := by
  letI := relationStructure R
  change V ⊨ allHaveSuccessors ↔ _
  simp only [allHaveSuccessors, twoBoundTerms, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Fin.snoc]
  rfl

private theorem realize_commonTargetAllowingSelf {V : Type u} (R : V → V → Prop) :
    holdsIn (relationStructure R) commonTargetAllowingSelf ↔ ∃ b : V, ∀ a : V, a = b ∨ R a b := by
  letI := relationStructure R
  change V ⊨ commonTargetAllowingSelf ↔ _
  simp only [commonTargetAllowingSelf, twoBoundTerms, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_sup,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr, Fin.snoc]
  rfl

private theorem realize_commonTargetWithoutEquality {V : Type u} (R : V → V → Prop) :
    holdsIn (relationStructure R) commonTargetWithoutEquality ↔ ∃ b : V, ∀ a : V, R a b := by
  letI := relationStructure R
  change V ⊨ commonTargetWithoutEquality ↔ _
  simp only [commonTargetWithoutEquality, twoBoundTerms, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Fin.snoc]
  rfl

/-- Math Workspace anchor: h-b29c28830471de8c (Outgoing targets in four structures).
The outgoing-target formula is true on the three-point path and in the
natural order, but false on a finite order with a last point or a loopless singleton. -/
theorem outgoing_target_evaluations :
    holdsIn (relationStructure pathRelation) allHaveSuccessors ∧
      ¬ holdsIn (relationStructure ((· < ·) : Fin 3 → Fin 3 → Prop)) allHaveSuccessors ∧
      ¬ holdsIn (relationStructure (fun _ _ : Unit => False)) allHaveSuccessors ∧
      holdsIn (relationStructure ((· < ·) : ℕ → ℕ → Prop)) allHaveSuccessors ∧
      holdsIn (relationStructure (fun _ _ : Unit => True)) allHaveSuccessors := by
  simp only [realize_allHaveSuccessors]
  refine ⟨?_,?_,?_,fun a => ⟨a+1,Nat.lt_succ_self a⟩,fun a => ⟨a,trivial⟩⟩
  · change ∀ a : Fin 3, ∃ b : Fin 3, a.val+1 = b.val ∨ b.val+1 = a.val
    decide
  · rintro h
    obtain ⟨b,hb⟩ := h 2
    have lt := b.isLt
    change 2 < b.val at hb
    omega
  · exact fun h => (h ()).elim fun _ h => h

private theorem commonTargetWithoutEquality_false_if_loopless {V : Type u} (R : V → V → Prop)
    (noLoop : ∀ a, ¬ R a a) : ¬ holdsIn (relationStructure R) commonTargetWithoutEquality := by
  rw [realize_commonTargetWithoutEquality]
  rintro ⟨b,all⟩
  exact noLoop b (all b)

/-- Math Workspace anchor: h-0db932500353163d (Common targets and quantifier order).
In the three structures, the common target exists with equality exactly for
the finite path and finite order. Without equality it exists in none of them. -/
theorem common_target_evaluations :
    holdsIn (relationStructure pathRelation) commonTargetAllowingSelf ∧
      holdsIn (relationStructure ((· < ·) : Fin 3 → Fin 3 → Prop)) commonTargetAllowingSelf ∧
      ¬ holdsIn (relationStructure ((· < ·) : ℕ → ℕ → Prop)) commonTargetAllowingSelf ∧
      ¬ holdsIn (relationStructure pathRelation) commonTargetWithoutEquality ∧
      ¬ holdsIn (relationStructure ((· < ·) : Fin 3 → Fin 3 → Prop)) commonTargetWithoutEquality ∧
      ¬ holdsIn (relationStructure ((· < ·) : ℕ → ℕ → Prop)) commonTargetWithoutEquality ∧
      ¬ (∀ {V : Type} (R : V → V → Prop), holdsIn (relationStructure R) allHaveSuccessors →
        holdsIn (relationStructure R) commonTargetAllowingSelf) ∧
      ¬ (∀ {V : Type} (R : V → V → Prop), holdsIn (relationStructure R) commonTargetAllowingSelf →
        holdsIn (relationStructure R) allHaveSuccessors) := by
  have onPath : holdsIn (relationStructure pathRelation) commonTargetAllowingSelf := by
    rw [realize_commonTargetAllowingSelf]
    change ∃ b : Fin 3, ∀ a : Fin 3, a = b ∨ a.val+1 = b.val ∨ b.val+1 = a.val
    decide
  have onFiniteOrder : holdsIn (relationStructure ((· < ·) : Fin 3 → Fin 3 → Prop))
      commonTargetAllowingSelf := by
    rw [realize_commonTargetAllowingSelf]
    decide
  have notOnNat : ¬ holdsIn (relationStructure ((· < ·) : ℕ → ℕ → Prop)) commonTargetAllowingSelf := by
    rw [realize_commonTargetAllowingSelf]
    rintro ⟨b,all⟩
    rcases all (b+1) with equal | less <;> omega
  exact ⟨onPath,onFiniteOrder,notOnNat,
    commonTargetWithoutEquality_false_if_loopless pathRelation (fun a h => by
      change a.val+1 = a.val ∨ a.val+1 = a.val at h
      omega),
    commonTargetWithoutEquality_false_if_loopless _ (fun a => lt_irrefl (a : Fin 3)),
    commonTargetWithoutEquality_false_if_loopless _ (fun a => lt_irrefl (a : ℕ)),
    fun implication => notOnNat (implication _ outgoing_target_evaluations.2.2.2.1),
    fun implication => outgoing_target_evaluations.2.1 (implication _ onFiniteOrder)⟩

private inductive ScopeFunction : ℕ → Type
  | constant : ScopeFunction 0
  | unary : ScopeFunction 1

private def scopeLanguage : Language := ⟨ScopeFunction, fun _ => Empty⟩

private def step (x : Fin 3) : Fin 3 := if x = 0 then 1 else 2

private local instance scopeStructure : scopeLanguage.Structure (Fin 3) where
  funMap
    | .constant => fun _ => 0
    | .unary => fun v => step (v 0)
  RelMap {_} r _ := Empty.elim r

private def applyUnary {α : Type u} (t : scopeLanguage.Term α) : scopeLanguage.Term α :=
  .func ScopeFunction.unary ![t]

private def scopeConstant {α : Type u} : scopeLanguage.Term α :=
  Constants.term (L := scopeLanguage) ScopeFunction.constant

private def scopeTheta : scopeLanguage.Formula Unit :=
  let free : scopeLanguage.Term Unit := .var ()
  let bound : scopeLanguage.Term (Unit ⊕ Fin 1) := .var (Sum.inr 0)
  (applyUnary free).equal free ⊓
    (BoundedFormula.equal (applyUnary bound) (applyUnary scopeConstant)).ex

private def scopePsi : scopeLanguage.Sentence :=
  let bound : scopeLanguage.Term (Empty ⊕ Fin 1) := .var (Sum.inr 0)
  ((BoundedFormula.equal (applyUnary bound) bound) ⊓
    (BoundedFormula.equal (applyUnary bound) (applyUnary scopeConstant))).ex

/-- Math Workspace anchor: h-9b5ba37ef05d3ac7 (Scope of a bound variable).
The inner quantifier in the first formula shadows the variable only within
its own scope. A shared bound variable in the second formula has no witness. -/
theorem bound_variable_scope_example :
    scopeTheta.freeVarFinset = {()} ∧ scopePsi.freeVarFinset = ∅ ∧
      (∀ value : Unit → Fin 3, scopeTheta.Realize value ↔ value () = 2) ∧
      ¬ (Fin 3 ⊨ scopePsi) := by
  refine ⟨?_, Finset.eq_empty_of_isEmpty _, ?_, ?_⟩
  · simp [scopeTheta, Term.equal, Term.bdEqual, applyUnary, scopeConstant, Constants.term,
      Min.min, BoundedFormula.not, BoundedFormula.ex, Bot.bot, Term.varFinsetLeft]
  · intro values
    simp only [scopeTheta, Formula.realize_inf, Formula.realize_equal]
    simp only [Formula.Realize, BoundedFormula.realize_ex, Fin.snoc_zero]
    change (step (values ()) = values () ∧ ∃ b : Fin 3, step b = step 0) ↔ values () = 2
    have right : ∃ b : Fin 3, step b = step 0 := ⟨0,rfl⟩
    simp only [right, and_true]
    generalize value_eq : values () = n
    fin_cases n <;> decide
  · simp only [scopePsi, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, Fin.snoc_zero]
    change ¬ ∃ b : Fin 3, step b = b ∧ step b = step 0
    unfold step
    decide

private def threePath : SimpleGraph (Fin 3) where
  Adj := pathRelation
  symm := by
    intro a b h
    exact h.symm
  loopless := ⟨fun a h => by
    change a.val+1 = a.val ∨ a.val+1 = a.val at h
    omega⟩

private abbrev PointedPath := Language.graph[[Unit]]

@[implicit_reducible] private def pathWithConstant (c : Fin 3) : PointedPath.Structure (Fin 3) :=
  @Language.withConstantsStructure Language.graph (Fin 3) threePath.structure Unit
    (constantsOn.structure (fun _ => c))

private def exchangePathEndpoints :
    @Language.Equiv PointedPath (Fin 3) (Fin 3) (pathWithConstant 0) (pathWithConstant 2) := by
  refine @Language.Equiv.mk PointedPath (Fin 3) (Fin 3) (pathWithConstant 0)
    (pathWithConstant 2) (Equiv.swap 0 2) ?_ ?_
  · intro n f _
    rcases f with graphSymbol | named
    · exact isEmptyElim graphSymbol
    · cases n with
      | zero => change Equiv.swap (0 : Fin 3) 2 0 = 2; decide
      | succ n => exact isEmptyElim named
  · intro n r x
    rcases r with graphSymbol | named
    · cases graphSymbol
      change pathRelation (Equiv.swap 0 2 (x 0)) (Equiv.swap 0 2 (x 1)) ↔ pathRelation (x 0) (x 1)
      generalize a_eq : x 0 = a
      generalize b_eq : x 1 = b
      unfold pathRelation
      fin_cases a <;> fin_cases b <;> decide
    · exact isEmptyElim named

/-- The designated point has at least two distinct neighbors. -/
noncomputable def namedPathHasTwoNeighbors : PointedPath.Sentence :=
  atLeastNeighborsFormula (Sum.inl adj) (Language.graph.con ()).term 2

private theorem realize_namedPathHasTwoNeighbors (c : Fin 3) :
    holdsIn (pathWithConstant c) namedPathHasTwoNeighbors ↔
      Nonempty (Fin 2 ↪ threePath.neighborSet c) := by
  letI := pathWithConstant c
  change (Fin 3 ⊨ namedPathHasTwoNeighbors) ↔ _
  rw [Sentence.Realize]
  have sem := realize_atLeastNeighborsFormula threePath
    (L := PointedPath) (Sum.inl adj) (fun _ _ => Iff.rfl)
      ((Language.graph.con ()).term : PointedPath.Term Empty) 2
      (@default (Empty → Fin 3) Unique.instInhabited)
  simpa only [namedPathHasTwoNeighbors, Term.realize_constants] using sem

/-- Math Workspace anchor: h-640b76dc6fe1a491 (A named point in a path).
Exchanging the endpoints is an isomorphism of the two endpoint-designated
paths. The middle-designated path has a different first-order sentence. -/
theorem pointed_path_endpoints_and_middle :
    Nonempty (@Language.Equiv PointedPath (Fin 3) (Fin 3) (pathWithConstant 0) (pathWithConstant 2)) ∧
      ¬ holdsIn (pathWithConstant 0) namedPathHasTwoNeighbors ∧
      holdsIn (pathWithConstant 1) namedPathHasTwoNeighbors := by
  refine ⟨⟨exchangePathEndpoints⟩, ?_, ?_⟩
  · rw [realize_namedPathHasTwoNeighbors]
    rintro ⟨f⟩
    have only (x : threePath.neighborSet (0 : Fin 3)) : x.val = 1 := by
      have hx := x.property
      change 0+1 = x.val.val ∨ x.val.val+1 = 0 at hx
      apply Fin.ext
      change x.val.val = 1
      omega
    have impossible := f.injective (Subtype.ext ((only (f 0)).trans (only (f 1)).symm))
    exact (by decide : (0 : Fin 2) ≠ 1) impossible
  · rw [realize_namedPathHasTwoNeighbors]
    let neighbors : Fin 2 → threePath.neighborSet (1 : Fin 3) :=
      ![⟨0, Or.inr rfl⟩, ⟨2, Or.inl rfl⟩]
    refine ⟨⟨neighbors, ?_⟩⟩
    intro a b equal
    have underlying := congrArg Subtype.val equal
    fin_cases a <;> fin_cases b
    · rfl
    · change (0 : Fin 3) = 2 at underlying
      exact ((by decide : (0 : Fin 3) ≠ 2) underlying).elim
    · change (2 : Fin 3) = 0 at underlying
      exact ((by decide : (2 : Fin 3) ≠ 0) underlying).elim
    · rfl

end MathLibrary.ModelTheory
