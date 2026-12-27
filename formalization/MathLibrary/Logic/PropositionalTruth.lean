import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic

namespace MathLibrary.Logic.PropositionalTruth

universe u

/-- The full propositional syntax, including truth, falsum, negation and implication. -/
inductive Formula (Atom : Type u) : Type u where
  | atom : Atom → Formula Atom
  | top : Formula Atom
  | bot : Formula Atom
  | neg : Formula Atom → Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | disj : Formula Atom → Formula Atom → Formula Atom
  | impl : Formula Atom → Formula Atom → Formula Atom
  deriving DecidableEq

variable {Atom : Type u}

/-- The truth tables of all primitive connectives. -/
def eval (v : Atom → Bool) : Formula Atom → Bool
  | .atom x => v x
  | .top => true
  | .bot => false
  | .neg A => !eval v A
  | .conj A B => eval v A && eval v B
  | .disj A B => eval v A || eval v B
  | .impl A B => !eval v A || eval v B

section FiniteTable
variable [DecidableEq Atom]

/-- The finite set of distinct atoms actually occurring in a formula. -/
def vars : Formula Atom → Finset Atom
  | .atom x => {x}
  | .top | .bot => ∅
  | .neg A => vars A
  | .conj A B | .disj A B | .impl A B => vars A ∪ vars B

private theorem eval_agree {S : Finset Atom} (A : Formula Atom) (hS : vars A ⊆ S)
    (v w : Atom → Bool) (h : ∀ x ∈ S, v x = w x) : eval v A = eval w A := by
  induction A with
  | atom x => exact h x (hS (by simp [vars]))
  | top => rfl
  | bot => rfl
  | neg A ih =>
    simp only [eval]
    rw [ih hS]
  | conj A B ihA ihB =>
    simp only [eval]
    rw [ihA (fun x hx => hS (Finset.mem_union.mpr (Or.inl hx))),
      ihB (fun x hx => hS (Finset.mem_union.mpr (Or.inr hx)))]
  | disj A B ihA ihB =>
    simp only [eval]
    rw [ihA (fun x hx => hS (Finset.mem_union.mpr (Or.inl hx))),
      ihB (fun x hx => hS (Finset.mem_union.mpr (Or.inr hx)))]
  | impl A B ihA ihB =>
    simp only [eval]
    rw [ihA (fun x hx => hS (Finset.mem_union.mpr (Or.inl hx))),
      ihB (fun x hx => hS (Finset.mem_union.mpr (Or.inr hx)))]

/-- A truth-table row extends by choosing false outside its finite domain. -/
def extend (S : Finset Atom) (row : ↥S → Bool) (x : Atom) : Bool :=
  if hx : x ∈ S then row ⟨x, hx⟩ else false

/-- Restriction of an arbitrary full valuation to the finite row domain. -/
def restrict (S : Finset Atom) (v : Atom → Bool) : ↥S → Bool :=
  fun x => v x

/-- The table is indexed by all functions on the finite subtype, one per row. -/
def tableValue (A : Formula Atom) (S : Finset Atom) (row : ↥S → Bool) : Bool :=
  eval (extend S row) A

private theorem restrict_extend (S : Finset Atom) (row : ↥S → Bool) :
    restrict S (extend S row) = row := by
  funext x
  simp [restrict, extend, x.property]

/-- Math Workspace anchor: h-33b30b645666b006
Finite truth tables: agreement on a support set, exactly the stated number of
rows, extension of all rows, coverage of all valuations, and the empty-domain case. -/
theorem finite_truth_table (A : Formula Atom) (S : Finset Atom) (hS : vars A ⊆ S) :
    (∀ v w : Atom → Bool, (∀ x ∈ S, v x = w x) → eval v A = eval w A) ∧
    Fintype.card (↥S → Bool) = 2 ^ S.card ∧
    (∀ row : ↥S → Bool, restrict S (extend S row) = row) ∧
    (∀ v : Atom → Bool, tableValue A S (restrict S v) = eval v A) ∧
    (S = ∅ → Fintype.card (↥S → Bool) = 1) := by
  have hcard : Fintype.card (↥S → Bool) = 2 ^ S.card := by
    rw [Fintype.card_pi]
    simp
  refine ⟨fun v w h => eval_agree A hS v w h, hcard, restrict_extend S, ?_, ?_⟩
  · intro v
    unfold tableValue
    apply eval_agree A hS
    intro x hx
    simp [extend, restrict, hx]
  · intro hempty
    rw [hcard, hempty]
    simp

end FiniteTable

/-- Precisely the syntactic sublanguage in which the text defines duality. -/
def ImpFree : Formula Atom → Prop
  | .atom _ | .top | .bot => True
  | .neg A => ImpFree A
  | .conj A B | .disj A B => ImpFree A ∧ ImpFree B
  | .impl _ _ => False

/-- Swap conjunction/disjunction and truth/falsum, preserving atoms and negations.
An implication node is excluded by the explicitly indexed proof of ImpFree. -/
def dual : (A : Formula Atom) → ImpFree A → Formula Atom
  | .atom x, _ => .atom x
  | .top, _ => .bot
  | .bot, _ => .top
  | .neg A, h => .neg (dual A h)
  | .conj A B, h => .disj (dual A h.1) (dual B h.2)
  | .disj A B, h => .conj (dual A h.1) (dual B h.2)
  | .impl _ _, h => False.elim h

/-- Flip the valuation at every atom, not at the level of the whole formula. -/
def complement (v : Atom → Bool) : Atom → Bool := fun x => !v x

theorem complement_involutive (v : Atom → Bool) : complement (complement v) = v := by
  funext x
  simp [complement]

/-- The basic syntax-level dual-evaluation identity. -/
private theorem dual_eval (A : Formula Atom) (hA : ImpFree A) (v : Atom → Bool) :
    eval v (dual A hA) = !eval (complement v) A := by
  induction A with
  | atom x => simp [dual, eval, complement]
  | top => rfl
  | bot => rfl
  | neg A ih =>
    simp only [dual, eval]
    rw [ih hA]
  | conj A B ihA ihB =>
    change (eval v (dual A hA.1) || eval v (dual B hA.2)) =
      !(eval (complement v) A && eval (complement v) B)
    rw [ihA hA.1, ihB hA.2]
    cases eval (complement v) A <;> cases eval (complement v) B <;> rfl
  | disj A B ihA ihB =>
    change (eval v (dual A hA.1) && eval v (dual B hA.2)) =
      !(eval (complement v) A || eval (complement v) B)
    rw [ihA hA.1, ihB hA.2]
    cases eval (complement v) A <;> cases eval (complement v) B <;> rfl
  | impl A B ihA ihB => exact False.elim hA

/-- Truth under each possible valuation. -/
def Taut (A : Formula Atom) : Prop :=
  ∀ v : Atom → Bool, eval v A = true

/-- The absence of a satisfying assignment. -/
def Unsat (A : Formula Atom) : Prop :=
  ¬ ∃ v : Atom → Bool, eval v A = true

/-- Evaluations agree for every full valuation. -/
def SemEquiv (A B : Formula Atom) : Prop :=
  ∀ v : Atom → Bool, eval v A = eval v B

private theorem unsat_iff_all_false (A : Formula Atom) :
    Unsat A ↔ ∀ v : Atom → Bool, eval v A = false := by
  constructor
  · intro h v
    cases hv : eval v A with
    | false => rfl
    | true => exact False.elim (h ⟨v, hv⟩)
  · rintro h ⟨v, hv⟩
    rw [h v] at hv
    contradiction

/-- Math Workspace anchor: h-ffe367fcea2cac21
The duality evaluation principle and both satisfiability exchanges for an
individual implication-free formula. -/
theorem duality (A : Formula Atom) (hA : ImpFree A) :
    (∀ v : Atom → Bool, eval v (dual A hA) = !eval (complement v) A) ∧
    (Taut A ↔ Unsat (dual A hA)) ∧
    (Unsat A ↔ Taut (dual A hA)) := by
  refine ⟨dual_eval A hA, ?_, ?_⟩
  · rw [unsat_iff_all_false]
    constructor
    · intro h v
      rw [dual_eval A hA v, h (complement v)]
      rfl
    · intro h v
      have hv := h (complement v)
      rw [dual_eval A hA, complement_involutive] at hv
      cases he : eval v A <;> simp_all
  · rw [unsat_iff_all_false]
    constructor
    · intro h v
      rw [dual_eval A hA v, h (complement v)]
      rfl
    · intro h v
      have hv := h (complement v)
      rw [dual_eval A hA, complement_involutive] at hv
      cases he : eval v A <;> simp_all
/-- Math Workspace anchor: h-ffe367fcea2cac21
For two implication-free formulas, semantic equivalence holds exactly when their
duals are semantically equivalent. -/
theorem duality_equiv (A B : Formula Atom) (hA : ImpFree A) (hB : ImpFree B) :
    SemEquiv A B ↔ SemEquiv (dual A hA) (dual B hB) := by
  constructor
  · intro h v
    rw [dual_eval A hA, dual_eval B hB, h (complement v)]
  · intro h v
    have hv := h (complement v)
    rw [dual_eval A hA, dual_eval B hB, complement_involutive] at hv
    cases ha : eval v A <;> cases hb : eval v B <;> simp_all

section LineProof

/-- A next line is a permitted premise or follows by modus ponens from two
formulas already in the preceding lines. -/
def Step (Γ : Finset (Formula Atom)) (prev : List (Formula Atom)) (C : Formula Atom) : Prop :=
  C ∈ Γ ∨ ∃ A, A ∈ prev ∧ Formula.impl A C ∈ prev

/-- The finite line-based deduction system with a single rule. -/
inductive LineProof (Γ : Finset (Formula Atom)) : List (Formula Atom) → Prop where
  | nil : LineProof Γ []
  | snoc {prev : List (Formula Atom)} {C : Formula Atom} :
      LineProof Γ prev → Step Γ prev C → LineProof Γ (prev ++ [C])

/-- Semantic consequence for the permitted finite formula set. -/
def Entails (Γ : Finset (Formula Atom)) (C : Formula Atom) : Prop :=
  ∀ v : Atom → Bool, (∀ A ∈ Γ, eval v A = true) → eval v C = true

private theorem modus_ponens (v : Atom → Bool) (A B : Formula Atom)
    (ha : eval v A = true) (hab : eval v (.impl A B) = true) :
    eval v B = true := by
  change (!eval v A || eval v B) = true at hab
  rw [ha] at hab
  simpa using hab

private theorem all_lines_true {Γ : Finset (Formula Atom)} {L : List (Formula Atom)}
    (p : LineProof Γ L) (v : Atom → Bool) (h : ∀ A ∈ Γ, eval v A = true) :
    ∀ C ∈ L, eval v C = true := by
  induction p with
  | nil => simp
  | snoc p step ih =>
    intro C hc
    rcases List.mem_append.mp hc with hp | hs
    · exact ih _ hp
    · simp only [List.mem_singleton] at hs
      subst C
      rcases step with hp | ⟨A, ha, hab⟩
      · exact h _ hp
      · exact modus_ponens v _ _ (ih _ ha) (ih _ hab)

/-- Math Workspace anchor: h-b91ffc96a9fb9712
Soundness of the nonempty line-by-line modus ponens proof system. -/
theorem lineproof_sound {Γ : Finset (Formula Atom)} {L : List (Formula Atom)}
    (p : LineProof Γ L) (hL : L ≠ []) : Entails Γ (L.getLast hL) := by
  intro v hv
  exact all_lines_true p v hv _ (List.getLast_mem hL)

end LineProof

end MathLibrary.Logic.PropositionalTruth
