import MathLibrary.MathematicalComputerScience.ContextFreeLeftmostDerivations
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finite.Sum

/-!
# A one-state pushdown machine for a context-free grammar

A rule reads either one required letter or no input, pops one real stack
symbol, and replaces it with a word whose first letter is the new top.
Acceptance requires a finite run with both the input and stack exhausted.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u v w

structure PushdownRule (T : Type u) (Q : Type v) (Γ : Type w) where
  sourceState : Q
  input : Option T
  top : Γ
  nextState : Q
  push : List Γ
  deriving DecidableEq

/-- Math Workspace anchor: h-25a6a5ea05af84b7 (PushdownMachine). -/
structure PushdownMachine (T : Type u) (Q : Type v) (Γ : Type w) where
  initial : Q
  initialSymbol : Γ
  rules : Finset (PushdownRule T Q Γ)

structure PushdownConfig (T : Type u) (Q : Type v) (Γ : Type w) where
  state : Q
  unread : List T
  stack : List Γ

variable {T : Type u} {Q : Type v} {Γ : Type w}

/-- Math Workspace anchor: h-25a6a5ea05af84b7 (PushdownMachine.Step). -/
def PushdownMachine.Step (p : PushdownMachine T Q Γ)
    (source target : PushdownConfig T Q Γ) : Prop :=
  ∃ r ∈ p.rules, ∃ (pending : List T) (tail : List Γ),
    source = ⟨r.sourceState, r.input.toList ++ pending, r.top :: tail⟩ ∧
    target = ⟨r.nextState, pending, r.push ++ tail⟩

abbrev PushdownMachine.Run (p : PushdownMachine T Q Γ) :=
  Relation.ReflTransGen p.Step

def PushdownMachine.emptyStackLanguage (p : PushdownMachine T Q Γ) : Language T :=
  {word : List T | ∃ q : Q, p.Run ⟨p.initial,word,[p.initialSymbol]⟩ ⟨q,[],[]⟩}

def PushdownMachine.finalStateLanguage (p : PushdownMachine T Q Γ) (accept : Set Q) : Language T :=
  {word : List T | ∃ q ∈ accept, ∃ tail : List Γ, p.Run ⟨p.initial,word,[p.initialSymbol]⟩ ⟨q,[],tail⟩}

/-- Math Workspace anchor: h-25a6a5ea05af84b7 (empty stack has no step). -/
theorem empty_stack_has_no_step {p : PushdownMachine T Q Γ} {q : Q}
    {pending : List T} {target : PushdownConfig T Q Γ} :
    ¬ p.Step ⟨q,pending,[]⟩ target := by
  rintro ⟨r,_,unread,tail,eq,_⟩
  have stack := congrArg PushdownConfig.stack eq
  contradiction

variable {g : ContextFreeGrammar T}

def expandGrammarRule {N : Type} (r : ContextFreeRule T N) : PushdownRule T Unit (Symbol T N) :=
  ⟨(),none,.nonterminal r.input,(),r.output⟩

def readGrammarTerminal (g : ContextFreeGrammar T) (a : T) : PushdownRule T Unit (SententialSymbol g) :=
  ⟨(),some a,.terminal a,(),[]⟩

def grammarPushdown (g : ContextFreeGrammar T) [Fintype T] [DecidableEq T] [DecidableEq g.NT] :
    PushdownMachine T Unit (SententialSymbol g) where
  initial := ()
  initialSymbol := .nonterminal g.initial
  rules := g.rules.image expandGrammarRule ∪ Finset.univ.image (readGrammarTerminal g)

theorem grammar_pushdown_expand_step [Fintype T] [DecidableEq T] [DecidableEq g.NT]
    (r : ContextFreeRule T g.NT) (present : r ∈ g.rules) (pending : List T) (tail : List (SententialSymbol g)) :
    (grammarPushdown g).Step ⟨(),pending,.nonterminal r.input :: tail⟩ ⟨(),pending,r.output ++ tail⟩ :=
  ⟨expandGrammarRule r, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,present,rfl⟩),
    pending,tail,rfl,rfl⟩

theorem grammar_pushdown_read_step [Fintype T] [DecidableEq T] [DecidableEq g.NT]
    (a : T) (pending : List T) (tail : List (SententialSymbol g)) :
    (grammarPushdown g).Step ⟨(),a :: pending,.terminal a :: tail⟩ ⟨(),pending,tail⟩ :=
  ⟨readGrammarTerminal g a, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩),
    pending,tail,rfl,rfl⟩

theorem LeftmostCursor.pushdown_run [Fintype T] [DecidableEq T] [DecidableEq g.NT]
    {stack : List (SententialSymbol g)} {rules : List (ContextFreeRule T g.NT)} {word : List T}
    (cursor : LeftmostCursor g stack rules word) :
    (grammarPushdown g).Run ⟨(),word,stack⟩ ⟨(),[],[]⟩ := by
  induction cursor with
  | stop => exact .refl
  | emit a _ ih => exact (Relation.ReflTransGen.single (grammar_pushdown_read_step a _ _)).trans ih
  | expand input output present _ ih =>
    exact (Relation.ReflTransGen.single (grammar_pushdown_expand_step ⟨input,output⟩ present _ _)).trans ih

theorem grammar_pushdown_run_cursor [Fintype T] [DecidableEq T] [DecidableEq g.NT]
    {source : PushdownConfig T Unit (SententialSymbol g)}
    (run : (grammarPushdown g).Run source ⟨(),[],[]⟩) :
    ∃ rules, LeftmostCursor g source.stack rules source.unread := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.stop⟩
  | head step _ ih =>
    obtain ⟨rule,member,pending,tail,rfl,rfl⟩ := step
    rcases Finset.mem_union.mp member with old | terminal
    · obtain ⟨⟨a,rhs⟩,present,rfl⟩ := Finset.mem_image.mp old
      obtain ⟨rules,cursor⟩ := ih
      exact ⟨_, .expand a rhs present cursor⟩
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp terminal
      obtain ⟨rules,cursor⟩ := ih
      exact ⟨rules,.emit a cursor⟩

/-- Math Workspace anchor: h-1a132b1d1a6a52cf (grammar pushdown language). -/
theorem grammar_pushdown_language [Fintype T] [DecidableEq T] [DecidableEq g.NT] :
    (grammarPushdown g).emptyStackLanguage = g.language := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨q,run⟩
    cases q
    obtain ⟨rules,cursor⟩ := grammar_pushdown_run_cursor run
    obtain ⟨forest,_,reads⟩ := cursor.forest
    cases forest with
    | cons tree rest =>
      cases rest
      exact ⟨tree,(List.append_nil _).symm.trans reads⟩
  · rintro ⟨tree,rfl⟩
    exact ⟨(),tree.cursor.pushdown_run⟩

/-- Math Workspace anchor: h-1a132b1d1a6a52cf (grammar stack alphabet finite). -/
theorem grammar_stack_alphabet_finite [Finite T] [Finite g.NT] :
    Finite (SententialSymbol g) := by
  apply Finite.of_surjective (Sum.elim Symbol.terminal Symbol.nonterminal : T ⊕ g.NT → SententialSymbol g)
  intro symbol
  cases symbol with
  | terminal a => exact ⟨.inl a,rfl⟩
  | nonterminal a => exact ⟨.inr a,rfl⟩

end MathLibrary.MathematicalComputerScience.ContextFree
