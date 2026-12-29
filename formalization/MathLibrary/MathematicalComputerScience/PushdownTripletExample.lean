import MathLibrary.MathematicalComputerScience.PushdownTripletGrammar

/-! The four-rule, one-state machine of Exercise 9.2. -/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PushdownMachine

abbrev counterPushBottom : PushdownRule Bool Unit Bool := ⟨(),some false,false,(),[true,false]⟩
abbrev counterPushTop : PushdownRule Bool Unit Bool := ⟨(),some false,true,(),[true,true]⟩
abbrev counterPopTop : PushdownRule Bool Unit Bool := ⟨(),some true,true,(),[]⟩
abbrev counterPopBottom : PushdownRule Bool Unit Bool := ⟨(),none,false,(),[]⟩

abbrev counterMachine : PushdownMachine Bool Unit Bool where
  initial := ()
  initialSymbol := false
  rules := {counterPushBottom,counterPushTop,counterPopTop,counterPopBottom}

abbrev stateCounterVar (symbol : Bool) : PopVariable Unit Bool := some ((),symbol,())

/-- Math Workspace anchor: h-0d562ba87f7842bb (counterMachine_triplet_productions). -/
theorem counterMachine_triplet_productions :
    (tripletGrammar counterMachine).rules =
      ({⟨none,[.nonterminal (stateCounterVar false)]⟩,
        ⟨stateCounterVar false,[.terminal false,.nonterminal (stateCounterVar true),
          .nonterminal (stateCounterVar false)]⟩,
        ⟨stateCounterVar false,[]⟩,
        ⟨stateCounterVar true,[.terminal false,.nonterminal (stateCounterVar true),
          .nonterminal (stateCounterVar true)]⟩,
        ⟨stateCounterVar true,[.terminal true]⟩} : Finset (ContextFreeRule Bool (PopVariable Unit Bool))) := by
  letI : DecidableEq (Finset (ContextFreeRule Bool (tripletGrammar counterMachine).NT)) :=
    (inferInstance : DecidableEq (Finset (ContextFreeRule Bool (PopVariable Unit Bool))))
  decide

def counterStack : ℕ → List Bool
  | 0 => [false]
  | n + 1 => true :: counterStack n

inductive CounterTrace : ℕ → List Bool → Prop where
  | finish : CounterTrace 0 []
  | openSymbol {n : ℕ} {word : List Bool} :
      CounterTrace (n+1) word → CounterTrace n (false :: word)
  | closeSymbol {n : ℕ} {word : List Bool} :
      CounterTrace n word → CounterTrace (n+1) (true :: word)

theorem CounterTrace.toStackRun {n : ℕ} {word : List Bool} (trace : CounterTrace n word) :
    ∃ count, counterMachine.StackRun () (counterStack n) word count () [] := by
  induction trace with
  | finish => exact ⟨1,.step counterPopBottom (by decide) (.nil _ _)⟩
  | @openSymbol n word _ ih =>
    obtain ⟨count,run⟩ := ih
    cases n with
    | zero => exact ⟨count+1,.step counterPushBottom (by decide) run⟩
    | succ n => exact ⟨count+1,.step counterPushTop (by decide) run⟩
  | closeSymbol _ ih =>
    obtain ⟨count,run⟩ := ih
    exact ⟨count+1,.step counterPopTop (by decide) run⟩

theorem counterTrace_of_stackRun {start finish : Unit} {source final : List Bool}
    {n count : ℕ} {word : List Bool} (run : counterMachine.StackRun start source word count finish final)
    (stackEq : source = counterStack n) (empty : final = []) : CounterTrace n word := by
  induction run generalizing n with
  | nil q stack =>
    subst stack
    cases n <;> contradiction
  | @step rule member tail word count finish final rest ih =>
    change rule ∈ ({counterPushBottom,counterPushTop,counterPopTop,counterPopBottom} :
      Finset (PushdownRule Bool Unit Bool)) at member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl
    · cases n with
      | zero =>
        have tailEmpty : tail = [] := (List.cons.inj stackEq).2
        subst tail
        exact .openSymbol (ih rfl empty)
      | succ n => cases (List.cons.inj stackEq).1
    · cases n with
      | zero => cases (List.cons.inj stackEq).1
      | succ n =>
        have heq : tail = counterStack n := (List.cons.inj stackEq).2
        subst tail
        exact .openSymbol (ih rfl empty)
    · cases n with
      | zero => cases (List.cons.inj stackEq).1
      | succ n =>
        have heq : tail = counterStack n := (List.cons.inj stackEq).2
        subst tail
        exact .closeSymbol (ih rfl empty)
    · cases n with
      | zero =>
        have heq : tail = [] := (List.cons.inj stackEq).2
        subst tail
        cases rest
        exact .finish
      | succ n => cases (List.cons.inj stackEq).1

def BalancedFrom (n : ℕ) (word : List Bool) : Prop :=
  (∀ k, (word.take k).count true ≤ n + (word.take k).count false) ∧
    word.count true = n + word.count false

private theorem balancedFrom_open (n : ℕ) (word : List Bool) :
    BalancedFrom n (false :: word) ↔ BalancedFrom (n+1) word := by
  constructor
  · rintro ⟨prefixes,whole⟩
    refine ⟨fun k => ?_,?_⟩
    · have previous := prefixes (k+1)
      simp at previous
      omega
    · simp at whole
      omega
  · rintro ⟨prefixes,whole⟩
    refine ⟨?_,?_⟩
    · intro k
      cases k with
      | zero => simp
      | succ k =>
        have previous := prefixes k
        simp
        omega
    · simp
      omega

private theorem balancedFrom_close (n : ℕ) (word : List Bool) :
    BalancedFrom (n+1) (true :: word) ↔ BalancedFrom n word := by
  constructor
  · rintro ⟨prefixes,whole⟩
    refine ⟨fun k => ?_,?_⟩
    · have previous := prefixes (k+1)
      simp at previous
      omega
    · simp at whole
      omega
  · rintro ⟨prefixes,whole⟩
    refine ⟨?_,?_⟩
    · intro k
      cases k with
      | zero => simp
      | succ k =>
        have previous := prefixes k
        simp
        omega
    · simp
      omega

theorem counterTrace_iff_balancedFrom (n : ℕ) (word : List Bool) :
    CounterTrace n word ↔ BalancedFrom n word := by
  induction word generalizing n with
  | nil =>
    constructor
    · intro trace
      cases trace
      simp [BalancedFrom]
    · rintro ⟨_,whole⟩
      have emptyHeight : n = 0 := by simpa using whole.symm
      subst n
      exact .finish
  | cons a tail ih =>
    cases a with
    | false =>
      rw [balancedFrom_open,← ih]
      exact ⟨fun trace => by cases trace; assumption,.openSymbol⟩
    | true =>
      cases n with
      | zero =>
        constructor
        · intro trace
          cases trace
        · rintro ⟨pref,_⟩
          have impossible := pref 1
          simp at impossible
      | succ n =>
        rw [balancedFrom_close,← ih]
        exact ⟨fun trace => by cases trace; assumption,.closeSymbol⟩

/-- Math Workspace anchor: h-0d562ba87f7842bb (counterMachine_emptyStack_iff). -/
theorem counterMachine_emptyStack_iff (word : List Bool) :
    word ∈ counterMachine.emptyStackLanguage ↔ BalancedFrom 0 word := by
  rw [← counterTrace_iff_balancedFrom]
  constructor
  · rintro ⟨finish,run⟩
    obtain ⟨letters,count,eq,coherent⟩ := StackRun.fromRun run
    change word = letters ++ [] at eq
    rw [List.append_nil] at eq
    subst letters
    exact counterTrace_of_stackRun coherent rfl rfl
  · intro trace
    obtain ⟨count,run⟩ := trace.toStackRun
    exact ⟨(),by simpa only [List.append_nil] using run.toRun []⟩

end MathLibrary.MathematicalComputerScience.ContextFree
