import MathLibrary.MathematicalComputerScience.PushdownStackDecomposition
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Adding a fresh bottom marker, initial step, and optional stack sweep. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {T Q Γ : Type}

abbrev AcceptanceState (Q : Type) := Option (Option Q)

abbrev acceptanceSetup : AcceptanceState Q := none
abbrev acceptanceWork (q : Q) : AcceptanceState Q := some (some q)
abbrev acceptanceExit : AcceptanceState Q := some none

def markedAcceptanceStack (stack : List Γ) : List (Option Γ) := stack.map some ++ [none]

def markedAcceptanceConfig (config : PushdownConfig T Q Γ) : PushdownConfig T (AcceptanceState Q) (Option Γ) :=
  ⟨acceptanceWork config.state,config.unread,markedAcceptanceStack config.stack⟩

theorem marked_acceptance_stack_cons (stack : List Γ) :
    ∃ tail, markedAcceptanceStack stack = stack.head? :: tail := by
  cases stack with
  | nil => exact ⟨[],rfl⟩
  | cons _ rest => exact ⟨markedAcceptanceStack rest,rfl⟩

theorem marked_acceptance_stack_nonempty (stack : List Γ) : markedAcceptanceStack stack ≠ [] := by
  obtain ⟨tail,eq⟩ := marked_acceptance_stack_cons stack
  rw [eq]
  simp

def liftedAcceptanceRule (r : PushdownRule T Q Γ) : PushdownRule T (AcceptanceState Q) (Option Γ) :=
  ⟨acceptanceWork r.sourceState,r.input,some r.top,acceptanceWork r.nextState,r.push.map some⟩

def initialAcceptanceRule (p : PushdownMachine T Q Γ) : PushdownRule T (AcceptanceState Q) (Option Γ) :=
  ⟨acceptanceSetup,none,none,acceptanceWork p.initial,[some p.initialSymbol,none]⟩

def enterAcceptanceRule (q : Q) (top : Option Γ) : PushdownRule T (AcceptanceState Q) (Option Γ) :=
  ⟨acceptanceWork q,none,top,acceptanceExit,[top]⟩

def sweepAcceptanceRule (top : Option Γ) : PushdownRule T (AcceptanceState Q) (Option Γ) :=
  ⟨acceptanceExit,none,top,acceptanceExit,[]⟩

variable [DecidableEq T] [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

def enterAcceptanceRules (allowed : Q → Option Γ → Bool) : Finset (PushdownRule T (AcceptanceState Q) (Option Γ)) :=
  (Finset.univ.filter fun pair : Q × Option Γ => allowed pair.1 pair.2 = true).image
    (fun pair => enterAcceptanceRule pair.1 pair.2)

def sweepAcceptanceRules (sweep : Bool) : Finset (PushdownRule T (AcceptanceState Q) (Option Γ)) :=
  if sweep then Finset.univ.image sweepAcceptanceRule else ∅

/-- Math Workspace anchor: h-1b5bf9312cf1d1d8 (machineWithBottom). -/
def machineWithBottom (p : PushdownMachine T Q Γ) (allowed : Q → Option Γ → Bool) (sweep : Bool) :
    PushdownMachine T (AcceptanceState Q) (Option Γ) where
  initial := acceptanceSetup
  initialSymbol := none
  rules := insert (initialAcceptanceRule p)
    (p.rules.image liftedAcceptanceRule ∪ (enterAcceptanceRules allowed ∪ sweepAcceptanceRules sweep))

variable (p : PushdownMachine T Q Γ) (allowed : Q → Option Γ → Bool) (sweep : Bool)

theorem machine_with_bottom_rule_cases {r : PushdownRule T (AcceptanceState Q) (Option Γ)}
    (present : r ∈ (machineWithBottom p allowed sweep).rules) :
    r = initialAcceptanceRule p ∨
      (∃ old ∈ p.rules, r = liftedAcceptanceRule old) ∨
      (∃ q top, allowed q top = true ∧ r = enterAcceptanceRule q top) ∨
      (∃ top, sweep = true ∧ r = sweepAcceptanceRule top) := by
  simp only [machineWithBottom,Finset.mem_insert,Finset.mem_union] at present
  rcases present with rfl | lifted | enters | sweeps
  · exact Or.inl rfl
  · obtain ⟨old,oldPresent,rfl⟩ := Finset.mem_image.mp lifted
    exact Or.inr (Or.inl ⟨old,oldPresent,rfl⟩)
  · obtain ⟨⟨q,top⟩,eligible,rfl⟩ := Finset.mem_image.mp enters
    exact Or.inr (Or.inr (Or.inl ⟨q,top,(Finset.mem_filter.mp eligible).2,rfl⟩))
  · by_cases enabled : sweep = true
    · rw [sweepAcceptanceRules,if_pos enabled] at sweeps
      obtain ⟨top,_,rfl⟩ := Finset.mem_image.mp sweeps
      exact Or.inr (Or.inr (Or.inr ⟨top,enabled,rfl⟩))
    · simp [sweepAcceptanceRules,enabled] at sweeps

theorem wrapped_pushdown_start_step (word : List T) :
    (machineWithBottom p allowed sweep).Step ⟨acceptanceSetup,word,[none]⟩
      (markedAcceptanceConfig ⟨p.initial,word,[p.initialSymbol]⟩) :=
  ⟨initialAcceptanceRule p,Finset.mem_insert_self _ _,word,[],rfl,rfl⟩

theorem wrapped_pushdown_lifts_step {source target : PushdownConfig T Q Γ}
    (step : p.Step source target) :
    (machineWithBottom p allowed sweep).Step (markedAcceptanceConfig source) (markedAcceptanceConfig target) := by
  obtain ⟨rule,present,pending,tail,rfl,rfl⟩ := step
  refine ⟨liftedAcceptanceRule rule,Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨rule,present,rfl⟩)),pending,markedAcceptanceStack tail,rfl,?_⟩
  simp [markedAcceptanceConfig,markedAcceptanceStack,liftedAcceptanceRule,List.map_append,List.append_assoc]

theorem wrapped_pushdown_lifts_run {source target : PushdownConfig T Q Γ} (run : p.Run source target) :
    (machineWithBottom p allowed sweep).Run (markedAcceptanceConfig source) (markedAcceptanceConfig target) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (wrapped_pushdown_lifts_step p allowed sweep step)

theorem wrapped_pushdown_enters_exit (old : PushdownConfig T Q Γ)
    (eligible : allowed old.state old.stack.head? = true) :
    (machineWithBottom p allowed sweep).Step (markedAcceptanceConfig old)
      ⟨acceptanceExit,old.unread,markedAcceptanceStack old.stack⟩ := by
  obtain ⟨tail,split⟩ := marked_acceptance_stack_cons old.stack
  have member : enterAcceptanceRule (T := T) old.state old.stack.head? ∈ enterAcceptanceRules allowed :=
    Finset.mem_image.mpr ⟨(old.state,old.stack.head?),Finset.mem_filter.mpr ⟨Finset.mem_univ _,eligible⟩,rfl⟩
  refine ⟨enterAcceptanceRule old.state old.stack.head?,Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_union_left _ member)),old.unread,tail,?_,?_⟩
  · unfold markedAcceptanceConfig
    rw [split]
    rfl
  · rw [split]
    rfl

theorem wrapped_pushdown_sweeps_stack (enabled : sweep = true) (unread : List T) (stack : List (Option Γ)) :
    (machineWithBottom p allowed sweep).Run ⟨acceptanceExit,unread,stack⟩ ⟨acceptanceExit,unread,[]⟩ := by
  induction stack with
  | nil => exact .refl
  | cons top tail ih =>
    have member : sweepAcceptanceRule (T := T) (Q := Q) top ∈ sweepAcceptanceRules sweep := by
      rw [sweepAcceptanceRules,if_pos enabled]
      exact Finset.mem_image.mpr ⟨top,Finset.mem_univ _,rfl⟩
    exact (Relation.ReflTransGen.single
      ⟨sweepAcceptanceRule top,Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_right _ member)),unread,tail,rfl,rfl⟩).trans ih

end MathLibrary.MathematicalComputerScience.ContextFree
