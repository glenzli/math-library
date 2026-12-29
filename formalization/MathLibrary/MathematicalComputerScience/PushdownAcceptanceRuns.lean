import MathLibrary.MathematicalComputerScience.PushdownAcceptanceMarkers

/-! Inverting real runs in the bottom-marker machine. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {T Q Γ : Type} [DecidableEq T] [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]
variable (p : PushdownMachine T Q Γ) (allowed : Q → Option Γ → Bool) (sweep : Bool)

theorem wrapped_pushdown_setup_only (word : List T) {target : PushdownConfig T (AcceptanceState Q) (Option Γ)}
    (move : (machineWithBottom p allowed sweep).Step ⟨acceptanceSetup,word,[none]⟩ target) :
    target = markedAcceptanceConfig ⟨p.initial,word,[p.initialSymbol]⟩ := by
  obtain ⟨rule,present,pending,tail,sourceEq,targetEq⟩ := move
  rcases machine_with_bottom_rule_cases p allowed sweep present with
    rfl | ⟨old,_,rfl⟩ | ⟨q,top,_,rfl⟩ | ⟨top,_,rfl⟩
  · have sameInput : word = pending := congrArg PushdownConfig.unread sourceEq
    have sameStack : [none] = none :: tail := congrArg PushdownConfig.stack sourceEq
    have done : tail = [] := (List.cons.inj sameStack).2.symm
    subst pending
    subst tail
    exact targetEq
  · have impossible : acceptanceSetup = acceptanceWork old.sourceState := congrArg PushdownConfig.state sourceEq
    cases impossible
  · have impossible : acceptanceSetup = acceptanceWork q := congrArg PushdownConfig.state sourceEq
    cases impossible
  · have impossible : acceptanceSetup (Q := Q) = acceptanceExit := congrArg PushdownConfig.state sourceEq
    cases impossible

theorem wrapped_pushdown_after_exit_step {source target : PushdownConfig T (AcceptanceState Q) (Option Γ)}
    (atExit : source.state = acceptanceExit) (move : (machineWithBottom p allowed sweep).Step source target) :
    target.state = acceptanceExit ∧ target.unread = source.unread := by
  obtain ⟨rule,present,pending,tail,sourceEq,targetEq⟩ := move
  rcases machine_with_bottom_rule_cases p allowed sweep present with
    rfl | ⟨old,_,rfl⟩ | ⟨q,top,_,rfl⟩ | ⟨top,_,rfl⟩
  · have impossible : acceptanceExit (Q := Q) = acceptanceSetup :=
      atExit.symm.trans (congrArg PushdownConfig.state sourceEq)
    cases impossible
  · have impossible : acceptanceExit = acceptanceWork old.sourceState :=
      atExit.symm.trans (congrArg PushdownConfig.state sourceEq)
    cases impossible
  · have impossible : acceptanceExit = acceptanceWork q :=
      atExit.symm.trans (congrArg PushdownConfig.state sourceEq)
    cases impossible
  · exact ⟨congrArg PushdownConfig.state targetEq,
      (congrArg PushdownConfig.unread targetEq).trans (congrArg PushdownConfig.unread sourceEq).symm⟩

theorem wrapped_pushdown_after_exit_run {source target : PushdownConfig T (AcceptanceState Q) (Option Γ)}
    (atExit : source.state = acceptanceExit) (run : (machineWithBottom p allowed sweep).Run source target) :
    target.state = acceptanceExit ∧ target.unread = source.unread := by
  induction run with
  | refl => exact ⟨atExit,rfl⟩
  | tail _ move ih =>
    have stays := wrapped_pushdown_after_exit_step p allowed sweep ih.1 move
    exact ⟨stays.1,stays.2.trans ih.2⟩

theorem wrapped_pushdown_work_step (old : PushdownConfig T Q Γ)
    {target : PushdownConfig T (AcceptanceState Q) (Option Γ)}
    (move : (machineWithBottom p allowed sweep).Step (markedAcceptanceConfig old) target) :
    (∃ next, p.Step old next ∧ target = markedAcceptanceConfig next) ∨
      (allowed old.state old.stack.head? = true ∧
        target = ⟨acceptanceExit,old.unread,markedAcceptanceStack old.stack⟩) := by
  obtain ⟨q,input,stack⟩ := old
  obtain ⟨rule,present,pending,tail,sourceEq,targetEq⟩ := move
  rcases machine_with_bottom_rule_cases p allowed sweep present with
    rfl | ⟨original,originalPresent,rfl⟩ | ⟨exitState,top,eligible,rfl⟩ | ⟨top,_,rfl⟩
  · have impossible : acceptanceWork q = acceptanceSetup := congrArg PushdownConfig.state sourceEq
    cases impossible
  · have state : acceptanceWork q = acceptanceWork original.sourceState := congrArg PushdownConfig.state sourceEq
    have qEq : q = original.sourceState := by simpa only [acceptanceWork,Option.some.injEq] using state
    have inputEq : input = original.input.toList ++ pending := congrArg PushdownConfig.unread sourceEq
    have stackEq : markedAcceptanceStack stack = some original.top :: tail := congrArg PushdownConfig.stack sourceEq
    cases stack with
    | nil =>
      have impossible : (none : Option Γ) = some original.top := (List.cons.inj stackEq).1
      cases impossible
    | cons current rest =>
      change some current :: markedAcceptanceStack rest = some original.top :: tail at stackEq
      obtain ⟨tops,restEq⟩ := List.cons.inj stackEq
      have topEq : current = original.top := Option.some.inj tops
      let next : PushdownConfig T Q Γ := ⟨original.nextState,pending,original.push ++ rest⟩
      refine Or.inl ⟨next,⟨original,originalPresent,pending,rest,?_,rfl⟩,?_⟩
      · rw [qEq,inputEq,topEq]
      · rw [targetEq,← restEq]
        simp [next,markedAcceptanceConfig,markedAcceptanceStack,liftedAcceptanceRule,List.map_append,List.append_assoc]
  · have state : acceptanceWork q = acceptanceWork exitState := congrArg PushdownConfig.state sourceEq
    have qEq : q = exitState := by simpa only [acceptanceWork,Option.some.injEq] using state
    have inputEq : input = pending := congrArg PushdownConfig.unread sourceEq
    have stackEq : markedAcceptanceStack stack = top :: tail := congrArg PushdownConfig.stack sourceEq
    obtain ⟨rest,split⟩ := marked_acceptance_stack_cons stack
    have topEq := (List.cons.inj (split.symm.trans stackEq)).1
    refine Or.inr ⟨?_,?_⟩
    · change allowed q stack.head? = true
      rwa [qEq,topEq]
    · change target = ⟨acceptanceExit,input,markedAcceptanceStack stack⟩
      rw [targetEq,inputEq,stackEq]
      rfl
  · have impossible : acceptanceWork q = acceptanceExit := congrArg PushdownConfig.state sourceEq
    cases impossible

theorem wrapped_pushdown_work_run (old : PushdownConfig T Q Γ)
    {target : PushdownConfig T (AcceptanceState Q) (Option Γ)}
    (run : (machineWithBottom p allowed sweep).Run (markedAcceptanceConfig old) target) :
    (∃ next, p.Run old next ∧ target = markedAcceptanceConfig next) ∨
      (∃ next, p.Run old next ∧ allowed next.state next.stack.head? = true ∧
        target.state = acceptanceExit ∧ target.unread = next.unread) := by
  have view {start target : PushdownConfig T (AcceptanceState Q) (Option Γ)}
      (path : (machineWithBottom p allowed sweep).Run start target) :
      ∀ first, start = markedAcceptanceConfig first →
        (∃ next, p.Run first next ∧ target = markedAcceptanceConfig next) ∨
          (∃ next, p.Run first next ∧ allowed next.state next.stack.head? = true ∧
            target.state = acceptanceExit ∧ target.unread = next.unread) := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro first equal
      exact Or.inl ⟨first,.refl,equal⟩
    | head advance rest ih =>
      intro first equal
      rw [equal] at advance
      rcases wrapped_pushdown_work_step p allowed sweep first advance with
        ⟨next,oldMove,lifted⟩ | ⟨eligible,leaves⟩
      · rcases ih next lifted with ⟨last,runs,state⟩ | ⟨last,runs,canEnter,state,unread⟩
        · exact Or.inl ⟨last,(Relation.ReflTransGen.single oldMove).trans runs,state⟩
        · exact Or.inr ⟨last,(Relation.ReflTransGen.single oldMove).trans runs,canEnter,state,unread⟩
      · have state : _ = acceptanceExit := congrArg PushdownConfig.state leaves
        have unread : _ = first.unread :=
          congrArg (fun c : PushdownConfig T (AcceptanceState Q) (Option Γ) => c.unread) leaves
        obtain ⟨stateKeep,inputKeep⟩ := wrapped_pushdown_after_exit_run p allowed sweep state rest
        exact Or.inr ⟨first,.refl,eligible,stateKeep,inputKeep.trans unread⟩
  exact view run old rfl

/-- Math Workspace anchor: h-1b5bf9312cf1d1d8 (wrapped_pushdown_initial_run). -/
theorem wrapped_pushdown_initial_run (word : List T) {target : PushdownConfig T (AcceptanceState Q) (Option Γ)}
    (run : (machineWithBottom p allowed sweep).Run ⟨acceptanceSetup,word,[none]⟩ target) :
    target = ⟨acceptanceSetup,word,[none]⟩ ∨
      (∃ next, p.Run ⟨p.initial,word,[p.initialSymbol]⟩ next ∧ target = markedAcceptanceConfig next) ∨
      (∃ next, p.Run ⟨p.initial,word,[p.initialSymbol]⟩ next ∧ allowed next.state next.stack.head? = true ∧
        target.state = acceptanceExit ∧ target.unread = next.unread) := by
  rcases Relation.ReflTransGen.cases_head run with equal | ⟨middle,first,rest⟩
  · exact Or.inl equal.symm
  · have leads := wrapped_pushdown_setup_only p allowed sweep word first
    rw [leads] at rest
    exact Or.inr (wrapped_pushdown_work_run p allowed sweep _ rest)

end MathLibrary.MathematicalComputerScience.ContextFree
