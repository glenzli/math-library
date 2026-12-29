import MathLibrary.MathematicalComputerScience.VisibleDeterminization

/-! Concrete stacks and relation updates in the nested and two-state examples. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

/- The false labels denote c and r, the true labels d and s. -/
/-- Math Workspace anchor: h-cf43fbf39de757b3 (nestedDemoInput). -/
def nestedDemoInput : List (Letter Bool Bool Unit) :=
  [.internal (),.call false,.internal (),.call true,.ret true,.internal (),.ret false,.internal ()]

/-- Math Workspace anchor: h-5518155a516fa501 (nested_demo_heights). -/
theorem nested_demo_heights :
    (List.range 9).map (fun length => readHeight 0 (nestedDemoInput.take length)) =
      [some 0,some 0,some 1,some 1,some 2,some 1,some 1,some 0,some 0] := by
  decide

/-- Math Workspace anchor: h-5518155a516fa501 (nested_demo_saved_frames). -/
theorem nested_demo_saved_frames {Q G : Type*} (machine : VPA Bool Bool Unit Q G)
    [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G] :
    let saved := machine.nestedSummary (.internal () .nil)
    let stackAt := fun length =>
      (machine.determinize.run ⟨machine.determinize.initial,[]⟩ (nestedDemoInput.take length)).map Config.stack
    [stackAt 2,stackAt 4,stackAt 5,stackAt 7] =
      [some [(saved,false)],some [(saved,true),(saved,false)],some [(saved,false)],some []] := by
  let start := machine.summaryConfig WordParser.initial
  change [(machine.determinize.run start (nestedDemoInput.take 2)).map Config.stack,
    (machine.determinize.run start (nestedDemoInput.take 4)).map Config.stack,
    (machine.determinize.run start (nestedDemoInput.take 5)).map Config.stack,
    (machine.determinize.run start (nestedDemoInput.take 7)).map Config.stack] = _
  simp only [start,machine.determinize_prefix]
  rfl

/-- Math Workspace anchor: h-ded6a3ef6a174c84 (twoStateVisible). -/
def twoStateVisible : VPA Unit Unit Unit Bool Unit where
  onCall state _ := {(state,())}
  onReturn state _ _ := {state}
  onInternal state _ := {!state}
  initial := {false}
  final := {true}

/-- Math Workspace anchor: h-ded6a3ef6a174c84 (swapSummary). -/
def swapSummary : Summary Bool := {(false,true),(true,false)}

/-- Math Workspace anchor: h-ded6a3ef6a174c84 (twoStateDemoInput). -/
def twoStateDemoInput : List (Letter Unit Unit Unit) :=
  [.call (),.internal (),.call (),.internal (),.ret (),.ret (),.internal ()]

/-- Math Workspace anchor: h-86f902b7e610c57c (swap_summary_square). -/
theorem swap_summary_square : swapSummary.compose swapSummary = Summary.identity := by
  decide

/-- Math Workspace anchor: h-86f902b7e610c57c (two_state_wrap_keeps_relation). -/
theorem two_state_wrap_keeps_relation (inner : Summary Bool) :
    twoStateVisible.wrapSummary () () inner = inner := by
  ext pair
  rcases pair with ⟨p,q⟩
  rw [twoStateVisible.mem_wrapSummary]
  change (∃ (entry exit : Bool) (mark : Unit), (entry,mark) ∈ ({(p,())} : Finset (Bool × Unit)) ∧
    (entry,exit) ∈ inner ∧ q ∈ ({exit} : Finset Bool)) ↔ (p,q) ∈ inner
  simp

/-- Math Workspace anchor: h-86f902b7e610c57c (two_state_demo_trace). -/
theorem two_state_demo_trace :
    (List.range 8).map (fun length =>
      (twoStateVisible.determinize.run ⟨Summary.identity,[]⟩ (twoStateDemoInput.take length)).map Config.state) =
        [some Summary.identity,some Summary.identity,some swapSummary,some Summary.identity,
         some swapSummary,some Summary.identity,some Summary.identity,some swapSummary] := by
  decide

/-- Math Workspace anchor: h-86f902b7e610c57c (two_state_demo_frames). -/
theorem two_state_demo_frames :
    (List.range 8).map (fun length =>
      (twoStateVisible.determinize.run ⟨Summary.identity,[]⟩ (twoStateDemoInput.take length)).map Config.stack) =
        [some [],some [(Summary.identity,())],some [(Summary.identity,())],
         some [(swapSummary,()),(Summary.identity,())],some [(swapSummary,()),(Summary.identity,())],
         some [(Summary.identity,())],some [],some []] := by
  decide

/-- Math Workspace anchor: h-86f902b7e610c57c (two_state_demo_accepts). -/
theorem two_state_demo_accepts :
    twoStateVisible.determinize.run ⟨Summary.identity,[]⟩ twoStateDemoInput = some ⟨swapSummary,[]⟩ ∧
      twoStateVisible.accepts twoStateDemoInput := by
  let outcome := twoStateVisible.determinize.run ⟨Summary.identity,[]⟩ twoStateDemoInput
  have state := congrArg (fun states : List (Option (Summary Bool)) => states[7]?) two_state_demo_trace
  have stack := congrArg (fun rows : List (Option (List (Summary Bool × Unit))) => rows[7]?) two_state_demo_frames
  change some (outcome.map Config.state) = some (some swapSummary) at state
  change some (outcome.map Config.stack) = some (some []) at stack
  have read : outcome = some ⟨swapSummary,[]⟩ := by
    cases current : outcome with
    | none => simp [current] at state
    | some result =>
      have stateEq : result.state = swapSummary := by simpa [current] using state
      have stackEq : result.stack = [] := by simpa [current] using stack
      rcases result with ⟨control,frames⟩
      congr 1
      rw [Config.mk.injEq]
      exact ⟨stateEq,stackEq⟩
  refine ⟨read,(twoStateVisible.determinize_accepts _).mp ⟨swapSummary,read,?_⟩⟩
  decide

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
