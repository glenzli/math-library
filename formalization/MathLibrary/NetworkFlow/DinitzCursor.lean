import MathLibrary.NetworkFlow.ResidualAdjacencyStorage

/-! # Persistent current arcs and the Dinitz search stack -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.DinitzCursor

variable {n m : Nat}

/-- Filter the precomputed labelled rows once at the beginning of a phase. -/
def layerRows (rows : IndexedNetwork.Rows n m) (keep : ResidualLabel m → Bool) :
    IndexedNetwork.Rows n m :=
  Vector.ofFn fun v => (rows.get v).filter keep

theorem mem_layerRows (G : IndexedNetwork n m) (keep : ResidualLabel m → Bool)
    (v : Fin n) (a : ResidualLabel m) :
    a ∈ (layerRows G.preprocess.1 keep).get v ↔
      G.network.cost_residual_network.tail a = v ∧ keep a = true := by
  have computed : (layerRows G.preprocess.1 keep).get v = (G.preprocess.1.get v).filter keep := by
    simp [layerRows, Vector.get]
  rw [computed, List.mem_filter, G.mem_preprocess_row]

/-- A current arc is the head of the unexamined suffix of that vertex's old layer row. -/
structure Cursor (n m : Nat) where
  rows : IndexedNetwork.Rows n m
  dead : Vector Bool n
  stack : List (ResidualLabel m)

def initial (rows : IndexedNetwork.Rows n m) : Cursor n m :=
  ⟨rows, Vector.replicate n false, []⟩

/-- Successful searches restart with the same row cursors and dead marks. -/
def restart (state : Cursor n m) : Cursor n m :=
  { state with stack := [] }

def current (G : IndexedNetwork n m) (source : Fin n) : List (ResidualLabel m) → Fin n
  | [] => source
  | a :: _ => G.network.cost_residual_network.head a

def replaceRow (state : Cursor n m) (v : Fin n) (row : List (ResidualLabel m)) : Cursor n m :=
  { state with rows := state.rows.set v.val row v.isLt }

theorem replaceRow_get (state : Cursor n m) (v w : Fin n) (row : List (ResidualLabel m)) :
    (replaceRow state v row).rows.get w = if v = w then row else state.rows.get w := by
  by_cases equal : v = w
  · subst w
    simp [replaceRow, Vector.get]
  · have distinct : v.val ≠ w.val := fun h => equal (Fin.ext h)
    simp [replaceRow, Vector.get, distinct, equal]

def setDead (state : Cursor n m) (v : Fin n) : Cursor n m :=
  { state with dead := state.dead.set v.val true v.isLt }

theorem setDead_get (state : Cursor n m) (v w : Fin n) :
    (setDead state v).dead.get w = if v = w then true else state.dead.get w := by
  by_cases equal : v = w
  · subst w
    simp [setDead, Vector.get]
  · have distinct : v.val ≠ w.val := fun h => equal (Fin.ext h)
    simp [setDead, Vector.get, distinct, equal]

inductive Stop where
  | found
  | exhausted
  | inconsistent
  | timeout
  deriving DecidableEq, Repr

inductive Move (n m : Nat) where
  | halt (reason : Stop) (state : Cursor n m)
  | advance (state : Cursor n m)

/-- Perform one source-stack operation. Inspect a real row head. A descent retains the
parent's cursor. A failed descent pops the stack and consumes the returning arc. -/
def step (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source target : Fin n)
    (state : Cursor n m) : Move n m :=
  let v := current G source state.stack
  if v = target then
    .halt .found state
  else
    match state.rows.get v with
    | [] =>
        let marked := setDead state v
        match state.stack with
        | [] => .halt .exhausted marked
        | a :: rest =>
            let parent := G.network.cost_residual_network.tail a
            match state.rows.get parent with
            | [] => .halt .inconsistent state
            | b :: remaining =>
                if a = b then
                  .advance { replaceRow marked parent remaining with stack := rest }
                else
                  .halt .inconsistent state
    | a :: remaining =>
        if live a && !(state.dead.get (G.network.cost_residual_network.head a)) then
          .advance { state with stack := a :: state.stack }
        else
          .advance (replaceRow state v remaining)

/-- Record which branch of the actual program produced its result. -/
inductive Event (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source target : Fin n) (state : Cursor n m) : Move n m → Prop
  | found (equal : current G source state.stack = target) :
      Event G live source target state (.halt .found state)
  | exhausted (emptyRow : state.rows.get (current G source state.stack) = [])
      (emptyStack : state.stack = []) (notTarget : current G source state.stack ≠ target) :
      Event G live source target state (.halt .exhausted (setDead state (current G source state.stack)))
  | inconsistent (a : ResidualLabel m) (rest : List (ResidualLabel m))
      (stack : state.stack = a :: rest)
      (mismatch : (state.rows.get (G.network.cost_residual_network.tail a)).head? ≠ some a) :
      Event G live source target state (.halt .inconsistent state)
  | push (a : ResidualLabel m) (remaining : List (ResidualLabel m))
      (row : state.rows.get (current G source state.stack) = a :: remaining)
      (available : (live a && !(state.dead.get (G.network.cost_residual_network.head a))) = true) :
      Event G live source target state (.advance { state with stack := a :: state.stack })
  | skip (a : ResidualLabel m) (remaining : List (ResidualLabel m))
      (row : state.rows.get (current G source state.stack) = a :: remaining)
      (unavailable : (live a && !(state.dead.get (G.network.cost_residual_network.head a))) ≠ true) :
      Event G live source target state
        (.advance (replaceRow state (current G source state.stack) remaining))
  | backtrack (a : ResidualLabel m) (rest remaining : List (ResidualLabel m))
      (stack : state.stack = a :: rest)
      (emptyRow : state.rows.get (current G source state.stack) = [])
      (notTarget : current G source state.stack ≠ target)
      (parentRow : state.rows.get (G.network.cost_residual_network.tail a) = a :: remaining) :
      Event G live source target state
        (.advance { replaceRow (setDead state (current G source state.stack))
          (G.network.cost_residual_network.tail a) remaining with stack := rest })

theorem step_event (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source target : Fin n) (state : Cursor n m) :
    Event G live source target state (step G live source target state) := by
  by_cases atTarget : current G source state.stack = target
  · simpa only [step, if_pos atTarget] using Event.found (live := live) atTarget
  · cases row : state.rows.get (current G source state.stack) with
    | nil =>
        cases stack : state.stack with
        | nil =>
            rw [step, if_neg atTarget, row, stack]
            simpa only [stack] using Event.exhausted (live := live) row stack atTarget
        | cons a rest =>
            rw [step, if_neg atTarget, row, stack]
            let parent := G.network.cost_residual_network.tail a
            change Event G live source target state
              (match state.rows.get parent with
                | [] => .halt .inconsistent state
                | b :: remaining =>
                    if a = b then
                      .advance { replaceRow (setDead state (current G source (a :: rest))) parent
                        remaining with stack := rest }
                    else .halt .inconsistent state)
            cases previous : state.rows.get parent with
            | nil =>
                exact .inconsistent a rest stack (by
                  change (state.rows.get parent).head? ≠ some a
                  rw [previous]
                  simp)
            | cons b remaining =>
                by_cases same : a = b
                · subst b
                  simpa only [if_pos rfl, stack] using
                    Event.backtrack (live := live) a rest remaining stack row atTarget previous
                · have mismatch : (state.rows.get parent).head? ≠ some a := by
                    rw [previous]
                    simpa using Ne.symm same
                  change Event G live source target state
                    (if a = b then
                        .advance { replaceRow (setDead state (current G source (a :: rest))) parent
                          remaining with stack := rest }
                    else .halt .inconsistent state)
                  rw [if_neg same]
                  exact .inconsistent a rest stack mismatch
    | cons a remaining =>
        rw [step, if_neg atTarget, row]
        by_cases available : (live a && !(state.dead.get (G.network.cost_residual_network.head a))) = true
        · simpa only [if_pos available] using Event.push (target := target) a remaining row available
        · simpa only [if_neg available] using Event.skip (target := target) a remaining row available

def entries (state : Cursor n m) : Nat :=
  ∑ v : Fin n, (state.rows.get v).length

private theorem row_size (state : Cursor n m) (v : Fin n) (rest : List (ResidualLabel m))
    (a : ResidualLabel m) (currentRow : state.rows.get v = a :: rest) :
    entries (replaceRow state v rest) + 1 = entries state := by
  let before (w : Fin n) := (state.rows.get w).length
  let after (w : Fin n) := ((replaceRow state v rest).rows.get w).length
  have other : ∑ w ∈ Finset.univ.erase v, after w = ∑ w ∈ Finset.univ.erase v, before w := by
    apply Finset.sum_congr rfl
    intro w hw
    have different := (Finset.mem_erase.mp hw).1.symm
    simp [after, before, replaceRow_get, different]
  have beforeV : before v = rest.length + 1 := by simp [before, currentRow]
  have afterV : after v = rest.length := by simp [after, replaceRow_get]
  change (∑ w, after w) + 1 = ∑ w, before w
  rw [← Finset.sum_erase_add Finset.univ after (Finset.mem_univ v),
      ← Finset.sum_erase_add Finset.univ before (Finset.mem_univ v), other, afterV, beforeV]
  omega

/-- Each continuation is paid for by one forward stack step or one permanent row entry
removal. A failed pop also pays for stepping backwards by consuming its parent arc.

Math Workspace anchor: h-00ee04de348feb6c -/
theorem step_budget (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source target : Fin n) (state next : Cursor n m)
    (h : step G live source target state = .advance next) :
    2 * entries next + state.stack.length + 1 ≤ 2 * entries state + next.stack.length := by
  have event := step_event G live source target state
  rw [h] at event
  cases event with
  | push a remaining row available =>
      change 2 * entries state + state.stack.length + 1 ≤
        2 * entries state + (a :: state.stack).length
      rw [List.length_cons, Nat.add_assoc]
  | skip a remaining row unavailable =>
      have count := row_size state (current G source state.stack) remaining a row
      change 2 * entries (replaceRow state (current G source state.stack) remaining) +
        state.stack.length + 1 ≤ 2 * entries state + state.stack.length
      omega
  | backtrack a rest remaining stack emptyRow notTarget parentRow =>
      let marked := setDead state (current G source state.stack)
      let parent := G.network.cost_residual_network.tail a
      have count : entries (replaceRow marked parent remaining) + 1 = entries state :=
        row_size marked parent remaining a parentRow
      change 2 * entries (replaceRow marked parent remaining) + state.stack.length + 1 ≤
        2 * entries state + rest.length
      have length : state.stack.length = rest.length + 1 := by rw [stack, List.length_cons]
      omega

structure Run (n m : Nat) where
  reason : Stop
  cursor : Cursor n m
  moves : Nat
  work : Nat

/-- Execute the actual tests and stack updates. Charge at most twenty-four primitive operations
per step: fuel check/update, indexed reads, comparisons, writes, and list operations. -/
def run (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source target : Fin n) :
    Nat → Cursor n m → Run n m
  | 0, state => ⟨.timeout, state, 0, 1⟩
  | k + 1, state =>
      match step G live source target state with
      | .halt reason next => ⟨reason, next, 0, 24⟩
      | .advance next =>
          let result := run G live source target k next
          { result with moves := result.moves + 1, work := result.work + 24 }

private theorem halt_keeps_counts (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source target : Fin n) (state next : Cursor n m) (reason : Stop)
    (h : step G live source target state = .halt reason next) :
    entries next = entries state ∧ next.stack.length = state.stack.length ∧ reason ≠ .timeout := by
  have event := step_event G live source target state
  rw [h] at event
  cases event <;> exact ⟨rfl, rfl, by decide⟩

/-- The telescope counts the actual moves without charging a failed descent twice.

Math Workspace anchor: h-00ee04de348feb6c -/
theorem run_budget (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source target : Fin n) (fuel : Nat) (state : Cursor n m) :
    let out := run G live source target fuel state
    out.moves + 2 * entries out.cursor + state.stack.length ≤
      2 * entries state + out.cursor.stack.length ∧
    out.work ≤ 24 * (out.moves + 1) ∧ (out.reason = .timeout → out.moves = fuel) := by
  induction fuel generalizing state with
  | zero => simp [run]
  | succ fuel ih =>
      cases action : step G live source target state with
      | halt reason next =>
          have kept := halt_keeps_counts G live source target state next reason action
          simp [run, action, kept.1, kept.2.1, kept.2.2]
      | advance next =>
          let result := run G live source target fuel next
          have prior := step_budget G live source target state next action
          obtain ⟨remaining, work, stops⟩ := ih next
          change result.moves + 2 * entries result.cursor + next.stack.length ≤
            2 * entries next + result.cursor.stack.length at remaining
          change result.work ≤ 24 * (result.moves + 1) at work
          change result.reason = .timeout → result.moves = fuel at stops
          simp only [run, action]
          change (result.moves + 1 + 2 * entries result.cursor + state.stack.length ≤
              2 * entries state + result.cursor.stack.length) ∧
            result.work + 24 ≤ 24 * (result.moves + 1 + 1) ∧
            (result.reason = .timeout → result.moves + 1 = fuel + 1)
          exact ⟨by omega, by omega, fun h => congrArg (· + 1) (stops h)⟩

end MathLibrary.NetworkFlow.DinitzCursor
