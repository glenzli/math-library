import MathLibrary.NetworkFlow.DinitzCursorSpec
import MathLibrary.NetworkFlow.IndexedPathAugmentation

/-! # Executable blocking phase on the fixed old layer graph -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.DinitzBlockingExecution

open DinitzCursor IndexedPathAugmentation

variable {n m : Nat}

abbrev PhaseFlow (K : Type*) (m : Nat) := Vector K m × Vector K m

/-- Increment the usage of one layer label. Both its directions are forward moves in
the phase's own directed graph, and each has its own buffer. -/
def addUsage {K : Type*} [Add K] (used : PhaseFlow K m) (a : ResidualLabel m) (r : K) :
    PhaseFlow K m :=
  match a with
  | .inl e => (used.1.set e.val (used.1.get e + r) e.isLt, used.2)
  | .inr e => (used.1, used.2.set e.val (used.2.get e + r) e.isLt)

def updateUsage {K : Type*} [Add K] (used : PhaseFlow K m) (r : K) :
    List (ResidualLabel m) → PhaseFlow K m × Nat
  | [] => (used, 0)
  | a :: rest =>
      let tail := updateUsage used r rest
      (addUsage tail.1 a r, tail.2 + 5)

theorem updateUsage_work {K : Type*} [Add K] (used : PhaseFlow K m) (r : K)
    (labels : List (ResidualLabel m)) : (updateUsage used r labels).2 = 5 * labels.length := by
  induction labels with
  | nil => rfl
  | cons a rest ih => simp [updateUsage, ih, Nat.mul_succ]

def currentSlack {K : Type*} [Sub K] (cap flow : Vector K m) (used : PhaseFlow K m)
    (a : ResidualLabel m) : K :=
  slack cap flow a - phaseValue used a

structure State (K : Type*) (n m : Nat) where
  cursor : Cursor n m
  used : PhaseFlow K m

structure Trial (K : Type*) (n m : Nat) where
  state : State K n m
  pushed : Bool
  work : Nat

/-- Process the stack produced by the real current-arc search. The second usage-scan
charge also covers the extra subtraction and array read in each phase slack test. -/
def advanceOnStack {K : Type*} [Add K] [Sub K] [LE K] [DecidableLE K]
    (cap flow : Vector K m) (used : PhaseFlow K m) (found : DinitzCursor.Run n m) : Trial K n m :=
  if found.reason = .found then
    let minimum := leastSlack (currentSlack cap flow used) found.cursor.stack
    match minimum.1 with
    | none => ⟨⟨found.cursor, used⟩, false, found.work + minimum.2 + 6⟩
    | some r =>
        let update := updateUsage used r found.cursor.stack
        ⟨⟨restart found.cursor, update.1⟩, true, found.work + minimum.2 + 2 * update.2 + 6⟩
  else
    ⟨⟨found.cursor, used⟩, false, found.work + 6⟩

def trial {K : Type*} [Add K] [Sub K] [LT K] [DecidableLT K] [LE K] [DecidableLE K]
    (G : IndexedNetwork n m) (cap flow : Vector K m) (source target : Fin n) (limit : Nat)
    (state : State K n m) : Trial K n m :=
  let found :=
    search G (slackOpen cap flow state.used) source target limit (2 * m) state.cursor
  advanceOnStack cap flow state.used found

structure Execution (K : Type*) (n m : Nat) where
  state : State K n m
  blocked : Bool
  pushes : Nat
  work : Nat

/-- Continue until the current-arc search has no further route, retaining its cursor and
dead marks between pushes. -/
def run {K : Type*} [Add K] [Sub K] [LT K] [DecidableLT K] [LE K] [DecidableLE K]
    (G : IndexedNetwork n m) (cap flow : Vector K m) (source target : Fin n) (limit : Nat) :
    Nat → State K n m → Execution K n m
  | 0, state => ⟨state, false, 0, 1⟩
  | fuel + 1, state =>
      let result := trial G cap flow source target limit state
      if result.pushed then
        let next := run G cap flow source target limit fuel result.state
        { next with pushes := next.pushes + 1, work := next.work + result.work + 4 }
      else
        ⟨result.state, true, 0, result.work + 4⟩

/-- Initialize the filtered rows, dead marks and both label buffers once at the start of a
phase. The charge uses at most twice the original number of arc labels in the input rows. -/
def initial {K : Type*} [LT K] [DecidableLT K] [Zero K]
    (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap flow : Vector K m)
    (ranks : Vector Nat n) (limit : Nat) : State K n m :=
  ⟨DinitzCursor.initial (layerRows rows (layerMask G cap flow ranks limit)),
    (Vector.replicate m 0, Vector.replicate m 0)⟩

def block {K : Type*} [Add K] [Sub K] [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K]
    (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap flow : Vector K m)
    (ranks : Vector Nat n) (source target : Fin n) (limit : Nat) : Execution K n m :=
  let result := run G cap flow source target limit (m + 1) (initial G rows cap flow ranks limit)
  { result with work := result.work + 3 * n + 40 * m + 8 }

end MathLibrary.NetworkFlow.DinitzBlockingExecution
