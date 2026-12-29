import MathLibrary.NetworkFlow.DinitzBlockingExecution
import MathLibrary.NetworkFlow.EdmondsKarpExecution

/-! # Full Dinitz execution with shared residual adjacency -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.DinitzExecution

open EdmondsKarpExecution (State zeroState)

variable {n m : Nat}

/-- Materialize the breadth-first ranks once for the current phase. The rank of an
unreached vertex is n, strictly above every finite shortest distance. -/
def cacheRanks (table : BFSVisitTable n m) : Vector Nat n :=
  Vector.ofFn fun v => if table.Seen v then (table.cell v).level else n

/-- Add forward usage and subtract backward usage on every original arc. -/
def applyUsage {K : Type*} [Add K] [Sub K] (flow : Vector K m)
    (used : DinitzBlockingExecution.PhaseFlow K m) : Vector K m :=
  Vector.ofFn fun e => flow.get e + (used.1.get e - used.2.get e)

structure PhaseTrial (K : Type*) (n m : Nat) where
  state : State K n m
  advanced : Bool
  work : Nat

/-- Write a certified phase result back onto the original arc labels. The charge
covers rank storage and one signed update of the original array. -/
def completePhase {K : Type*} [Add K] [Sub K] (flow : Vector K m) (searched : AdjacencyBFS.Pass n m)
    (result : DinitzBlockingExecution.Execution K n m) : PhaseTrial K n m :=
  let work := searched.work + result.work + 4 * n + 6 * m + 10
  if result.blocked then
    ⟨⟨applyUsage flow result.state.used, searched.table⟩, true, work⟩
  else
    ⟨⟨flow, searched.table⟩, false, work⟩

/-- Interpret the same breadth-first table as the phase's old layers.
An unsuccessful search completes the algorithm without allocating a phase. -/
def advanceAfterSearch {K : Type*} [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K] [Add K] [Sub K]
    (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap flow : Vector K m)
    (source target : Fin n) (searched : AdjacencyBFS.Pass n m) : PhaseTrial K n m :=
  if searched.table.Seen target then
    let ranks := cacheRanks searched.table
    let level := (searched.table.cell target).level
    let result := DinitzBlockingExecution.block G rows cap flow ranks source target level
    completePhase flow searched result
  else
    ⟨⟨flow, searched.table⟩, false, searched.work + 6⟩

def phase {K : Type*} [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K] [Add K] [Sub K]
    (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap : Vector K m)
    (source target : Fin n) (state : State K n m) : PhaseTrial K n m :=
  let searched :=
    AdjacencyBFS.search G rows (IndexedNetwork.residualOpen cap state.flow) source state.visits
  advanceAfterSearch G rows cap state.flow source target searched

structure Execution (K : Type*) (n m : Nat) where
  state : State K n m
  done : Bool
  phases : Nat
  work : Nat

/-- Iterate actual successful phases, reserving the final breadth-first check. -/
def run {K : Type*} [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K] [Add K] [Sub K]
    (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap : Vector K m)
    (source target : Fin n) : Nat → State K n m → Execution K n m
  | 0, state => ⟨state, false, 0, 1⟩
  | fuel + 1, state =>
      let step := phase G rows cap source target state
      if step.advanced then
        let rest := run G rows cap source target fuel step.state
        { rest with phases := rest.phases + 1, work := rest.work + step.work + 4 }
      else
        ⟨step.state, true, 0, step.work + 4⟩

def solve {K : Type*} [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K] [Add K] [Sub K]
    (G : IndexedNetwork n m) (cap : Vector K m) (source target : Fin n) : Execution K n m :=
  let storage := G.preprocess
  let result := run G storage.1 cap source target n (zeroState n m)
  { result with work := result.work + storage.2 + n + m + 8 }

end MathLibrary.NetworkFlow.DinitzExecution
