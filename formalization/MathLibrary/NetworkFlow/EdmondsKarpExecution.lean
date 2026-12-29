import MathLibrary.NetworkFlow.IndexedPathAugmentation
import MathLibrary.NetworkFlow.AdjacencyBFS
import MathLibrary.NetworkFlow.AdjacencyBFSSpec

/-! # Edmonds–Karp with reusable indexed adjacency and visit storage -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.EdmondsKarpExecution

variable {n m : Nat}

structure State (K : Type*) (n m : Nat) where
  flow : Vector K m
  visits : BFSVisitTable n m

structure Trial (K : Type*) (n m : Nat) where
  state : State K n m
  sent : Bool
  work : Nat

/-- Complete a round by applying both indexed path scans to the recovered route. -/
def advanceOnRoute {K : Type*} [LE K] [DecidableLE K] [Add K] [Sub K]
    (cap flow : Vector K m) (searched : AdjacencyBFS.Pass n m)
    (route : Option (List (ResidualLabel m)) × Nat) : Trial K n m :=
  let work := searched.work + route.2 + 4
  match route.1 with
  | none => ⟨⟨flow, searched.table⟩, false, work⟩
  | some labels =>
      let min := IndexedPathAugmentation.leastSlack (IndexedPathAugmentation.slack cap flow) labels
      match min.1 with
      | none => ⟨⟨flow, searched.table⟩, false, work + min.2⟩
      | some r =>
          let update := IndexedPathAugmentation.updateFlow flow r labels
          ⟨⟨update.1, searched.table⟩, true, work + min.2 + update.2⟩

/-- Perform one actual residual search. The fixed charge includes testing the returned
options and assembling the round result. -/
def trial {K : Type*} [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K] [Add K] [Sub K]
    (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap : Vector K m)
    (source target : Fin n) (state : State K n m) : Trial K n m :=
  let out := AdjacencyBFS.search G rows (IndexedNetwork.residualOpen cap state.flow) source state.visits
  let route := AdjacencyBFS.recover G source target out.table
  advanceOnRoute cap state.flow out route

structure Execution (K : Type*) (n m : Nat) where
  state : State K n m
  done : Bool
  augmentations : Nat
  work : Nat

/-- Execute actual rounds; the four loop units cover its tests, step and counter updates.
The bound on iterations is checked against the proved augmentation count. -/
def run {K : Type*} [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K] [Add K] [Sub K]
    (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap : Vector K m)
    (source target : Fin n) : Nat → State K n m → Execution K n m
  | 0, state => ⟨state, false, 0, 1⟩
  | fuel + 1, state =>
      let current := trial G rows cap source target state
      if current.sent then
        let rest := run G rows cap source target fuel current.state
        { rest with augmentations := rest.augmentations + 1, work := rest.work + current.work + 4 }
      else
        ⟨current.state, true, 0, current.work + 4⟩

def augmentationLimit (n m : Nat) : Nat :=
  2 * m * (4 * n + 1)

def zeroState {K : Type*} [Zero K] (n m : Nat) : State K n m :=
  ⟨Vector.replicate m 0, BFSVisitTable.empty⟩

/-- Initialize adjacency rows, a zero flow and a reusable table just once; give the
loop enough fuel for every successful augmentation and one final unsuccessful search. -/
def solve {K : Type*} [LT K] [DecidableLT K] [LE K] [DecidableLE K] [Zero K] [Add K] [Sub K]
    (G : IndexedNetwork n m) (cap : Vector K m) (source target : Fin n) : Execution K n m :=
  let storage := G.preprocess
  let result := run G storage.1 cap source target (augmentationLimit n m + 1) (zeroState n m)
  { result with work := result.work + storage.2 + n + m + 8 }

end MathLibrary.NetworkFlow.EdmondsKarpExecution
