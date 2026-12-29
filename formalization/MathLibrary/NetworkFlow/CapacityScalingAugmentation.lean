import MathLibrary.NetworkFlow.ScalingResidualCut
import MathLibrary.NetworkFlow.EdmondsKarpExecution

/-! # Indexed threshold search and integral bottleneck augmentation -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.CapacityScaling

open EdmondsKarpExecution (State Trial advanceOnRoute)
open IndexedPathAugmentation (slack)

variable {n m : Nat}

/-- The executable test reads the actual integral excess in the indicated direction.

Math Workspace anchor: h-43be08a4b408922e -/
def eligible (cap flow : Vector ℤ m) (threshold : ℕ) (a : ResidualLabel m) : Bool :=
  decide ((threshold : ℤ) ≤ slack cap flow a)

/-- Search the reused adjacency rows using the threshold test, then apply the original
signed-array bottleneck update to that very route.

Math Workspace anchor: h-43be08a4b408922e -/
def trial (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap : Vector ℤ m)
    (source target : Fin n) (threshold : ℕ) (state : State ℤ n m) : Trial ℤ n m :=
  let out := AdjacencyBFS.search G rows (eligible cap state.flow threshold) source state.visits
  advanceOnRoute cap state.flow out (AdjacencyBFS.recover G source target out.table)

end MathLibrary.NetworkFlow.CapacityScaling
