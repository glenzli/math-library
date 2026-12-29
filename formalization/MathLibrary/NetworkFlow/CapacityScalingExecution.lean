import MathLibrary.NetworkFlow.CapacityScalingAugmentation

/-! # Complete integral capacity-scaling execution -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.CapacityScaling

open EdmondsKarpExecution (State zeroState)

variable {n m : Nat}

structure Stage (n m : Nat) where
  state : State ℤ n m
  done : Bool
  augmentations : Nat
  work : Nat

/-- Run the actual threshold round until its failed search or the supplied fuel boundary. -/
def runThreshold (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap : Vector ℤ m)
    (source target : Fin n) (d : ℕ) : Nat → State ℤ n m → Stage n m
  | 0, state => ⟨state, false, 0, 1⟩
  | fuel + 1, state =>
      let step := trial G rows cap source target d state
      if step.sent then
        let next := runThreshold G rows cap source target d fuel step.state
        { next with augmentations := next.augmentations + 1, work := next.work + step.work + 4 }
      else
        ⟨step.state, true, 0, step.work + 4⟩

structure Seed where
  threshold : ℕ
  exponent : ℕ
  work : ℕ

/-- Repeated division obtains the leading base-b power together with its exponent.
It charges the comparison, division, multiplication and the counters at each step. -/
def leadingPower (b : ℕ) (base : 2 ≤ b) (upper : ℕ) : Seed :=
  if h : upper < b then
    ⟨1, 0, 1⟩
  else
    let previous := leadingPower b base (upper / b)
    ⟨previous.threshold * b, previous.exponent + 1, previous.work + 5⟩
termination_by upper
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

def capacityMaximum (cap : Vector ℕ m) : List (Fin m) → ℕ
  | [] => 0
  | e :: rest => max (cap.get e) (capacityMaximum cap rest)

def upperCapacity (cap : Vector ℕ m) : ℕ :=
  capacityMaximum cap (List.finRange m)

def integralCapacity (cap : Vector ℕ m) : Vector ℤ m :=
  Vector.ofFn fun e => cap.get e

structure Execution (n m : Nat) where
  state : State ℤ n m
  done : Bool
  stages : Nat
  augmentations : Nat
  work : Nat

/-- Exhaust each threshold before dividing it by the base. The fixed charge includes
stage-control tests, the transition division, and the associated counters. -/
def runStages (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (cap : Vector ℤ m)
    (source target : Fin n) (b : ℕ) : Nat → ℕ → State ℤ n m → Execution n m
  | 0, _, state => ⟨state, false, 0, 0, 1⟩
  | stages + 1, d, state =>
      let current := runThreshold G rows cap source target d (b * m) state
      if current.done then
        if stages = 0 then
          ⟨current.state, true, 1, current.augmentations, current.work + 5⟩
        else
          let rest := runStages G rows cap source target b stages (d / b) current.state
          ⟨rest.state, rest.done, rest.stages + 1,
            rest.augmentations + current.augmentations, rest.work + current.work + 5⟩
      else
        ⟨current.state, false, 0, current.augmentations, current.work + 5⟩

/-- Initialize the integer arrays and the residual adjacency once. The maximum scan
and index enumeration contribute a linear initialization charge. -/
def solveBase (G : IndexedNetwork n m) (cap : Vector ℕ m) (source target : Fin n)
    (b : ℕ) (base : 2 ≤ b) : Execution n m :=
  let upper := upperCapacity cap
  let initial := zeroState (K := ℤ) n m
  if upper = 0 then
    ⟨initial, true, 0, 0, n + 6 * m + 3⟩
  else
    let seed := leadingPower b base upper
    let storage := G.preprocess
    let result := runStages G storage.1 (integralCapacity cap) source target b
      (seed.exponent + 1) seed.threshold initial
    { result with work := result.work + storage.2 + n + 7 * m + seed.work + 8 }

def solve (G : IndexedNetwork n m) (cap : Vector ℕ m) (source target : Fin n) : Execution n m :=
  solveBase G cap source target 2 (by decide)

end MathLibrary.NetworkFlow.CapacityScaling
