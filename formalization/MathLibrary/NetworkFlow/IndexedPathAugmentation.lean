import MathLibrary.NetworkFlow.ResidualAdjacencyStorage
import MathLibrary.NetworkFlow.EdmondsKarpPathArithmetic

/-! # Counted, indexed path operations -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.IndexedPathAugmentation

variable {m : Nat}

/-- Read the slack of a residual label from the two arrays of original capacities and flows. -/
def slack {K : Type*} [Sub K] (cap flow : Vector K m) : ResidualLabel m → K
  | .inl e => cap.get e - flow.get e
  | .inr e => flow.get e

theorem real_slack (cap flow : Vector ℝ m) (a : ResidualLabel m) :
    slack cap flow a = Network.cost_residual_capacity (fun _ => 0) cap.get flow.get a := by
  cases a <;> simp [slack, Network.cost_residual_capacity]

/-- Scan a path for its least slack. The charge per label covers a list step, two indexed
reads and a subtraction, with one extra comparison after the first value. -/
def leastSlack {K A : Type*} [LE K] [DecidableLE K] (amount : A → K) :
    List A → Option K × Nat
  | [] => (none, 0)
  | a :: rest =>
      let tail := leastSlack amount rest
      let here := amount a
      match tail.1 with
      | none => (some here, tail.2 + 4)
      | some least => (some (if here ≤ least then here else least), tail.2 + 5)

theorem leastSlack_work {K A : Type*} [LE K] [DecidableLE K] (amount : A → K) (path : List A) :
    (leastSlack amount path).2 ≤ 5 * path.length := by
  induction path with
  | nil => simp [leastSlack]
  | cons a rest ih =>
      cases result : (leastSlack amount rest).1 <;>
        simp only [leastSlack, result, List.length_cons] <;> omega

theorem leastSlack_none {K A : Type*} [LE K] [DecidableLE K] (amount : A → K) (path : List A) :
    (leastSlack amount path).1 = none ↔ path = [] := by
  cases path with
  | nil => simp [leastSlack]
  | cons a rest => cases result : (leastSlack amount rest).1 <;> simp [leastSlack, result]

private theorem leastSlack_matches {A : Type*} [DecidableLE ℝ] (amount : A → ℝ)
    (path : List A) :
    (leastSlack amount path).1 =
      (Network.countedBottleneck amount 0 (path.map (Sum.inl : A → A ⊕ A))).1 := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons]
      cases recorded : (leastSlack amount rest).1 with
      | none =>
          have old := ih.symm.trans recorded
          simp [leastSlack, recorded, Network.countedBottleneck, old, Network.cost_residual_capacity]
      | some least =>
          have old := ih.symm.trans recorded
          simp [leastSlack, recorded, Network.countedBottleneck, old, Network.cost_residual_capacity, min_def]

/-- The operational scan attains the genuine minimum of the values on the given labels. -/
theorem leastSlack_real {A : Type*} [DecidableLE ℝ] (amount : A → ℝ) (path : List A)
    (r : ℝ) (h : (leastSlack amount path).1 = some r) :
    (∀ a ∈ path, r ≤ amount a) ∧ ∃ a ∈ path, amount a = r := by
  let labels := path.map (Sum.inl : A → A ⊕ A)
  have old : (Network.countedBottleneck amount 0 labels).1 = some r :=
    (leastSlack_matches amount path).symm.trans h
  obtain ⟨lower, b, hb, equals⟩ := (Network.countedBottleneck_spec amount 0 labels).2.2 r old
  refine ⟨fun a ha => ?_, ?_⟩
  · have low := lower (.inl a) (List.mem_map_of_mem ha)
    simpa [Network.cost_residual_capacity] using low
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, by simpa [Network.cost_residual_capacity] using equals⟩

/-- Write one entry of the array. The extensional equation is used to connect the actual
writes to the previously validated signed augmentation. -/
theorem set_get {K : Type*} (xs : Vector K m) (atIndex index : Fin m) (value : K) :
    (xs.set atIndex.val value atIndex.isLt).get index =
      Function.update xs.get atIndex value index := by
  by_cases eq : index = atIndex
  · subst index
    simp [Vector.get]
  · have vals : atIndex.val ≠ index.val := fun h => eq (Fin.ext h.symm)
    simp [Vector.get, vals, Function.update_of_ne eq]

/-- Update actual array slots along the signed path. Each label is charged for visiting,
branching, reading, adding or subtracting, and writing one slot. -/
def updateFlow {K : Type*} [Add K] [Sub K] (flow : Vector K m) (r : K) :
    List (ResidualLabel m) → Vector K m × Nat
  | [] => (flow, 0)
  | a :: rest =>
      let tail := updateFlow flow r rest
      match a with
      | .inl e => (tail.1.set e.val (tail.1.get e + r) e.isLt, tail.2 + 5)
      | .inr e => (tail.1.set e.val (tail.1.get e - r) e.isLt, tail.2 + 5)

theorem updateFlow_work {K : Type*} [Add K] [Sub K] (flow : Vector K m) (r : K)
    (path : List (ResidualLabel m)) : (updateFlow flow r path).2 = 5 * path.length := by
  induction path with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [updateFlow, ih, Nat.mul_succ]

theorem updateFlow_matches (flow : Vector ℝ m) (r : ℝ) (path : List (ResidualLabel m)) :
    (updateFlow flow r path).1.get = (Network.countedPathUpdate flow.get r path).1 := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
      funext e
      cases a with
      | inl j =>
          simp only [updateFlow, set_get, Network.countedPathUpdate, ih]
      | inr j =>
          simp only [updateFlow, set_get, Network.countedPathUpdate, ih]

end MathLibrary.NetworkFlow.IndexedPathAugmentation
