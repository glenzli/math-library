import MathLibrary.NetworkFlow.CostCertificates

/-! # Indexed residual adjacency lists -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow

abbrev ResidualLabel (m : Nat) := Fin m ⊕ Fin m

/-- Indexed endpoints let a labelled residual arc read its endpoints directly. -/
structure IndexedNetwork (n m : Nat) where
  tails : Vector (Fin n) m
  heads : Vector (Fin n) m

namespace IndexedNetwork

variable {n m : Nat} (G : IndexedNetwork n m)

def network : Network (Fin n) (Fin m) where
  tail := G.tails.get
  head := G.heads.get

/-- The preprocessed rows keep both directions of each original arc. -/
abbrev Rows (n m : Nat) := Vector (List (ResidualLabel m)) n

def prepend (rows : Rows n m) (v : Fin n) (a : ResidualLabel m) : Rows n m :=
  rows.set v.val (a :: rows.get v) v.isLt

theorem get_prepend (rows : Rows n m) (v w : Fin n) (a : ResidualLabel m) :
    (prepend rows v a).get w = if v = w then a :: rows.get w else rows.get w := by
  by_cases e : v = w
  · subst w
    simp [prepend, Vector.get]
  · have h : v.val ≠ w.val := fun h => e (Fin.ext h)
    simp [prepend, Vector.get, h, e]

/-- Send each forward and backward label to the row of its actual residual tail. -/
def insertArc (rows : Rows n m) (e : Fin m) : Rows n m :=
  prepend (prepend rows (G.heads.get e) (.inr e)) (G.tails.get e) (.inl e)

/-- The running counter charges an initialized row once. For each original arc it includes
one list step, two endpoint reads, two row reads, two cons operations and two row writes. -/
def buildRows : List (Fin m) → Rows n m × Nat
  | [] => (Vector.replicate n [], n)
  | e :: rest =>
      let (rows, work) := buildRows rest
      (G.insertArc rows e, work + 9)

/-- Include one index step and one list allocation per input arc in the enumeration.
Each row operation uses unit-cost indexed storage in the array model. -/
def preprocess : Rows n m × Nat :=
  let (rows, work) := G.buildRows (List.finRange m)
  (rows, work + 2 * m)

private def listLabels (arcs : List (Fin m)) : List (ResidualLabel m) :=
  arcs.flatMap fun e => [.inl e, .inr e]

private theorem row_of_insertArc (rows : Rows n m) (e : Fin m) (v : Fin n) :
    (G.insertArc rows e).get v =
      ([.inl e, .inr e].filter (fun a => decide (G.network.cost_residual_network.tail a = v))) ++
        rows.get v := by
  by_cases ht : G.tails.get e = v <;> by_cases hh : G.heads.get e = v <;>
    simp [insertArc, get_prepend, network, Network.cost_residual_network, ht, hh]

private theorem row_of_buildRows (arcs : List (Fin m)) (v : Fin n) :
    (G.buildRows arcs).1.get v =
      (listLabels arcs).filter (fun a => decide (G.network.cost_residual_network.tail a = v)) := by
  induction arcs with
  | nil => simp [buildRows, listLabels, Vector.get]
  | cons e rest ih =>
      rw [buildRows, row_of_insertArc, ih]
      simp only [listLabels, List.flatMap_cons, List.filter_append]

private theorem label_mem (a : ResidualLabel m) : a ∈ listLabels (List.finRange m) := by
  cases a with
  | inl e =>
      exact List.mem_flatMap.mpr ⟨e, by simp, by simp⟩
  | inr e =>
      exact List.mem_flatMap.mpr ⟨e, by simp, by simp⟩

/-- Adjacency rows contain precisely the residual labels with the indicated tail.
Forward and backward labels remain distinct even for a loop, and parallel arc identities
are their different input indices.

Math Workspace anchor: h-2e230641f7fe387a -/
theorem mem_preprocess_row (v : Fin n) (a : ResidualLabel m) :
    a ∈ G.preprocess.1.get v ↔ G.network.cost_residual_network.tail a = v := by
  change a ∈ (G.buildRows (List.finRange m)).1.get v ↔ _
  rw [row_of_buildRows, List.mem_filter]
  simp [label_mem]

private def entries (rows : Rows n m) : Nat := ∑ v : Fin n, (rows.get v).length

private theorem entries_prepend (rows : Rows n m) (v : Fin n) (a : ResidualLabel m) :
    entries (prepend rows v a) = entries rows + 1 := by
  unfold entries
  have he (w : Fin n) :
      ((prepend rows v a).get w).length = (rows.get w).length + if v = w then 1 else 0 := by
    by_cases h : v = w <;> simp [get_prepend, h]
  simp_rw [he, Finset.sum_add_distrib]
  simp

private theorem entries_buildRows (arcs : List (Fin m)) :
    entries (G.buildRows arcs).1 = 2 * arcs.length := by
  induction arcs with
  | nil => simp [entries, buildRows, Vector.get]
  | cons e rest ih =>
      simp only [buildRows, insertArc, entries_prepend, ih, List.length_cons]
      omega

/-- There are exactly two adjacency entries per original arc.

Math Workspace anchor: h-2e230641f7fe387a -/
theorem preprocess_entries : (∑ v : Fin n, (G.preprocess.1.get v).length) = 2 * m := by
  change entries (G.buildRows (List.finRange m)).1 = _
  rw [entries_buildRows, List.length_finRange]

private theorem buildRows_work (arcs : List (Fin m)) :
    (G.buildRows arcs).2 = n + 9 * arcs.length := by
  induction arcs with
  | nil => simp [buildRows]
  | cons e rest ih => simp [buildRows, ih, Nat.mul_succ, Nat.add_assoc]

/-- The adjacency layout takes linear preprocessing work in the stated array operation model.

Math Workspace anchor: h-2e230641f7fe387a -/
theorem preprocess_work : G.preprocess.2 = n + 11 * m := by
  change (G.buildRows (List.finRange m)).2 + 2 * m = _
  rw [buildRows_work, List.length_finRange]
  omega

/-- Test capacity of a stored residual label using the indexed capacities and flow. -/
def residualOpen {K : Type*} [LT K] [DecidableLT K] [Zero K]
    (cap flow : Vector K m) : ResidualLabel m → Bool
  | .inl e => decide (flow.get e < cap.get e)
  | .inr e => decide (0 < flow.get e)

/-- Runtime tests use exactly the positive directions of the same residual network. -/
theorem residualOpen_eq_true_iff [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (a : ResidualLabel m) :
    residualOpen cap flow a = true ↔
      0 < Network.cost_residual_capacity (fun _ => 0) cap.get flow.get a := by
  cases a <;> simp [residualOpen, Network.cost_residual_capacity, sub_pos]

end IndexedNetwork
end MathLibrary.NetworkFlow
