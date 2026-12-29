import MathLibrary.NetworkFlow.BFSVisitStamp

/-! # Executable breadth-first frontiers on residual adjacency rows -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.AdjacencyBFS

variable {n m : Nat}

private def appendCount {α : Type*} : List α → List α → List α × Nat
  | [], ys => (ys, 0)
  | x :: xs, ys =>
      let (zs, count) := appendCount xs ys
      (x :: zs, count + 1)

private theorem appendCount_spec {α : Type*} (xs ys : List α) :
    appendCount xs ys = (xs ++ ys, xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendCount, ih]

/-- The count associated with a list of vertices, used only to state proof bounds. -/
def entries (rows : IndexedNetwork.Rows n m) (vertices : List (Fin n)) : Nat :=
  (vertices.map fun v => (rows.get v).length).sum

@[simp] theorem entries_nil (rows : IndexedNetwork.Rows n m) : entries rows [] = 0 := rfl

@[simp] theorem entries_cons (rows : IndexedNetwork.Rows n m) (v : Fin n) (vs : List (Fin n)) :
    entries rows (v :: vs) = (rows.get v).length + entries rows vs := rfl

@[simp] theorem entries_append (rows : IndexedNetwork.Rows n m) (xs ys : List (Fin n)) :
    entries rows (xs ++ ys) = entries rows xs + entries rows ys := by
  simp [entries]

/-- Materialize the rows in frontier order, copying each table entry just once. The count
includes a row read and a frontier list step per vertex and one unit per copied entry. -/
def gather (rows : IndexedNetwork.Rows n m) : List (Fin n) → List (ResidualLabel m) × Nat
  | [] => ([], 0)
  | v :: rest =>
      let next := gather rows rest
      let labels := appendCount (rows.get v) next.1
      (labels.1, labels.2 + next.2 + 2)

theorem gather_spec (rows : IndexedNetwork.Rows n m) (front : List (Fin n)) :
    gather rows front = (front.flatMap rows.get, entries rows front + 2 * front.length) := by
  induction front with
  | nil => rfl
  | cons v rest ih =>
      simp only [gather, ih, appendCount_spec, entries_cons, List.flatMap_cons, List.length_cons]
      congr 1
      omega

theorem gather_length (rows : IndexedNetwork.Rows n m) (front : List (Fin n)) :
    (gather rows front).1.length = entries rows front := by
  rw [gather_spec]
  induction front with
  | nil => rfl
  | cons v rest ih =>
      simp only [List.flatMap_cons, List.length_append, entries_cons]
      exact congrArg ((rows.get v).length + ·) ih

structure Pass (n m : Nat) where
  table : BFSVisitTable n m
  visited : List (Fin n)
  pending : List (Fin n)
  work : Nat

/-- Perform breadth-first rounds. Fuel supplies a structural recursion bound, and empty
frontiers stop immediately. Appending the output trace copies only the current frontier.
Every iteration charges these trace allocations in addition to the search operations. -/
def run (rows : IndexedNetwork.Rows n m) (live : ResidualLabel m → Bool)
    (head : ResidualLabel m → Fin n) :
    Nat → Nat → List (Fin n) → BFSVisitTable n m → Pass n m
  | _, _, [], table => ⟨table, [], [], 1⟩
  | 0, _, v :: rest, table => ⟨table, [], v :: rest, 1⟩
  | fuel + 1, depth, v :: rest, table =>
      let front := v :: rest
      let batch := gather rows front
      let scan := table.scanRow live head (depth + 1) batch.1
      let next := run rows live head fuel (depth + 1) scan.discovered scan.table
      let trace := appendCount front next.visited
      ⟨next.table, trace.1, next.pending, batch.2 + scan.work + next.work + trace.2 + 3⟩

theorem run_step (rows : IndexedNetwork.Rows n m) (live : ResidualLabel m → Bool)
    (head : ResidualLabel m → Fin n) (fuel depth : Nat) (v : Fin n) (rest : List (Fin n))
    (table : BFSVisitTable n m) :
    let front := v :: rest
    let batch := gather rows front
    let scan := table.scanRow live head (depth + 1) batch.1
    let next := run rows live head fuel (depth + 1) scan.discovered scan.table
    run rows live head (fuel + 1) depth front table =
      ⟨next.table, front ++ next.visited, next.pending,
        batch.2 + scan.work + next.work + front.length + 3⟩ := by
  simp only [run, appendCount_spec]

structure Trace (table : BFSVisitTable n m) (front : List (Fin n)) (fuel : Nat)
    (out : Pass n m) : Prop where
  distinct : (out.visited ++ out.pending).Nodup
  inside : ∀ v ∈ out.visited ++ out.pending, out.table.Seen v
  starts : ∀ v ∈ front, v ∈ out.visited ++ out.pending
  old : ∀ v, v ∈ out.visited ++ out.pending → table.Seen v → v ∈ front
  kept : ∀ v, table.Seen v → out.table.Seen v ∧ out.table.cell v = table.cell v
  all : ∀ v, out.table.Seen v ↔ table.Seen v ∨ v ∈ out.visited ++ out.pending
  fuel : out.pending ≠ [] → fuel ≤ out.visited.length

theorem run_trace (rows : IndexedNetwork.Rows n m) (live : ResidualLabel m → Bool)
    (head : ResidualLabel m → Fin n) (fuel depth : Nat) (front : List (Fin n))
    (table : BFSVisitTable n m) (distinct : front.Nodup) (marked : ∀ v ∈ front, table.Seen v) :
    Trace table front fuel (run rows live head fuel depth front table) := by
  induction fuel generalizing depth front table with
  | zero =>
      cases front with
      | nil =>
          exact ⟨by simp [run], by simp [run], by simp [run], by simp [run], fun _ h => ⟨h, rfl⟩,
            by simp [run], by simp [run]⟩
      | cons v rest =>
          exact ⟨distinct, marked, fun _ h => h, fun _ h _ => h, fun _ h => ⟨h, rfl⟩,
            fun w => ⟨Or.inl, fun h => h.elim id (marked w)⟩, fun _ => Nat.zero_le _⟩
  | succ fuel ih =>
      cases front with
      | nil =>
          exact ⟨by simp [run], by simp [run], by simp [run], by simp [run], fun _ h => ⟨h, rfl⟩,
            by simp [run], by simp [run]⟩
      | cons v rest =>
          let front := v :: rest
          let batch := gather rows front
          let step := table.scanRow live head (depth + 1) batch.1
          let next := run rows live head fuel (depth + 1) step.discovered step.table
          let tail := next.visited ++ next.pending
          obtain ⟨freshDistinct, fresh, stepSeen⟩ :=
            table.scanRow_discovered live head (depth + 1) batch.1
          have trace := ih (depth + 1) step.discovered step.table freshDistinct
            (fun w hw => (stepSeen w).2 (Or.inr hw))
          have oldSeen (w : Fin n) (hw : table.Seen w) : step.table.Seen w :=
            (stepSeen w).2 (Or.inl hw)
          have sep (w : Fin n) (hw : w ∈ tail) : ¬ table.Seen w := by
            intro markedBefore
            exact ((fresh w).1 (trace.old w hw (oldSeen w markedBefore))).1 markedBefore
          rw [run_step]
          have norm : (front ++ next.visited) ++ next.pending = front ++ tail :=
            List.append_assoc _ _ _
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change ((front ++ next.visited) ++ next.pending).Nodup
            rw [norm, List.nodup_append]
            refine ⟨distinct, trace.distinct, ?_⟩
            intro a ha b hb e
            subst b
            exact sep a hb (marked a ha)
          · intro w hw
            change w ∈ (front ++ next.visited) ++ next.pending at hw
            rw [norm, List.mem_append] at hw
            exact hw.elim (fun h => (trace.kept w (oldSeen w (marked w h))).1) (trace.inside w)
          · intro w hw
            change w ∈ (front ++ next.visited) ++ next.pending
            exact norm.symm ▸ List.mem_append_left _ hw
          · intro w hw prior
            change w ∈ (front ++ next.visited) ++ next.pending at hw
            rw [norm, List.mem_append] at hw
            exact hw.elim id (fun h => (sep w h prior).elim)
          · intro w hw
            have prior := trace.kept w (oldSeen w hw)
            exact ⟨prior.1, prior.2.trans (table.scanRow_preserves live head (depth + 1) batch.1 w hw)⟩
          · intro w
            change next.table.Seen w ↔ table.Seen w ∨
              w ∈ (front ++ next.visited) ++ next.pending
            rw [norm, List.mem_append, trace.all, stepSeen]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (trace.starts w h))
              · exact Or.inr (Or.inr h)
            · rintro (h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inl (marked w h))
              · exact Or.inr h
          · intro pending
            have count : fuel ≤ next.visited.length := trace.fuel pending
            change fuel + 1 ≤ (front ++ next.visited).length
            simp only [List.length_append, List.length_cons, front]
            omega

/-- A run can discover at most one new vertex per scanned entry. Its operations include
row collection, residual tests and marks, and charged append operations for the output trace. -/
theorem run_work (rows : IndexedNetwork.Rows n m) (live : ResidualLabel m → Bool)
    (head : ResidualLabel m → Fin n) (fuel depth : Nat) (front : List (Fin n))
    (table : BFSVisitTable n m) :
    let out := run rows live head fuel depth front table
    out.visited.length ≤ front.length + entries rows out.visited ∧
      out.work ≤ 1 + 6 * out.visited.length + 10 * entries rows out.visited := by
  induction fuel generalizing depth front table with
  | zero => cases front <;> simp [run]
  | succ fuel ih =>
      cases front with
      | nil => simp [run]
      | cons v rest =>
          let front := v :: rest
          let batch := gather rows front
          let step := table.scanRow live head (depth + 1) batch.1
          let next := run rows live head fuel (depth + 1) step.discovered step.table
          obtain ⟨hcount, hwork⟩ := ih (depth + 1) step.discovered step.table
          have hd : step.discovered.length ≤ entries rows front := by
            have h := table.scanRow_discovered_length live head (depth + 1) batch.1
            rwa [gather_length] at h
          have hs : step.work ≤ 9 * entries rows front := by
            have h := table.scanRow_work live head (depth + 1) batch.1
            rwa [gather_length] at h
          have hg : batch.2 = entries rows front + 2 * front.length := by
            simp [batch, gather_spec]
          have hn : 1 ≤ front.length := by simp [front]
          rw [run_step]
          change (front ++ next.visited).length ≤ front.length + entries rows (front ++ next.visited) ∧
            batch.2 + step.work + next.work + front.length + 3 ≤
              1 + 6 * (front ++ next.visited).length + 10 * entries rows (front ++ next.visited)
          simp only [List.length_append, entries_append]
          change next.visited.length ≤ step.discovered.length + entries rows next.visited at hcount
          change next.work ≤ 1 + 6 * next.visited.length + 10 * entries rows next.visited at hwork
          exact ⟨by omega, by omega⟩

/-- Run the search with the reusable visit table. The single source write, epoch read and
increment, and initial frontier cell add four operations. -/
def search (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m) (live : ResidualLabel m → Bool)
    (source : Fin n) (table : BFSVisitTable n m) : Pass n m :=
  let out := run rows live G.network.cost_residual_network.head n 0 [source] (table.start source)
  { out with work := out.work + 4 }

private theorem start_marked (source : Fin n) (table : BFSVisitTable n m) :
    ∀ v ∈ [source], (table.start source).Seen v := by
  intro v hv
  exact (table.start_seen source v).mpr (List.mem_singleton.mp hv)

/-- The search exhausts its frontiers and processes each marked vertex exactly once.

Math Workspace anchor: h-ead0f2169efc22d1 -/
theorem search_trace (G : IndexedNetwork n m) (rows : IndexedNetwork.Rows n m)
    (live : ResidualLabel m → Bool)
    (source : Fin n) (table : BFSVisitTable n m) :
    let out := search G rows live source table
    out.pending = [] ∧ out.visited.Nodup ∧ (∀ v, out.table.Seen v ↔ v ∈ out.visited) := by
  let out := run rows live G.network.cost_residual_network.head n 0 [source] (table.start source)
  have trace : Trace (table.start source) [source] n out :=
    run_trace _ _ _ _ _ _ _ (by simp) (start_marked source table)
  have done : out.pending = [] := by
    by_contra pending
    have bound := trace.distinct.length_le_card
    simp only [Fintype.card_fin, List.length_append] at bound
    have used := trace.fuel pending
    have more : 0 < out.pending.length := List.length_pos_iff.mpr pending
    omega
  have distinct : out.visited.Nodup := by simpa [done] using trace.distinct
  refine ⟨done, distinct, fun v => ?_⟩
  change out.table.Seen v ↔ v ∈ out.visited
  rw [trace.all, done, List.append_nil]
  constructor
  · intro h
    apply h.elim (fun h => ?_) id
    have first : v ∈ [source] := List.mem_singleton.mpr ((table.start_seen source v).mp h)
    simpa [done] using trace.starts v first
  · exact Or.inr

private theorem entries_eq_sum (rows : IndexedNetwork.Rows n m) (front : List (Fin n))
    (distinct : front.Nodup) : entries rows front = ∑ v ∈ front.toFinset, (rows.get v).length := by
  induction front with
  | nil => simp
  | cons v rest ih =>
      obtain ⟨no, restDistinct⟩ := List.nodup_cons.mp distinct
      rw [entries_cons, List.toFinset_cons, Finset.sum_insert (by simpa using no), ih restDistinct]

/-- A residual search scans at most two stored labels per input arc, even when the graph has
isolated vertices. Including frontier allocation and a new epoch, its operation count
is bounded by a constant plus 32 units per original arc.

Math Workspace anchor: h-ead0f2169efc22d1 -/
theorem search_work (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source : Fin n) (table : BFSVisitTable n m) :
    let out := search G G.preprocess.1 live source table
    entries G.preprocess.1 out.visited ≤ 2 * m ∧ out.work ≤ 11 + 32 * m := by
  let out := run G.preprocess.1 live G.network.cost_residual_network.head n 0 [source] (table.start source)
  have distinct : out.visited.Nodup := (search_trace G G.preprocess.1 live source table).2.1
  have labels : entries G.preprocess.1 out.visited ≤ 2 * m := by
    rw [entries_eq_sum _ _ distinct, ← G.preprocess_entries]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨pop, ops⟩ :=
    run_work G.preprocess.1 live G.network.cost_residual_network.head n 0 [source] (table.start source)
  change out.visited.length ≤ 1 + entries G.preprocess.1 out.visited at pop
  change out.work ≤ 1 + 6 * out.visited.length + 10 * entries G.preprocess.1 out.visited at ops
  change entries G.preprocess.1 out.visited ≤ 2 * m ∧ out.work + 4 ≤ 11 + 32 * m
  exact ⟨labels, by omega⟩

end MathLibrary.NetworkFlow.AdjacencyBFS
