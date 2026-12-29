import MathLibrary.NetworkFlow.AdjacencyBFS
import MathLibrary.NetworkFlow.ShortestBottleneckStep

/-! # Correctness of the residual breadth-first search -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.AdjacencyBFS

variable {n m : Nat}

/-- A walk with its actual arc labels and number of steps. -/
inductive LivePath (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source : Fin n) :
    Fin n → Nat → Prop
  | nil : LivePath G live source source 0
  | cons {v : Fin n} {depth : Nat} (path : LivePath G live source v depth)
      (a : ResidualLabel m) (tail : G.network.cost_residual_network.tail a = v)
      (openArc : live a = true) :
      LivePath G live source (G.network.cost_residual_network.head a) (depth + 1)

private def Roots (table : BFSVisitTable n m) (source : Fin n) : Prop :=
  table.Seen source ∧ (table.cell source).level = 0 ∧ (table.cell source).parent = none

/-- Each recorded predecessor is the original residual label from a preceding layer. -/
def Parents (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source : Fin n)
    (table : BFSVisitTable n m) : Prop :=
  ∀ v, table.Seen v → v ≠ source →
    ∃ a, (table.cell v).parent = some a ∧ G.network.cost_residual_network.head a = v ∧
      live a = true ∧ table.Seen (G.network.cost_residual_network.tail a) ∧
      (table.cell v).level = (table.cell (G.network.cost_residual_network.tail a)).level + 1

private structure Levels (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source : Fin n)
    (depth : Nat) (front : List (Fin n)) (table : BFSVisitTable n m) : Prop where
  root : Roots table source
  front : ∀ v ∈ front, table.Seen v ∧ (table.cell v).level = depth
  bound : ∀ v, table.Seen v → (table.cell v).level ≤ depth
  path : ∀ v, table.Seen v → LivePath G live source v (table.cell v).level
  parents : Parents G live source table

private theorem gather_mem (G : IndexedNetwork n m) (front : List (Fin n)) (a : ResidualLabel m) :
    a ∈ (gather G.preprocess.1 front).1 ↔ G.network.cost_residual_network.tail a ∈ front := by
  rw [gather_spec, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, ha⟩
    exact (G.mem_preprocess_row v a |>.mp ha).symm ▸ hv
  · intro h
    exact ⟨_, h, (G.mem_preprocess_row _ _).2 rfl⟩

private theorem step_levels (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source : Fin n) (depth : Nat) (front : List (Fin n)) (table : BFSVisitTable n m)
    (before : Levels G live source depth front table) :
    let step := table.scanRow live G.network.cost_residual_network.head (depth + 1)
      (gather G.preprocess.1 front).1
    Levels G live source (depth + 1) step.discovered step.table := by
  let head := G.network.cost_residual_network.head
  let tail := G.network.cost_residual_network.tail
  let labels := (gather G.preprocess.1 front).1
  let step := table.scanRow live head (depth + 1) labels
  obtain ⟨_, _, seen⟩ := table.scanRow_discovered live head (depth + 1) labels
  have keep (v : Fin n) (hv : table.Seen v) :
      step.table.Seen v ∧ step.table.cell v = table.cell v :=
    ⟨(seen v).2 (Or.inl hv), table.scanRow_preserves live head (depth + 1) labels v hv⟩
  have discover (v : Fin n) (hv : v ∈ step.discovered) :
      ∃ a, live a = true ∧ head a = v ∧ tail a ∈ front ∧
        step.table.cell v = ⟨table.epoch, some a, depth + 1⟩ := by
    obtain ⟨a, ha, hl, hv, hc⟩ := table.scanRow_parent live head (depth + 1) labels v hv
    exact ⟨a, hl, hv, (gather_mem G front a).mp ha, hc⟩
  have r := keep source before.root.1
  refine ⟨⟨r.1, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [r.2]
    exact before.root.2.1
  · rw [r.2]
    exact before.root.2.2
  · intro v hv
    obtain ⟨_, _, _, _, cell⟩ := discover v hv
    exact ⟨(seen v).2 (Or.inr hv), by rw [cell]⟩
  · intro v hv
    rcases (seen v).1 hv with old | new
    · rw [(keep v old).2]
      exact Nat.le_succ_of_le (before.bound v old)
    · obtain ⟨_, _, _, _, cell⟩ := discover v new
      rw [cell]
  · intro v hv
    rcases (seen v).1 hv with old | new
    · rw [(keep v old).2]
      exact before.path v old
    · obtain ⟨a, openArc, hv, hu, hc⟩ := discover v new
      have hTail := before.front _ hu
      have hPath := before.path _ hTail.1
      rw [hTail.2] at hPath
      rw [hc, ← hv]
      exact .cons hPath a rfl openArc
  · intro v hv notSource
    rcases (seen v).1 hv with old | new
    · obtain ⟨a, ha, hd, hl, ht, he⟩ := before.parents v old notSource
      have hv := (keep v old).2
      have ht' := keep (tail a) ht
      exact ⟨a, by rwa [hv], hd, hl, ht'.1, by rwa [hv, ht'.2]⟩
    · obtain ⟨a, hl, hd, ht, hc⟩ := discover v new
      have hfront := before.front _ ht
      have hkeep := keep (tail a) hfront.1
      exact ⟨a, by rw [hc], hd, hl, hkeep.1, by rw [hc, hkeep.2, hfront.2]⟩

private structure Correct (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source : Fin n)
    (out : Pass n m) : Prop where
  root : Roots out.table source
  path : ∀ v, out.table.Seen v → LivePath G live source v (out.table.cell v).level
  parents : Parents G live source out.table
  relax : ∀ a, G.network.cost_residual_network.tail a ∈ out.visited → live a = true →
    out.table.Seen (G.network.cost_residual_network.head a) ∧
      (out.table.cell (G.network.cost_residual_network.head a)).level ≤
        (out.table.cell (G.network.cost_residual_network.tail a)).level + 1

private theorem run_correct (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source : Fin n)
    (fuel depth : Nat) (front : List (Fin n)) (table : BFSVisitTable n m)
    (before : Levels G live source depth front table) :
    Correct G live source (run G.preprocess.1 live G.network.cost_residual_network.head fuel depth front table) := by
  induction fuel generalizing depth front table with
  | zero =>
      cases front <;> exact ⟨before.root, before.path, before.parents, by simp [run]⟩
  | succ fuel ih =>
      cases front with
      | nil => exact ⟨before.root, before.path, before.parents, by simp [run]⟩
      | cons v rest =>
          let front := v :: rest
          let head := G.network.cost_residual_network.head
          let tail := G.network.cost_residual_network.tail
          let labels := (gather G.preprocess.1 front).1
          let step := table.scanRow live head (depth + 1) labels
          let next := run G.preprocess.1 live head fuel (depth + 1) step.discovered step.table
          have after : Levels G live source (depth + 1) step.discovered step.table :=
            step_levels G live source depth front table before
          have fromNext : Correct G live source next := ih (depth + 1) _ _ after
          obtain ⟨distinct, discovered, seen⟩ := table.scanRow_discovered live head (depth + 1) labels
          have trace : Trace step.table step.discovered fuel next :=
            run_trace _ _ _ _ _ _ _ distinct (fun w hw => (after.front w hw).1)
          rw [run_step]
          refine ⟨fromNext.root, fromNext.path, fromNext.parents, ?_⟩
          intro a ha positive
          change tail a ∈ front ++ next.visited at ha
          rcases List.mem_append.mp ha with current | later
          · have ht := before.front _ current
            have stepTail := (seen (tail a)).2 (Or.inl ht.1)
            have allTail := trace.kept (tail a) stepTail
            have boundTail : (next.table.cell (tail a)).level = depth := by
              rw [allTail.2, table.scanRow_preserves live head (depth + 1) labels _ ht.1, ht.2]
            have stepHead : step.table.Seen (head a) := by
              by_cases visited : table.Seen (head a)
              · exact (seen _).2 (Or.inl visited)
              · exact (seen _).2 (Or.inr ((discovered _).2
                  ⟨visited, a, (gather_mem G front a).2 current, positive, rfl⟩))
            have allHead := trace.kept (head a) stepHead
            change next.table.Seen (head a) ∧
              (next.table.cell (head a)).level ≤ (next.table.cell (tail a)).level + 1
            exact ⟨allHead.1, by rw [allHead.2, boundTail]; exact after.bound _ stepHead⟩
          · exact fromNext.relax a later positive

private theorem root_levels (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source : Fin n) (table : BFSVisitTable n m) : Levels G live source 0 [source] (table.start source) := by
  have hs : (table.start source).Seen source := (table.start_seen source source).2 rfl
  have cell : (table.start source).cell source = ⟨table.epoch + 1, none, 0⟩ := by
    simp [BFSVisitTable.start_cell]
  have level : ((table.start source).cell source).level = 0 := by rw [cell]
  refine ⟨⟨hs, level, by rw [cell]⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨hs, level⟩
  · intro v hv
    obtain rfl := (table.start_seen source v).1 hv
    rw [level]
  · intro v hv
    obtain rfl := (table.start_seen source v).1 hv
    rw [level]
    exact .nil
  · intro v hv different
    exact (different ((table.start_seen source v).1 hv)).elim

private theorem search_correct (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source : Fin n) (table : BFSVisitTable n m) : Correct G live source (search G G.preprocess.1 live source table) := by
  have spec := run_correct G live source n 0 [source] (table.start source) (root_levels G live source table)
  exact ⟨spec.root, spec.path, spec.parents, spec.relax⟩

/-- A recorded path has minimum length among all actual live walks to its endpoint.

Math Workspace anchor: h-ead0f2169efc22d1 -/
theorem search_shortest (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source : Fin n) (table : BFSVisitTable n m) :
    let out := search G G.preprocess.1 live source table
    Parents G live source out.table ∧
      (∀ v, out.table.Seen v → LivePath G live source v (out.table.cell v).level) ∧
      (∀ v len, LivePath G live source v len → out.table.Seen v ∧ (out.table.cell v).level ≤ len) := by
  let out := search G G.preprocess.1 live source table
  have actual : Correct G live source out := search_correct G live source table
  have visited := (search_trace G G.preprocess.1 live source table).2.2
  refine ⟨actual.parents, actual.path, ?_⟩
  intro v len path
  induction path with
  | nil => exact ⟨actual.root.1, Nat.le_of_eq actual.root.2.1⟩
  | cons previous a tail openArc ih =>
      have h := actual.relax a (tail.symm ▸ (visited _).1 ih.1) openArc
      have shorter := ih.2
      rw [← tail] at shorter
      exact ⟨h.1, h.2.trans (Nat.succ_le_succ shorter)⟩


private def follow (G : IndexedNetwork n m) (source : Fin n) (table : BFSVisitTable n m) :
    Nat → Fin n → Option (List (ResidualLabel m)) × Nat
  | 0, v => if v = source then (some [], 1) else (none, 1)
  | fuel + 1, v =>
      match (table.cell v).parent with
      | none => (none, 2)
      | some a =>
          let next := follow G source table fuel (G.network.cost_residual_network.tail a)
          (next.1.map (a :: ·), next.2 + 5)

/-- Recover labelled predecessors in the reverse order used by the flow-update code. -/
def recover (G : IndexedNetwork n m) (source target : Fin n) (table : BFSVisitTable n m) :
    Option (List (ResidualLabel m)) × Nat :=
  if table.Seen target then
    let result := follow G source table (table.cell target).level target
    (result.1, result.2 + 3)
  else (none, 2)

open Quiver

private theorem path_is_live (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) {s t : Fin n}
    (p : G.network.CapacityResidualPath cap.get flow.get s t) :
    letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
    LivePath G (IndexedNetwork.residualOpen cap flow) s t p.length := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
  induction p with
  | nil => exact .nil
  | cons p a ih =>
      have h := LivePath.cons ih a.val a.property.2.1
        ((IndexedNetwork.residualOpen_eq_true_iff cap flow a.val).mpr a.property.1)
      simpa only [a.property.2.2, Path.length_cons] using h

private theorem follow_spec (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (source : Fin n) (table : BFSVisitTable n m)
    (root : Roots table source) (parents : Parents G (IndexedNetwork.residualOpen cap flow) source table)
    (depth : Nat) (v : Fin n) (seen : table.Seen v) (level : (table.cell v).level = depth) :
    letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
    ∃ p : G.network.CapacityResidualPath cap.get flow.get source v,
      follow G source table depth v = (some (G.network.capacityPathLabels p), 1 + 5 * depth) ∧
      p.length = depth := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
  induction depth generalizing v with
  | zero =>
      have same : v = source := by
        by_contra different
        obtain ⟨_, _, _, _, _, predLevel⟩ := parents v seen different
        omega
      subst v
      exact ⟨.nil, by simp [follow, Network.capacityPathLabels], rfl⟩
  | succ depth ih =>
      have different : v ≠ source := by
        intro equal
        subst v
        have h := root.2.1
        omega
      obtain ⟨a, ha, hh, hl, ht, prev⟩ := parents v seen different
      have prevDepth : (table.cell (G.network.cost_residual_network.tail a)).level = depth := by omega
      obtain ⟨p, hfollow, hlength⟩ := ih _ ht prevDepth
      let arc : G.network.CapacityResidualArrow cap.get flow.get
          (G.network.cost_residual_network.tail a) v :=
        ⟨a, (IndexedNetwork.residualOpen_eq_true_iff cap flow a).mp hl, rfl, hh⟩
      refine ⟨p.cons arc, ?_, by simp [hlength]⟩
      simp [follow, ha, hfollow, Network.capacityPathLabels, arc, Nat.mul_succ, Nat.add_assoc]

/-- The real-capacity search returns an actual shortest residual path, or detects that no
path exists. Recovery follows the stored residual labels and its count is linear in path length.

Math Workspace anchor: h-ead0f2169efc22d1 -/
theorem recover_shortest (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (source target : Fin n) (table : BFSVisitTable n m) :
    letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
    let out := search G G.preprocess.1 (IndexedNetwork.residualOpen cap flow) source table
    let result := recover G source target out.table
    (out.table.Seen target →
      ∃ p : G.network.CapacityResidualPath cap.get flow.get source target,
        result = (some (G.network.capacityPathLabels p), 4 + 5 * p.length) ∧
        G.network.residual_distance cap.get flow.get source target = p.length) ∧
    (¬ out.table.Seen target → result = (none, 2) ∧
      ∀ _ : G.network.CapacityResidualPath cap.get flow.get source target, False) := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
  let live := IndexedNetwork.residualOpen cap flow
  let out := search G G.preprocess.1 live source table
  have actual : Correct G live source out := search_correct G live source table
  have bounds := (search_shortest G live source table).2.2
  refine ⟨fun yes => ?_, fun no => ?_⟩
  · obtain ⟨p, computation, length⟩ :=
      follow_spec G cap flow source out.table actual.root actual.parents _ target yes rfl
    refine ⟨p, ?_, G.network.residual_distance_eq_of_length_minimal p (fun q => ?_)⟩
    · have found : out.table.Seen target := yes
      calc
        recover G source target out.table =
            (some (G.network.capacityPathLabels p), 1 + 5 * (out.table.cell target).level + 3) := by
          exact (if_pos found).trans (by rw [computation])
        _ = (some (G.network.capacityPathLabels p), 4 + 5 * p.length) := by
          have cost : 1 + 5 * (out.table.cell target).level + 3 = 4 + 5 * p.length := by omega
          rw [cost]
    · rw [length]
      exact (bounds target q.length (path_is_live G cap flow q)).2
  · exact ⟨if_neg no, fun p => no (bounds target p.length (path_is_live G cap flow p)).1⟩


private theorem label_count (G : IndexedNetwork n m) {cap f : Fin m → ℝ} {s t : Fin n}
    (p : G.network.CapacityResidualPath cap f s t) :
    letI := G.network.cost_residual_quiver (fun _ => 0) cap f
    (G.network.capacityPathLabels p).length = p.length := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => rfl
  | cons p a ih =>
      change (a.val :: G.network.capacityPathLabels p).length = (p.cons a).length
      simp [ih]

/-- The search and labelled path recovery together cost at most 15 + 37m units after the
shared adjacency data and visit table have been initialized.

Math Workspace anchor: h-ead0f2169efc22d1 -/
theorem search_and_recover_work (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (source target : Fin n) (table : BFSVisitTable n m) :
    let out := search G G.preprocess.1 (IndexedNetwork.residualOpen cap flow) source table
    out.work + (recover G source target out.table).2 ≤ 15 + 37 * m := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
  let live := IndexedNetwork.residualOpen cap flow
  let out := search G G.preprocess.1 live source table
  have bfs : out.work ≤ 11 + 32 * m := (search_work G live source table).2
  obtain ⟨reached, missed⟩ := recover_shortest G cap flow source target table
  change out.work + (recover G source target out.table).2 ≤ _
  by_cases yes : out.table.Seen target
  · obtain ⟨p, hp, distance⟩ := reached yes
    obtain ⟨q, minimum⟩ := G.network.exists_shortest_capacity_path p
    have size := G.network.shortest_path_label_count_le minimum
    rw [label_count, Fintype.card_fin] at size
    have pn : p.length ≤ q.length := by
      have dist := G.network.residual_distance_le_length q
      rw [distance] at dist
      exact_mod_cast dist
    have cost : (recover G source target out.table).2 = 4 + 5 * p.length := congrArg Prod.snd hp
    rw [cost]
    omega
  · have cost : (recover G source target out.table).2 = 2 :=
      congrArg Prod.snd (missed yes).1
    rw [cost]
    omega

end MathLibrary.NetworkFlow.AdjacencyBFS
