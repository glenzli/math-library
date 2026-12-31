import MathLibrary.Combinatorics.StarProbeMoments
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Rev

/-! # Color refinement of the actual path graph -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph MathLibrary.Combinatorics.StarProbe

namespace MathLibrary.Combinatorics.PathRefinement

variable {n : ℕ}

local instance path_adj_decidable (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun u v => decidable_of_iff (u.val + 1 = v.val ∨ v.val + 1 = u.val) pathGraph_adj.symm

/-- The smaller of the two endpoint coordinates. -/
def depth (v : Fin n) : ℕ := min v.val v.rev.val

private theorem depth_rev (v : Fin n) : depth v.rev = depth v := by
  simp only [depth, Fin.rev_rev, min_comm]

private theorem adj_rev (u v : Fin n) :
    (pathGraph n).Adj u.rev v.rev ↔ (pathGraph n).Adj u v := by
  have hu := u.isLt
  have hv := v.isLt
  simp only [pathGraph_adj, Fin.val_rev]
  omega

private def reflection (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro u v
    exact adj_rev u v

private def walk_from_left (hn : 0 < n) :
    (i : ℕ) → (hi : i < n) → (pathGraph n).Walk ⟨0, hn⟩ ⟨i, hi⟩
  | 0, _ => .nil
  | i + 1, hi =>
      (walk_from_left hn i (Nat.lt_trans (Nat.lt_succ_self i) hi)).concat
        (pathGraph_adj.mpr (Or.inl rfl))

private theorem walk_from_left_length (hn : 0 < n) (i : ℕ) (hi : i < n) :
    (walk_from_left hn i hi).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk_from_left, Walk.length_concat, ih]

private theorem index_le_add_walk_length {u v : Fin n} (p : (pathGraph n).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
      have hstep := pathGraph_adj.mp hab
      rw [Walk.length_cons]
      omega

private theorem dist_from_left (hn : 0 < n) (v : Fin n) :
    (pathGraph n).dist ⟨0, hn⟩ v = v.val := by
  let p := walk_from_left hn v.val v.isLt
  have hreach : (pathGraph n).Reachable ⟨0, hn⟩ v := ⟨p⟩
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  refine le_antisymm ?_ ?_
  · exact (dist_le p).trans_eq (walk_from_left_length hn v.val v.isLt)
  · have h := index_le_add_walk_length q
    simpa only [Nat.zero_add, hq] using h

private theorem dist_rev {u v : Fin n} (h : (pathGraph n).Reachable u v) :
    (pathGraph n).dist u.rev v.rev = (pathGraph n).dist u v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hrev : (pathGraph n).Reachable u.rev v.rev := ⟨p.map (reflection n).toHom⟩
  obtain ⟨q, hq⟩ := hrev.exists_walk_length_eq_dist
  have forward := dist_le (p.map (reflection n).toHom)
  have backward := dist_le (q.map (reflection n).toHom)
  change (pathGraph n).dist u.rev v.rev ≤ _ at forward
  change (pathGraph n).dist u.rev.rev v.rev.rev ≤ _ at backward
  rw [Walk.length_map, hp] at forward
  simp only [Walk.length_map, hq, Fin.rev_rev] at backward
  exact le_antisymm forward backward

/-- Distance in the graph to the nearer of its first and last vertices. -/
noncomputable def nearest_endpoint_distance (hn : 0 < n) (v : Fin n) : ℕ :=
  min ((pathGraph n).dist v ⟨0, hn⟩) ((pathGraph n).dist v (⟨0, hn⟩ : Fin n).rev)

/-- The coordinate formula equals the minimum of the actual graph distances to
the two endpoints.

Math Workspace anchor: h-c822cef77623d223 -/
theorem depth_eq_endpoint_distances (hn : 0 < n) (v : Fin n) :
    depth v = nearest_endpoint_distance hn v := by
  have hl : (pathGraph n).dist v ⟨0, hn⟩ = v.val := by
    rw [dist_comm]
    exact dist_from_left hn v
  have hreach : (pathGraph n).Reachable ⟨0, hn⟩ v.rev :=
    ⟨walk_from_left hn v.rev.val v.rev.isLt⟩
  have hr : (pathGraph n).dist v (⟨0, hn⟩ : Fin n).rev = v.rev.val := by
    rw [dist_comm]
    have h := dist_rev hreach
    rw [Fin.rev_rev, dist_from_left] at h
    exact h
  simp only [nearest_endpoint_distance, hl, hr, depth]

/-- Vertices with the same depth are equal or related by reflection.

Math Workspace anchor: h-c822cef77623d223 -/
theorem eq_or_reflection_of_depth_eq {u v : Fin n} (h : depth u = depth v) :
    v = u ∨ v = u.rev := by
  rcases (min_choice u.val u.rev.val : depth u = _ ∨ depth u = _) with hu | hu
  · rcases (min_choice v.val v.rev.val : depth v = _ ∨ depth v = _) with hv | hv
    · exact Or.inl (Fin.ext (hv.symm.trans (h.symm.trans hu)))
    · have he : v.rev = u := Fin.ext (hv.symm.trans (h.symm.trans hu))
      exact Or.inr (by simpa only [Fin.rev_rev] using congrArg Fin.rev he)
  · rcases (min_choice v.val v.rev.val : depth v = _ ∨ depth v = _) with hv | hv
    · exact Or.inr (Fin.ext (hv.symm.trans (h.symm.trans hu)))
    · have he : v.rev = u.rev := Fin.ext (hv.symm.trans (h.symm.trans hu))
      exact Or.inl (Fin.rev_injective he)

private theorem depth_le_neighbor_succ {u v : Fin n} (h : (pathGraph n).Adj u v) :
    depth u ≤ depth v + 1 := by
  have hu := u.isLt
  have hv := v.isLt
  have ha := pathGraph_adj.mp h
  simp only [depth, Fin.val_rev, Nat.min_def]
  split <;> split <;> omega

private theorem neighbor_toward_left (v : Fin n) (hv : v.val ≤ v.rev.val)
    (hpos : 0 < depth v) : ∃ w, (pathGraph n).Adj v w ∧ depth w = depth v - 1 := by
  have hp : 0 < v.val := hpos.trans_le (min_le_left _ _)
  let w : Fin n := ⟨v.val - 1, (Nat.sub_le _ _).trans_lt v.isLt⟩
  have hw : w.val ≤ w.rev.val := by
    simp only [Fin.val_rev] at hv ⊢
    change v.val - 1 ≤ n - (v.val - 1 + 1)
    omega
  refine ⟨w, pathGraph_adj.mpr (Or.inr ?_), ?_⟩
  · change v.val - 1 + 1 = v.val
    omega
  · change min w.val w.rev.val = min v.val v.rev.val - 1
    rw [min_eq_left hw, min_eq_left hv]

/-- A non-endpoint has a neighbor in the preceding depth layer.

Math Workspace anchor: h-c822cef77623d223 -/
theorem exists_neighbor_previous_depth (v : Fin n) (hpos : 0 < depth v) :
    ∃ w, (pathGraph n).Adj v w ∧ depth w = depth v - 1 := by
  by_cases hv : v.val ≤ v.rev.val
  · exact neighbor_toward_left v hv hpos
  · have hr : v.rev.val ≤ v.rev.rev.val := by
      rw [Fin.rev_rev]
      omega
    obtain ⟨w, hw, hwd⟩ := neighbor_toward_left v.rev hr (by rwa [depth_rev])
    refine ⟨w.rev, ?_, ?_⟩
    · simpa only [Fin.rev_rev] using (adj_rev v.rev w).mpr hw
    · simpa only [depth_rev] using hwd

private theorem left_degree_one (hn : 2 ≤ n) (v : Fin n) (hv : v.val = 0) :
    (pathGraph n).degree v = 1 := by
  let w : Fin n := ⟨1, by omega⟩
  have hneighbors : (pathGraph n).neighborFinset v = {w} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton]
    constructor
    · intro h
      apply Fin.ext
      change x.val = 1
      omega
    · intro h
      subst x
      left
      change v.val + 1 = 1
      omega
  rw [SimpleGraph.degree, hneighbors, Finset.card_singleton]

private theorem degree_one_of_depth_zero (hn : 2 ≤ n) (v : Fin n) (hv : depth v = 0) :
    (pathGraph n).degree v = 1 := by
  rcases (min_choice v.val v.rev.val : depth v = _ ∨ depth v = _) with h | h
  · exact left_degree_one hn v (h.symm.trans hv)
  · have degreeRev : (pathGraph n).degree v.rev = (pathGraph n).degree v :=
      (reflection n).degree_eq v
    exact degreeRev.symm.trans (left_degree_one hn v.rev (h.symm.trans hv))

private theorem degree_two_of_depth_pos (v : Fin n) (hv : 0 < depth v) :
    (pathGraph n).degree v = 2 := by
  have hl : 0 < v.val := hv.trans_le (min_le_left _ _)
  have hr : v.val + 1 < n := by
    have hrev : 0 < v.rev.val := hv.trans_le (min_le_right _ _)
    rw [Fin.val_rev] at hrev
    omega
  let left : Fin n := ⟨v.val - 1, (Nat.sub_le _ _).trans_lt v.isLt⟩
  let right : Fin n := ⟨v.val + 1, hr⟩
  have hneighbors : (pathGraph n).neighborFinset v = {left, right} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr (Fin.ext h.symm)
      · left
        apply Fin.ext
        change x.val = v.val - 1
        omega
    · rintro (rfl | rfl)
      · right
        change v.val - 1 + 1 = v.val
        omega
      · exact Or.inl rfl
  have hne : left ≠ right := by
    intro h
    have he := congrArg Fin.val h
    change v.val - 1 = v.val + 1 at he
    omega
  rw [SimpleGraph.degree, hneighbors, Finset.card_pair hne]

/-- The predicted color at a given round, represented by a truncated depth. -/
def cutoff (k : ℕ) (v : Fin n) : ℕ := min (depth v) k

private theorem cutoff_rev (k : ℕ) (v : Fin n) : cutoff k v.rev = cutoff k v := by
  simp only [cutoff, depth_rev]

private theorem neighbor_color_of_deep (k : ℕ) {v w : Fin n}
    (hd : k < depth v) (ha : (pathGraph n).Adj v w) : cutoff k w = k := by
  have h := depth_le_neighbor_succ ha
  exact min_eq_right (by omega)

private theorem neighbor_counts_rev (k c : ℕ) (v : Fin n) :
    (((pathGraph n).neighborFinset v).filter (fun x => cutoff k x = c)).card =
      (((pathGraph n).neighborFinset v.rev).filter (fun x => cutoff k x = c)).card := by
  have forward (a x : Fin n)
      (hx : x ∈ ((pathGraph n).neighborFinset a).filter (fun w => cutoff k w = c)) :
      x.rev ∈ ((pathGraph n).neighborFinset a.rev).filter (fun w => cutoff k w = c) := by
    obtain ⟨hneigh, hcolor⟩ := Finset.mem_filter.mp hx
    have ha := ((pathGraph n).mem_neighborFinset a x).mp hneigh
    exact Finset.mem_filter.mpr ⟨((pathGraph n).mem_neighborFinset a.rev x.rev).mpr
      ((adj_rev a x).mpr ha), (cutoff_rev k x).trans hcolor⟩
  refine Finset.card_bij' (fun x _ => x.rev) (fun x _ => x.rev) ?_ ?_
    (fun x _ => Fin.rev_rev x) (fun x _ => Fin.rev_rev x)
  · exact forward v
  · intro x hx
    obtain ⟨hneigh, hcolor⟩ := Finset.mem_filter.mp hx
    have edge := ((pathGraph n).mem_neighborFinset v.rev x).mp hneigh
    have reflected : (pathGraph n).Adj v x.rev := (adj_rev v x.rev).mp (by
      rw [Fin.rev_rev]
      exact edge)
    exact Finset.mem_filter.mpr ⟨((pathGraph n).mem_neighborFinset v x.rev).mpr reflected,
      (cutoff_rev k x).trans hcolor⟩

private theorem reflection_refines_together (k : ℕ) (v : Fin n) :
    same_after_refinement (pathGraph n) (cutoff k) v v.rev :=
  ⟨(cutoff_rev k v).symm, fun c => neighbor_counts_rev k c v⟩

private theorem deep_color_count (k c : ℕ) (v : Fin n) (hdeep : k < depth v) :
    (((pathGraph n).neighborFinset v).filter (fun x => cutoff k x = c)).card =
      if k = c then 2 else 0 := by
  have label (w : Fin n) (hw : w ∈ (pathGraph n).neighborFinset v) : cutoff k w = k :=
    neighbor_color_of_deep k hdeep (((pathGraph n).mem_neighborFinset v w).mp hw)
  by_cases hc : k = c
  · rw [if_pos hc, Finset.filter_true_of_mem (fun w hw => (label w hw).trans hc)]
    exact degree_two_of_depth_pos v (Nat.zero_lt_of_lt hdeep)
  · rw [if_neg hc, Finset.filter_false_of_mem (fun w hw hc' => hc ((label w hw).symm.trans hc')),
      Finset.card_empty]

private theorem boundary_splits_from_deep (hn : 2 ≤ n) {k : ℕ} {u v : Fin n}
    (hu : depth u = k) (hv : k < depth v) :
    ¬same_after_refinement (pathGraph n) (cutoff k) u v := by
  intro same
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have allNeighbors (w : Fin n) :
        (((pathGraph n).neighborFinset w).filter (fun x => cutoff 0 x = 0)).card =
          (pathGraph n).degree w :=
      congrArg Finset.card (Finset.filter_true_of_mem
        (fun x _ => min_eq_right (Nat.zero_le (depth x))))
    have degrees := (allNeighbors u).symm.trans ((same.2 0).trans (allNeighbors v))
    rw [degree_one_of_depth_zero hn u hu, degree_two_of_depth_pos v hv] at degrees
    omega
  · obtain ⟨w, huw, hwd⟩ := exists_neighbor_previous_depth u (by omega)
    have hwcolor : cutoff k w = k - 1 := by
      unfold cutoff
      rw [hwd, hu, min_eq_left (Nat.sub_le _ _)]
    have leftPositive :
        0 < (((pathGraph n).neighborFinset u).filter (fun x => cutoff k x = k - 1)).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
        ⟨((pathGraph n).mem_neighborFinset u w).mpr huw, hwcolor⟩⟩
    have rightEmpty :
        ((pathGraph n).neighborFinset v).filter (fun x => cutoff k x = k - 1) = ∅ := by
      apply Finset.filter_false_of_mem
      intro x hx hcolor
      have hxcolor := neighbor_color_of_deep k hv (((pathGraph n).mem_neighborFinset v x).mp hx)
      have contra := hxcolor.symm.trans hcolor
      omega
    have hcount := same.2 (k - 1)
    rw [rightEmpty, Finset.card_empty] at hcount
    omega

private theorem equal_min_cases {a b k : ℕ} (h : min a k = min b k) :
    a = b ∨ k ≤ a ∧ k ≤ b := by
  simp only [Nat.min_def] at h
  split at h <;> split at h <;> omega

private theorem refinement_is_equivalence {C : Type*} [DecidableEq C] (label : Fin n → C) :
    Equivalence (same_after_refinement (pathGraph n) label) where
  refl _ := ⟨rfl, fun _ => rfl⟩
  symm h := ⟨h.1.symm, fun c => (h.2 c).symm⟩
  trans h j := ⟨h.1.trans j.1, fun c => (h.2 c).trans (j.2 c)⟩

/-- One actual refinement of the truncated-depth classes gives the next
truncation. The new refinement at the boundary is witnessed by a neighbor.

Math Workspace anchor: h-c822cef77623d223 -/
theorem refine_cutoff_iff (hn : 2 ≤ n) (k : ℕ) (u v : Fin n) :
    same_after_refinement (pathGraph n) (cutoff k) u v ↔ cutoff (k + 1) u = cutoff (k + 1) v := by
  constructor
  · intro same
    rcases equal_min_cases (show min (depth u) k = min (depth v) k from same.1) with hd | ⟨hu, hv⟩
    · simp only [cutoff, hd]
    · by_cases hu' : depth u = k
      · by_cases hv' : depth v = k
        · simp only [cutoff, hu', hv']
        · exact (boundary_splits_from_deep hn (u := u) (v := v) hu' (by omega) same).elim
      · by_cases hv' : depth v = k
        · exact (boundary_splits_from_deep hn (u := v) (v := u) hv' (by omega)
            ((refinement_is_equivalence (cutoff k)).symm same)).elim
        · have hU : k + 1 ≤ depth u := by omega
          have hV : k + 1 ≤ depth v := by omega
          simp only [cutoff, min_eq_right hU, min_eq_right hV]
  · intro next
    rcases equal_min_cases (show min (depth u) (k + 1) = min (depth v) (k + 1) from next) with
      hd | ⟨hu, hv⟩
    · rcases eq_or_reflection_of_depth_eq hd with rfl | h
      · exact (refinement_is_equivalence (cutoff k)).refl _
      · rw [h]
        exact reflection_refines_together k u
    · have hU : k < depth u := by omega
      have hV : k < depth v := by omega
      refine ⟨?_, fun c => (deep_color_count k c u hU).trans (deep_color_count k c v hV).symm⟩
      simp only [cutoff, min_eq_right (Nat.le_of_lt hU), min_eq_right (Nat.le_of_lt hV)]

private theorem refinement_preserved_of_label_eq {C D : Type*} [DecidableEq C] [DecidableEq D]
    {old : Fin n → C} {new : Fin n → D}
    (he : ∀ u v, old u = old v ↔ new u = new v) {u v : Fin n}
    (h : same_after_refinement (pathGraph n) old u v) :
    same_after_refinement (pathGraph n) new u v := by
  classical
  refine ⟨(he u v).mp h.1, ?_⟩
  intro c
  by_cases hc : ∃ x, new x = c
  · obtain ⟨z, rfl⟩ := hc
    have filter_eq (a : Fin n) :
        ((pathGraph n).neighborFinset a).filter (fun x => old x = old z) =
          ((pathGraph n).neighborFinset a).filter (fun x => new x = new z) := by
      ext x
      simp only [Finset.mem_filter, he x z]
    have hcount := h.2 (old z)
    rwa [filter_eq u, filter_eq v] at hcount
  · have empty (a : Fin n) :
        ((pathGraph n).neighborFinset a).filter (fun x => new x = c) = ∅ :=
      Finset.filter_false_of_mem fun x _ hx => hc ⟨x, hx⟩
    rw [empty u, empty v]

private theorem refinement_label_invariant {C D : Type*} [DecidableEq C] [DecidableEq D]
    {old : Fin n → C} {new : Fin n → D}
    (he : ∀ u v, old u = old v ↔ new u = new v) (u v : Fin n) :
    same_after_refinement (pathGraph n) old u v ↔ same_after_refinement (pathGraph n) new u v :=
  ⟨refinement_preserved_of_label_eq he, refinement_preserved_of_label_eq (fun a b => (he a b).symm)⟩

private noncomputable def step_label (label : Fin n → Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => same_after_refinement (pathGraph n) label v x)

private theorem mem_step_label (label : Fin n → Finset (Fin n)) (v x : Fin n) :
    x ∈ step_label label v ↔ same_after_refinement (pathGraph n) label v x := by
  classical
  simp only [step_label, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem step_label_eq_iff (label : Fin n → Finset (Fin n)) (u v : Fin n) :
    step_label label u = step_label label v ↔ same_after_refinement (pathGraph n) label u v := by
  have hr := refinement_is_equivalence label
  constructor
  · intro h
    have hv := (mem_step_label label v v).mpr (hr.refl v)
    rw [← h] at hv
    exact (mem_step_label label u v).mp hv
  · intro h
    ext x
    simp only [mem_step_label]
    exact ⟨fun hx => hr.trans (hr.symm h) hx, fun hx => hr.trans h hx⟩

/-- Each round labels a vertex by its actual class, starting with one class.
The successor uses old class membership and neighbor counts.

Math Workspace anchor: h-c822cef77623d223 -/
noncomputable def round_labels (n : ℕ) : ℕ → Fin n → Finset (Fin n)
  | 0 => fun _ => Finset.univ
  | k + 1 => step_label (round_labels n k)

/-- Round equality is exactly equality of the truncated distances to the nearer
endpoint on an actual path graph.

Math Workspace anchor: h-c822cef77623d223 -/
theorem round_labels_eq_iff_cutoff (hn : 2 ≤ n) (k : ℕ) (u v : Fin n) :
    round_labels n k u = round_labels n k v ↔ cutoff k u = cutoff k v := by
  induction k generalizing u v with
  | zero => simp [round_labels, cutoff]
  | succ k ih =>
      change step_label (round_labels n k) u = step_label (round_labels n k) v ↔ _
      exact (step_label_eq_iff _ u v).trans
        ((refinement_label_invariant ih u v).trans (refine_cutoff_iff hn k u v))

/-- The round partition is the classification by the truncated distance to the
nearer endpoint, using the graph metric.

Math Workspace anchor: h-c822cef77623d223 -/
theorem round_labels_eq_iff_actual_distances (hn : 2 ≤ n) (k : ℕ) (u v : Fin n) :
    round_labels n k u = round_labels n k v ↔
      min (nearest_endpoint_distance (by omega : 0 < n) u) k =
        min (nearest_endpoint_distance (by omega : 0 < n) v) k := by
  have hp : 0 < n := by omega
  simpa only [cutoff, depth_eq_endpoint_distances hp] using round_labels_eq_iff_cutoff hn k u v

/-- A partition is stable at round `k` when the next round gives the same
equivalence relation. -/
def stable (n k : ℕ) : Prop :=
  ∀ u v : Fin n, round_labels n (k + 1) u = round_labels n (k + 1) v ↔
    round_labels n k u = round_labels n k v

private theorem depth_le_middle (v : Fin n) : depth v ≤ (n - 1) / 2 := by
  have hv := v.isLt
  simp only [depth, Fin.val_rev, Nat.min_def]
  split <;> omega

private theorem exists_vertex_of_depth (hn : 2 ≤ n) {d : ℕ} (hd : d ≤ (n - 1) / 2) :
    ∃ v : Fin n, depth v = d := by
  let v : Fin n := ⟨d, by omega⟩
  refine ⟨v, ?_⟩
  change min v.val v.rev.val = d
  simp only [Fin.val_rev]
  change min d (n - (d + 1)) = d
  exact min_eq_left (by omega)

/-- Each round before the middle layer has a pair that is split at the next round.

Math Workspace anchor: h-c822cef77623d223 -/
theorem strict_split_before_middle (hn : 2 ≤ n) (k : ℕ) (hk : k < (n - 1) / 2) :
    ∃ u v : Fin n, round_labels n k u = round_labels n k v ∧
      round_labels n (k + 1) u ≠ round_labels n (k + 1) v := by
  obtain ⟨u, hu⟩ := exists_vertex_of_depth hn (Nat.le_of_lt hk)
  obtain ⟨v, hv⟩ := exists_vertex_of_depth hn (Nat.succ_le_of_lt hk)
  refine ⟨u, v, (round_labels_eq_iff_cutoff hn k u v).mpr ?_, ?_⟩
  · simp only [cutoff, hu, hv, min_self, min_eq_right (Nat.le_succ k)]
  · intro h
    have hcut := (round_labels_eq_iff_cutoff hn (k + 1) u v).mp h
    simp only [cutoff, hu, hv, min_self, min_eq_left (Nat.le_succ k)] at hcut
    omega

/-- All rounds at or after the middle layer have the stable partition.

Math Workspace anchor: h-c822cef77623d223 -/
theorem stable_iff_middle_le (hn : 2 ≤ n) (k : ℕ) :
    stable n k ↔ (n - 1) / 2 ≤ k := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨u, v, hsame, hsplit⟩ := strict_split_before_middle hn k (Nat.lt_of_not_ge hlt)
    exact hsplit ((h u v).mpr hsame)
  · intro hk u v
    rw [round_labels_eq_iff_cutoff hn (k + 1), round_labels_eq_iff_cutoff hn k]
    have hu := (depth_le_middle u).trans hk
    have hv := (depth_le_middle v).trans hk
    have hu' : depth u ≤ k + 1 := by omega
    have hv' : depth v ≤ k + 1 := by omega
    simp only [cutoff, min_eq_left hu, min_eq_left hv, min_eq_left hu', min_eq_left hv']

/-- The first stable partition occurs at round `(n - 1) / 2`.

Math Workspace anchor: h-c822cef77623d223 -/
theorem first_stable_round (hn : 2 ≤ n) :
    stable n ((n - 1) / 2) ∧ ∀ k < (n - 1) / 2, ¬stable n k :=
  ⟨(stable_iff_middle_le hn _).mpr le_rfl,
    fun k hk hs => (Nat.not_le_of_lt hk) ((stable_iff_middle_le hn k).mp hs)⟩

/-- On the two-vertex path, the initial partition is already stable.

Math Workspace anchor: h-c822cef77623d223 -/
theorem path_two_stable_initially : stable 2 0 :=
  (stable_iff_middle_le (by decide) 0).mpr (by decide)

end MathLibrary.Combinatorics.PathRefinement
