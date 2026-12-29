import MathLibrary.NetworkFlow.EdmondsKarpCount

open Quiver

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Scan the actual path labels, charging one residual subtraction per label and
one comparison per noninitial minimum.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
noncomputable def countedBottleneck (cap f : E → ℝ) : List (E ⊕ E) → Option ℝ × ℕ
  | [] => (none, 0)
  | a :: as =>
    let old := countedBottleneck cap f as
    let c := cost_residual_capacity (fun _ => 0) cap f a
    match old.1 with
    | none => (some c, old.2 + 1)
    | some r => (some (min c r), old.2 + 2)

/-- The counted scan returns the actual least residual capacity, and uses at most
two arithmetic operations per label.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem countedBottleneck_spec (cap f : E → ℝ) (labels : List (E ⊕ E)) :
    (countedBottleneck cap f labels).2 ≤ 2 * labels.length ∧
    ((countedBottleneck cap f labels).1 = none ↔ labels = []) ∧
    ∀ r, (countedBottleneck cap f labels).1 = some r →
      (∀ a ∈ labels, r ≤ cost_residual_capacity (fun _ => 0) cap f a) ∧
      ∃ a ∈ labels, cost_residual_capacity (fun _ => 0) cap f a = r := by
  induction labels with
  | nil => simp [countedBottleneck]
  | cons a labels ih =>
    cases hh : (countedBottleneck cap f labels).1 with
    | none =>
      have hz := ih.2.1.mp hh
      subst labels
      simp [countedBottleneck]
    | some q =>
      have hr := ih.2.2 q hh
      refine ⟨?_, by simp [countedBottleneck, hh], ?_⟩
      · have hc := ih.1
        simp only [countedBottleneck, hh, List.length_cons]
        omega
      · intro r h
        have he : min (cost_residual_capacity (fun _ => 0) cap f a) q = r := by
          simpa [countedBottleneck, hh] using h
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact he ▸ min_le_left _ _
          · exact he ▸ (min_le_right _ _).trans (hr.1 b hb)
        · by_cases hmin : cost_residual_capacity (fun _ => 0) cap f a ≤ q
          · exact ⟨a, List.mem_cons_self, (min_eq_left hmin).symm.trans he⟩
          · obtain ⟨b, hb, hbq⟩ := hr.2
            exact ⟨b, List.mem_cons_of_mem _ hb, hbq.trans ((min_eq_right (le_of_not_ge hmin)).symm.trans he)⟩

variable [DecidableEq E]

/-- Update just the original arc of each visited label, charging one addition or subtraction.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
def countedPathUpdate (f : E → ℝ) (r : ℝ) : List (E ⊕ E) → (E → ℝ) × ℕ
  | [] => (f, 0)
  | a :: as =>
    let old := countedPathUpdate f r as
    match a with
    | .inl e => (Function.update old.1 e (old.1 e + r), old.2 + 1)
    | .inr e => (Function.update old.1 e (old.1 e - r), old.2 + 1)

/-- Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem countedPathUpdate_operations (f : E → ℝ) (r : ℝ) (labels : List (E ⊕ E)) :
    (countedPathUpdate f r labels).2 = labels.length := by
  induction labels with
  | nil => rfl
  | cons a labels ih => cases a <;> simp [countedPathUpdate, ih]

/-- The concrete update scan produces the same flow as the signed residual augmentation.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem countedPathUpdate_eq_augmentation {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) (r : ℝ) :
    (countedPathUpdate f r (G.capacityPathLabels p)).1 = G.augmented_flow p r := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil =>
    funext e
    simp [countedPathUpdate, capacityPathLabels, augmented_flow, residual_path_adjustment]
  | cons p a ih =>
    change (countedPathUpdate f r (a.val :: G.capacityPathLabels p)).1 = _
    cases h : a.val with
    | inl e =>
      change Function.update (countedPathUpdate f r (G.capacityPathLabels p)).1 e
        ((countedPathUpdate f r (G.capacityPathLabels p)).1 e + r) = _
      rw [ih]
      funext x
      unfold augmented_flow
      rw [G.residual_path_adjustment_cons]
      by_cases he : x = e
      · subst x
        simp [h, residual_unit_adjustment]
        ring
      · simp [h, he, residual_unit_adjustment, Function.update_of_ne]
    | inr e =>
      change Function.update (countedPathUpdate f r (G.capacityPathLabels p)).1 e
        ((countedPathUpdate f r (G.capacityPathLabels p)).1 e - r) = _
      rw [ih]
      funext x
      unfold augmented_flow
      rw [G.residual_path_adjustment_cons]
      by_cases he : x = e
      · subst x
        simp [h, residual_unit_adjustment]
        ring
      · simp [h, he, residual_unit_adjustment, Function.update_of_ne]

variable [Fintype E] [DecidableEq V]

/-- A shortest bottleneck step instrumented by its actual minimum scan and its original-arc update.
The counter measures just those two operations on the chosen path.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
def CountedShortestBottleneckStep (cap : E → ℝ) (s t : V)
    (x y : (E → ℝ) × ℕ) : Prop :=
  G.ShortestBottleneckStep cap s t x.1 y.1 ∧
  ∃ (p : G.CapacityResidualPath cap x.1 s t) (r : ℝ),
    G.IsShortestAugmentingPath p ∧
      (countedBottleneck cap x.1 (G.capacityPathLabels p)).1 = some r ∧
      (countedPathUpdate x.1 r (G.capacityPathLabels p)).1 = y.1 ∧
      y.2 = x.2 + (countedBottleneck cap x.1 (G.capacityPathLabels p)).2 +
        (countedPathUpdate x.1 r (G.capacityPathLabels p)).2

/-- The concrete path scans implement each augmented flow with at most three m operations.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem exists_counted_shortest_bottleneck_step {cap f f' : E → ℝ} {s t : V}
    (step : G.ShortestBottleneckStep cap s t f f') (before : ℕ) :
    ∃ after, G.CountedShortestBottleneckStep cap s t (f, before) (f', after) ∧
      after ≤ before + 3 * Fintype.card E := by
  have hstep := step
  obtain ⟨_, p, r, hp, _, hbound, ⟨a, ha, hcap⟩, heq⟩ := hstep
  let labels := G.capacityPathLabels p
  let scan := countedBottleneck cap f labels
  have hs := countedBottleneck_spec cap f labels
  have hsome : ∃ x, scan.1 = some x := by
    cases hh : scan.1 with
    | none =>
      have hz : labels = [] := hs.2.1.mp hh
      change a ∈ labels at ha
      simp [hz] at ha
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hsome
  obtain ⟨hmin, b, hb, hbcap⟩ := hs.2.2 x hx
  have hxr : x = r := le_antisymm ((hmin a ha).trans_eq hcap) ((hbound b hb).trans_eq hbcap)
  have hscan : scan.1 = some r := hxr ▸ hx
  let update := countedPathUpdate f r labels
  have hu : update.1 = f' := (G.countedPathUpdate_eq_augmentation p r).trans heq.symm
  have hcount : update.2 = labels.length := countedPathUpdate_operations f r labels
  have hlength : labels.length ≤ Fintype.card E := G.shortest_path_label_count_le hp
  refine ⟨before + scan.2 + update.2, ⟨step, p, r, hp, hscan, hu, rfl⟩, ?_⟩
  have hscanCount : scan.2 ≤ 2 * labels.length := hs.1
  omega

/-- Every actual run admits an instrumented version with at most three m arithmetic operations
per successful path, for the bottleneck scan and the original arc updates.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem exists_counted_edmondsKarpPathRun {cap f f' : E → ℝ} {s t : V}
    {k : ℕ} (h : TransitionRun (G.ShortestBottleneckStep cap s t) k f f') (before : ℕ) :
    ∃ after, TransitionRun (G.CountedShortestBottleneckStep cap s t) k (f, before) (f', after) ∧
      after ≤ before + (3 * Fintype.card E) * k := by
  induction h generalizing before with
  | nil => exact ⟨before, .nil _, by simp⟩
  | @cons u v w k hstep _ ih =>
    obtain ⟨next, hnext, hcost⟩ := G.exists_counted_shortest_bottleneck_step hstep before
    obtain ⟨after, hafter, htotal⟩ := ih next
    refine ⟨after, .cons hnext hafter, ?_⟩
    rw [Nat.mul_succ]
    omega

variable [Fintype V]

/-- Across a whole shortest-augmentation run, the bottleneck and update arithmetic alone is
bounded by three m times the augmentation bound.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem edmondsKarp_path_arithmetic_bound {cap f f' : E → ℝ} {s t : V} {k : ℕ}
    (h : TransitionRun (G.ShortestBottleneckStep cap s t) k f f') :
    ∃ ops, TransitionRun (G.CountedShortestBottleneckStep cap s t) k (f, 0) (f', ops) ∧
      ops ≤ (3 * Fintype.card E) * ((2 * Fintype.card E) * (4 * Fintype.card V + 1)) := by
  obtain ⟨ops, htrace, hcost⟩ := G.exists_counted_edmondsKarpPathRun h 0
  have hcount := G.edmondsKarp_augmentation_count_le h
  exact ⟨ops, htrace, (by simpa using hcost : ops ≤ (3 * Fintype.card E) * k).trans
    (Nat.mul_le_mul_left _ hcount)⟩

end MathLibrary.NetworkFlow.Network
