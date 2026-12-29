import MathLibrary.NetworkFlow.CapacityScalingAugmentation
import MathLibrary.NetworkFlow.EdmondsKarpExecutionSpec
import Mathlib.Tactic.Ring

/-! # Correctness of the actual integral threshold round -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.CapacityScaling

open EdmondsKarpExecution (State Trial advanceOnRoute shortest_of_distance)
open IndexedPathAugmentation
open Network Quiver

variable {n m : Nat}

/-- Math Workspace anchor: h-43be08a4b408922e -/
abbrev asReal (v : Vector ℤ m) : Fin m → ℝ := fun e => v.get e

/-- An auxiliary real table for the proof of BFS correctness. Subtracting the threshold
minus one from both directional slacks makes the integer eligibility test a positivity test.

Math Workspace anchor: h-43be08a4b408922e -/
noncomputable def shiftedCapacity (cap : Vector ℤ m) (d : ℕ) : Vector ℝ m :=
  Vector.ofFn fun e => asReal cap e - 2 * ((d : ℝ) - 1)

/-- Math Workspace anchor: h-43be08a4b408922e -/
noncomputable def shiftedFlow (flow : Vector ℤ m) (d : ℕ) : Vector ℝ m :=
  Vector.ofFn fun e => asReal flow e - ((d : ℝ) - 1)

private theorem shiftedCapacity_get (cap : Vector ℤ m) (d : ℕ) (e : Fin m) :
    (shiftedCapacity cap d).get e = asReal cap e - 2 * ((d : ℝ) - 1) := by
  simp [shiftedCapacity, Vector.get]

private theorem shiftedFlow_get (flow : Vector ℤ m) (d : ℕ) (e : Fin m) :
    (shiftedFlow flow d).get e = asReal flow e - ((d : ℝ) - 1) := by
  simp [shiftedFlow, Vector.get]

/-- Math Workspace anchor: h-43be08a4b408922e -/
theorem residual_cast (cap flow : Vector ℤ m) (a : ResidualLabel m) :
    cost_residual_capacity (fun _ => 0) (asReal cap) (asReal flow) a = ((slack cap flow a : ℤ) : ℝ) := by
  cases a <;> simp [asReal, cost_residual_capacity, slack]

private theorem shifted_residual (cap flow : Vector ℤ m) (d : ℕ) (a : ResidualLabel m) :
    cost_residual_capacity (fun _ => 0) (shiftedCapacity cap d).get (shiftedFlow flow d).get a =
      ((slack cap flow a : ℤ) : ℝ) - ((d : ℝ) - 1) := by
  cases a with
  | inl e =>
      simp [cost_residual_capacity, shiftedCapacity_get, shiftedFlow_get, asReal, slack]
      ring
  | inr e => simp [cost_residual_capacity, shiftedFlow_get, asReal, slack]

private theorem int_threshold (z : ℤ) (d : ℕ) :
    (d : ℤ) ≤ z ↔ 0 < (z : ℝ) - ((d : ℝ) - 1) := by
  have fact : ((d : ℝ) - 1) = (((d : ℤ) - 1 : ℤ) : ℝ) := by simp
  rw [sub_pos, fact, Int.cast_lt]
  omega

/-- No auxiliary table is built by the program. The proof compares the boolean threshold
test to the positive slack predicate on the shifted tables.

Math Workspace anchor: h-43be08a4b408922e -/
theorem eligible_eq_shifted (cap flow : Vector ℤ m) (d : ℕ) [DecidableLT ℝ] :
    eligible cap flow d = IndexedNetwork.residualOpen (shiftedCapacity cap d) (shiftedFlow flow d) := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [eligible, decide_eq_true_eq, IndexedNetwork.residualOpen_eq_true_iff, shifted_residual]
  exact int_threshold (slack cap flow a) d

private theorem shifted_step (G : IndexedNetwork n m) (cap flow : Vector ℤ m) (d : ℕ)
    {v w : Fin n} (step : G.network.ThresholdStep (asReal cap) (asReal flow) d v w) :
    G.network.ResidualStep (shiftedCapacity cap d).get (shiftedFlow flow d).get v w := by
  obtain ⟨a, tail, head, live⟩ := step
  have bound : (d : ℤ) ≤ slack cap flow a := by
    rw [residual_cast] at live
    exact_mod_cast live
  have positive : 0 <
      cost_residual_capacity (fun _ => 0) (shiftedCapacity cap d).get (shiftedFlow flow d).get a := by
    rw [shifted_residual]
    exact (int_threshold _ _).mp bound
  cases a with
  | inl e =>
      change G.network.tail e = v at tail
      change G.network.head e = w at head
      subst v
      subst w
      exact .forward e (sub_pos.mp positive)
  | inr e =>
      change G.network.head e = v at tail
      change G.network.tail e = w at head
      subst v
      subst w
      exact .backward e (by simpa [cost_residual_capacity] using positive)

private theorem leastSlack_cast {A : Type*} [DecidableLE ℝ] (amount : A → ℤ) (path : List A) :
    (leastSlack (fun a => (amount a : ℝ)) path).1 =
      (leastSlack amount path).1.map (fun z : ℤ => (z : ℝ)) := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
      cases integral : (leastSlack amount rest).1 with
      | none =>
          have real : (leastSlack (fun a => (amount a : ℝ)) rest).1 = none := by
            rw [ih, integral]
            rfl
          simp [leastSlack, integral, real]
      | some r =>
          have real : (leastSlack (fun a => (amount a : ℝ)) rest).1 = some (r : ℝ) := by
            rw [ih, integral]
            rfl
          simp only [leastSlack, integral, real, Option.map_some]
          by_cases comparison : amount a ≤ r
          · rw [if_pos comparison, if_pos (show (amount a : ℝ) ≤ r by exact_mod_cast comparison)]
          · have opposite : ¬ (amount a : ℝ) ≤ r := fun h => comparison (by exact_mod_cast h)
            rw [if_neg comparison, if_neg opposite]

private theorem updateFlow_shifted (flow : Vector ℤ m) (d : ℕ) (r : ℤ) (labels : List (ResidualLabel m)) :
    (shiftedFlow (updateFlow flow r labels).1 d).get =
      (countedPathUpdate (shiftedFlow flow d).get (r : ℝ) labels).1 := by
  induction labels with
  | nil => rfl
  | cons a rest ih =>
      let tail := (updateFlow flow r rest).1
      let realTail := (countedPathUpdate (shiftedFlow flow d).get (r : ℝ) rest).1
      have eqTail (e : Fin m) : (shiftedFlow tail d).get e = realTail e := congrFun ih e
      funext index
      cases a with
      | inl e =>
          change (shiftedFlow (tail.set e.val (tail.get e + r) e.isLt) d).get index =
            Function.update realTail e (realTail e + r) index
          simp only [shiftedFlow_get, asReal, set_get]
          by_cases equal : index = e
          · subst index
            rw [Function.update_self, Function.update_self, ← eqTail e, shiftedFlow_get, Int.cast_add]
            ring
          · rw [Function.update_of_ne equal, Function.update_of_ne equal, ← eqTail index, shiftedFlow_get]
      | inr e =>
          change (shiftedFlow (tail.set e.val (tail.get e - r) e.isLt) d).get index =
            Function.update realTail e (realTail e - r) index
          simp only [shiftedFlow_get, asReal, set_get]
          by_cases equal : index = e
          · subst index
            rw [Function.update_self, Function.update_self, ← eqTail e, shiftedFlow_get, Int.cast_sub]
            ring
          · rw [Function.update_of_ne equal, Function.update_of_ne equal, ← eqTail index, shiftedFlow_get]

private theorem real_update (G : IndexedNetwork n m) (cap flow : Vector ℤ m) (d : ℕ) (r : ℤ)
    {source target : Fin n} (distinct : source ≠ target)
    (feasible : G.network.FeasibleFlow source target (asReal cap) (asReal flow))
    (p : G.network.CapacityResidualPath (shiftedCapacity cap d).get (shiftedFlow flow d).get source target)
    (simpleShortest : G.network.IsShortestAugmentingPath p) (positive : 0 ≤ r)
    (within : ∀ a ∈ G.network.capacityPathLabels p, (r : ℝ) ≤ ((slack cap flow a : ℤ) : ℝ)) :
    let updated := (updateFlow flow r (G.network.capacityPathLabels p)).1
    G.network.FeasibleFlow source target (asReal cap) (asReal updated) ∧
    G.network.flow_value source (asReal updated) = G.network.flow_value source (asReal flow) + r := by
  let labels := G.network.capacityPathLabels p
  let updated := (updateFlow flow r labels).1
  let before := (shiftedFlow flow d).get
  let next := (shiftedFlow updated d).get
  let bounds := (shiftedCapacity cap d).get
  have lifted : next = G.network.augmented_flow p (r : ℝ) :=
    (updateFlow_shifted flow d r labels).trans (G.network.countedPathUpdate_eq_augmentation p r)
  have affine : asReal updated = asReal flow + (r : ℝ) • G.network.residual_path_adjustment p := by
    funext e
    have eq := congrFun lifted e
    change (shiftedFlow updated d).get e = G.network.augmented_flow p (r : ℝ) e at eq
    rw [shiftedFlow_get, augmented_flow, shiftedFlow_get] at eq
    change asReal updated e = asReal flow e + (r : ℝ) * G.network.residual_path_adjustment p e
    linarith
  have oldSlack (a : ResidualLabel m) :
      0 ≤ cost_residual_capacity (fun _ => 0) (asReal cap) (asReal flow) a := by
    cases a with
    | inl e => exact sub_nonneg.mpr (feasible.1 e).2
    | inr e => simpa [cost_residual_capacity] using (feasible.1 e).1
  have shiftedAfter (a : ResidualLabel m) :
      cost_residual_capacity (fun _ => 0) bounds next a =
        cost_residual_capacity (fun _ => 0) (asReal cap) (asReal updated) a - ((d : ℝ) - 1) := by
    rw [residual_cast]
    exact shifted_residual cap updated d a
  have shiftedBefore (a : ResidualLabel m) :
      cost_residual_capacity (fun _ => 0) bounds before a =
        cost_residual_capacity (fun _ => 0) (asReal cap) (asReal flow) a - ((d : ℝ) - 1) := by
    rw [residual_cast]
    exact shifted_residual cap flow d a
  have nonnegative (a : ResidualLabel m) :
      0 ≤ cost_residual_capacity (fun _ => 0) (asReal cap) (asReal updated) a := by
    by_cases used : a ∈ labels
    · have change := G.network.residual_capacity_used_after_augmentation simpleShortest used (r : ℝ)
      rw [← lifted] at change
      rw [shiftedAfter, shiftedBefore] at change
      have capBound := within a used
      rw [← residual_cast] at capBound
      linarith
    · have leShift : cost_residual_capacity (fun _ => 0) bounds before a ≤
          cost_residual_capacity (fun _ => 0) bounds next a := by
        apply le_of_not_gt
        intro lower
        have higher : cost_residual_capacity (fun _ => 0) bounds before a.swap <
            cost_residual_capacity (fun _ => 0) bounds next a.swap := by
          cases a <;> simp [cost_residual_capacity] at lower ⊢ <;> linarith
        rw [lifted] at higher
        have reverse := G.network.reverse_label_used_of_capacity_increase simpleShortest
          (show 0 ≤ (r : ℝ) by exact_mod_cast positive) higher
        exact used (by simpa using reverse)
      rw [shiftedAfter, shiftedBefore] at leShift
      linarith [oldSlack a]
  have balance (v : Fin n) := (G.network.residual_path_adjustment_spec (fun _ => 0) p).2.2.1 v
  refine ⟨⟨fun e => ?_, fun v hs ht => ?_⟩, ?_⟩
  · exact ⟨(by simpa [cost_residual_capacity] using nonnegative (.inr e)), sub_nonneg.mp (nonnegative (.inl e))⟩
  · change G.network.divergence (asReal updated) v = 0
    rw [affine]
    change G.network.divergence (fun e => asReal flow e + ((r : ℝ) • G.network.residual_path_adjustment p) e) v = 0
    rw [G.network.divergence_add, G.network.divergence_smul, balance, if_neg hs.symm,
      if_neg ht.symm, feasible.2 v hs ht, sub_self, mul_zero, add_zero]
  · change G.network.divergence (asReal updated) source = G.network.divergence (asReal flow) source + r
    rw [affine]
    change G.network.divergence (fun e => asReal flow e + ((r : ℝ) • G.network.residual_path_adjustment p) e)
      source = _
    rw [G.network.divergence_add, G.network.divergence_smul, balance, if_pos rfl, if_neg distinct.symm, sub_zero, mul_one]

/-- The actual route chosen in the graph of eligible labels and its entire integral
bottleneck update. Positive slack of the auxiliary table is exactly original eligibility.

Math Workspace anchor: h-43be08a4b408922e -/
def BottleneckPush (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n) (d : ℕ)
    (old new : Vector ℤ m) : Prop :=
  ∃ (path : G.network.CapacityResidualPath (shiftedCapacity cap d).get
      (shiftedFlow old d).get source target) (r : ℤ),
    G.network.IsShortestAugmentingPath path ∧ (d : ℤ) ≤ r ∧
      (∀ a ∈ G.network.capacityPathLabels path, r ≤ slack cap old a) ∧
      (∃ a ∈ G.network.capacityPathLabels path, slack cap old a = r) ∧
      new = (updateFlow old r (G.network.capacityPathLabels path)).1

/-- Math Workspace anchor: h-43be08a4b408922e -/
structure TrialCorrect (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n) (d : ℕ)
    (old : State ℤ n m) (out : Trial ℤ n m) : Prop where
  work_bound : out.work ≤ 19 + 47 * m
  success : out.sent = true →
    G.network.FeasibleFlow source target (asReal cap) (asReal out.state.flow) ∧
      G.network.flow_value source (asReal old.flow) + d ≤ G.network.flow_value source (asReal out.state.flow)
  exact_push : out.sent = true → BottleneckPush G cap source target d old.flow out.state.flow
  failure : out.sent = false → out.state.flow = old.flow ∧
    ¬ G.network.ThresholdReachable (asReal cap) (asReal old.flow) d source target

/-- The actual threshold round either sends the least true residual capacity of its
chosen eligible path, or witnesses that no eligible path remains. It writes integral
arc values and gains at least the threshold in net source flow.

Math Workspace anchor: h-43be08a4b408922e

Math Workspace anchor: h-43be08a4b408922e -/
theorem trial_correct (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n)
    (distinct : source ≠ target) (d : ℕ) (positive : 0 < d) (state : State ℤ n m)
    (feasible : G.network.FeasibleFlow source target (asReal cap) (asReal state.flow)) :
    TrialCorrect G cap source target d state (trial G G.preprocess.1 cap source target d state) := by
  classical
  let c := shiftedCapacity cap d
  let f := shiftedFlow state.flow d
  let live := eligible cap state.flow d
  let searched := AdjacencyBFS.search G G.preprocess.1 live source state.visits
  let route := AdjacencyBFS.recover G source target searched.table
  have equiv : IndexedNetwork.residualOpen c f = live := (eligible_eq_shifted cap state.flow d).symm
  have searchWork := AdjacencyBFS.search_and_recover_work G c f source target state.visits
  rw [equiv] at searchWork
  have hwork : searched.work + route.2 ≤ 15 + 37 * m := searchWork
  have path := AdjacencyBFS.recover_shortest G c f source target state.visits
  rw [equiv] at path
  obtain ⟨reached, missed⟩ := path
  by_cases found : searched.table.Seen target
  · obtain ⟨p, output, distance⟩ := reached found
    have shortest := shortest_of_distance G.network p distance
    let labels := G.network.capacityPathLabels p
    have recovered : route.1 = some labels := congrArg Prod.fst output
    have len : labels.length ≤ m := by simpa using G.network.shortest_path_label_count_le shortest
    have nonempty : labels ≠ [] := by
      change G.network.capacityPathLabels p ≠ []
      cases p with
      | nil => exact (distinct rfl).elim
      | cons p a => simp [capacityPathLabels]
    let amount := slack cap state.flow
    let scan := leastSlack amount labels
    have existsAmount : ∃ r, scan.1 = some r := by
      cases selected : scan.1 with
      | none => exact (nonempty ((leastSlack_none amount labels).mp selected)).elim
      | some r => exact ⟨r, rfl⟩
    obtain ⟨r, selected⟩ := existsAmount
    let updated := updateFlow state.flow r labels
    have trialValue : trial G G.preprocess.1 cap source target d state =
        ⟨⟨updated.1, searched.table⟩, true, searched.work + route.2 + 4 + scan.2 + updated.2⟩ := by
      change advanceOnRoute cap state.flow searched route = _
      rw [advanceOnRoute, recovered]
      dsimp only
      rw [show (leastSlack (slack cap state.flow) labels).1 = some r from selected]
    have hreal : (leastSlack (fun a => (amount a : ℝ)) labels).1 = some (r : ℝ) := by
      rw [leastSlack_cast, show (leastSlack amount labels).1 = some r from selected]
      rfl
    obtain ⟨least, a, used, attains⟩ := leastSlack_real (fun a => (amount a : ℝ)) labels r hreal
    have had := G.network.label_positive_capacity p a used
    change 0 < cost_residual_capacity (fun _ => 0) (shiftedCapacity cap d).get (shiftedFlow state.flow d).get a at had
    rw [shifted_residual] at had
    have atLeastSlack : (d : ℤ) ≤ amount a := (int_threshold _ _).mpr had
    have eqInt : amount a = r := by exact_mod_cast attains
    have atLeast : (d : ℤ) ≤ r := eqInt ▸ atLeastSlack
    have positiveR : 0 < r := by omega
    have actual := real_update G cap state.flow d r distinct feasible p shortest positiveR.le least
    have scancost : scan.2 ≤ 5 * labels.length := leastSlack_work amount labels
    have writecost : updated.2 = 5 * labels.length := updateFlow_work state.flow r labels
    rw [trialValue]
    refine ⟨?_, fun _ => ⟨actual.1, ?_⟩, fun _ => ?_, by simp⟩
    · change searched.work + route.2 + 4 + scan.2 + updated.2 ≤ 19 + 47 * m
      omega
    · change G.network.flow_value source (asReal state.flow) + d ≤ G.network.flow_value source (asReal updated.1)
      rw [actual.2]
      have lower : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast atLeast
      linarith
    · refine ⟨p, r, shortest, atLeast, fun a ha => ?_, ⟨a, used, eqInt⟩, rfl⟩
      have h := least a ha
      change (r : ℝ) ≤ ((slack cap state.flow a : ℤ) : ℝ) at h
      exact_mod_cast h
  · obtain ⟨noResult, noPath⟩ := missed found
    have recovered : route.1 = none := congrArg Prod.fst noResult
    have stops : ¬ G.network.ThresholdReachable (asReal cap) (asReal state.flow) d source target := by
      intro walk
      have shiftedWalk := Relation.ReflTransGen.mono (fun _ _ h => shifted_step G cap state.flow d h) walk
      obtain ⟨p⟩ := G.network.residual_reachable_iff_capacity_path.mp shiftedWalk
      exact noPath p
    have trialValue : trial G G.preprocess.1 cap source target d state =
        ⟨⟨state.flow, searched.table⟩, false, searched.work + route.2 + 4⟩ := by
      change advanceOnRoute cap state.flow searched route = _
      rw [advanceOnRoute, recovered]
    rw [trialValue]
    exact ⟨by change searched.work + route.2 + 4 ≤ 19 + 47 * m; omega,
      by simp, by simp, fun _ => ⟨rfl, stops⟩⟩

end MathLibrary.NetworkFlow.CapacityScaling
