import MathLibrary.NetworkFlow.ShortestAugmentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # A longer augmentation that decreases a residual distance -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

open Quiver

/-- The five chain arcs come first; the last arc is the shortcut from the source to v.

Math Workspace anchor: h-4a4ab4848ffafabb -/
def long_augmentation_network : Network (Fin 6) (Fin 6) where
  tail := ![0, 1, 2, 3, 4, 0]
  head := ![1, 2, 3, 4, 5, 4]

def unit_capacity (_ : Fin 6) : ℝ := 1

def zero_amount (_ : Fin 6) : ℝ := 0

private def unused_forward_arrow (e : Fin 6) :
    long_augmentation_network.CapacityResidualArrow unit_capacity zero_amount
      (long_augmentation_network.tail e) (long_augmentation_network.head e) :=
  ⟨.inl e, by norm_num [cost_residual_capacity, unit_capacity, zero_amount], rfl, rfl⟩

/-- The specified initial augmentation uses five actual original arcs in order.

Math Workspace anchor: h-4a4ab4848ffafabb -/
def long_augmentation_path :
    long_augmentation_network.CapacityResidualPath unit_capacity zero_amount 0 5 := by
  letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity zero_amount
  exact ((((Path.nil.cons (unused_forward_arrow 0)).cons (unused_forward_arrow 1)).cons
    (unused_forward_arrow 2)).cons (unused_forward_arrow 3)).cons (unused_forward_arrow 4)

def long_augmentation_flow : Fin 6 → ℝ :=
  long_augmentation_network.augmented_flow long_augmentation_path 1

/-- The push saturates the five chain arcs and leaves the unused shortcut empty.

Math Workspace anchor: h-4a4ab4848ffafabb -/
theorem long_augmentation_flow_eq : long_augmentation_flow = ![1, 1, 1, 1, 1, 0] := by
  letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity zero_amount
  have nil_adjustment : long_augmentation_network.residual_path_adjustment
      (Path.nil : long_augmentation_network.CapacityResidualPath unit_capacity zero_amount 0 0) =
      (fun _ => 0) := by
    simp [residual_path_adjustment]
    rfl
  have step {v w : Fin 6} (p : Path 0 v) (a : v ⟶ w) :=
    long_augmentation_network.residual_path_adjustment_cons
      (lower := fun _ => 0) (upper := unit_capacity) (f := zero_amount) p a
  let p0 : Path (0 : Fin 6) 0 := Path.nil
  let p1 : Path (0 : Fin 6) 1 := p0.cons (unused_forward_arrow 0)
  let p2 : Path (0 : Fin 6) 2 := p1.cons (unused_forward_arrow 1)
  let p3 : Path (0 : Fin 6) 3 := p2.cons (unused_forward_arrow 2)
  let p4 : Path (0 : Fin 6) 4 := p3.cons (unused_forward_arrow 3)
  let p5 : Path (0 : Fin 6) 5 := p4.cons (unused_forward_arrow 4)
  funext e
  simp only [long_augmentation_flow, augmented_flow, zero_amount, one_mul, zero_add]
  change long_augmentation_network.residual_path_adjustment p5 e = _
  rw [step (v := 4) (w := 5) p4 (unused_forward_arrow 4),
    step (v := 3) (w := 4) p3 (unused_forward_arrow 3),
    step (v := 2) (w := 3) p2 (unused_forward_arrow 2),
    step (v := 1) (w := 2) p1 (unused_forward_arrow 1),
    step (v := 0) (w := 1) p0 (unused_forward_arrow 0), nil_adjustment]
  fin_cases e <;> norm_num [unused_forward_arrow, residual_unit_adjustment, Fin.ext_iff]

/-- The updated amounts give a feasible source-sink flow.

Math Workspace anchor: h-4a4ab4848ffafabb -/
theorem long_augmentation_feasible :
    long_augmentation_network.FeasibleFlow 0 5 unit_capacity long_augmentation_flow := by
  rw [long_augmentation_flow_eq]
  refine ⟨?_, ?_⟩
  · intro e
    fin_cases e <;> norm_num [unit_capacity]
  · intro v not_source not_sink
    fin_cases v
    · exact (not_source rfl).elim
    · norm_num [divergence, outflow, inflow, long_augmentation_network, Fin.sum_univ_succ, Fin.ext_iff]
    · norm_num [divergence, outflow, inflow, long_augmentation_network, Fin.sum_univ_succ, Fin.ext_iff]
    · norm_num [divergence, outflow, inflow, long_augmentation_network, Fin.sum_univ_succ, Fin.ext_iff]
    · norm_num [divergence, outflow, inflow, long_augmentation_network, Fin.sum_univ_succ, Fin.ext_iff]
    · exact (not_sink rfl).elim

private def layer_before : Fin 6 → ℕ := ![0, 1, 2, 3, 1, 2]

private def layer_after : Fin 6 → ℕ := ![0, 4, 3, 2, 1, 0]

private theorem before_arrow_bound (a : Fin 6 ⊕ Fin 6)
    (ha : 0 < cost_residual_capacity (fun _ => 0) unit_capacity zero_amount a) :
    layer_before (long_augmentation_network.cost_residual_network.head a) ≤
      layer_before (long_augmentation_network.cost_residual_network.tail a) + 1 := by
  cases a with
  | inl e => fin_cases e <;> decide
  | inr e => norm_num [cost_residual_capacity, zero_amount] at ha

private theorem after_arrow_bound (a : Fin 6 ⊕ Fin 6)
    (ha : 0 < cost_residual_capacity (fun _ => 0) unit_capacity long_augmentation_flow a) :
    layer_after (long_augmentation_network.cost_residual_network.head a) ≤
      layer_after (long_augmentation_network.cost_residual_network.tail a) + 1 := by
  rw [long_augmentation_flow_eq] at ha
  cases a with
  | inl e =>
      fin_cases e
      all_goals norm_num [cost_residual_capacity, unit_capacity] at ha
      all_goals decide
  | inr e =>
      fin_cases e
      all_goals norm_num [cost_residual_capacity] at ha
      all_goals decide

private theorem layer_le_length {f : Fin 6 → ℝ}
    (layer : Fin 6 → ℕ) (hzero : layer 0 = 0)
    (edge_bound : ∀ a, 0 < cost_residual_capacity (fun _ => 0) unit_capacity f a →
      layer (long_augmentation_network.cost_residual_network.head a) ≤
        layer (long_augmentation_network.cost_residual_network.tail a) + 1)
    {v : Fin 6} (p : long_augmentation_network.CapacityResidualPath unit_capacity f 0 v) :
    letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity f
    layer v ≤ p.length := by
  letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity f
  induction p with
  | nil => simp [hzero]
  | cons p a ih =>
      have bound := edge_bound a.val a.property.1
      rw [a.property.2.1, a.property.2.2] at bound
      exact bound.trans (Nat.succ_le_succ ih)

private def path_to_relay_before :
    long_augmentation_network.CapacityResidualPath unit_capacity zero_amount 0 3 := by
  letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity zero_amount
  exact ((Path.nil.cons (unused_forward_arrow 0)).cons (unused_forward_arrow 1)).cons
    (unused_forward_arrow 2)

private def path_to_relay_after :
    long_augmentation_network.CapacityResidualPath unit_capacity long_augmentation_flow 0 3 := by
  letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity long_augmentation_flow
  have last_amount : long_augmentation_flow 5 = 0 := by
    rw [long_augmentation_flow_eq]
    rfl
  have chain_amount : long_augmentation_flow 3 = 1 := by
    rw [long_augmentation_flow_eq]
    rfl
  let shortcut : (0 : Fin 6) ⟶ 4 :=
    ⟨.inl 5, by norm_num [unit_capacity, last_amount, cost_residual_capacity], rfl, rfl⟩
  let backward : (4 : Fin 6) ⟶ 3 :=
    ⟨.inr 3, by norm_num [chain_amount, cost_residual_capacity], rfl, rfl⟩
  exact (Path.nil.cons shortcut).cons backward

private def shortcut_before :
    long_augmentation_network.CapacityResidualPath unit_capacity zero_amount 0 4 := by
  letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity zero_amount
  exact Path.nil.cons (unused_forward_arrow 5)

private def shorter_initial_path :
    long_augmentation_network.CapacityResidualPath unit_capacity zero_amount 0 5 := by
  letI := long_augmentation_network.cost_residual_quiver (fun _ => 0) unit_capacity zero_amount
  exact shortcut_before.cons (unused_forward_arrow 4)

/-- Before augmentation the shortcut puts v at distance one, while w has distance three.

Math Workspace anchor: h-4a4ab4848ffafabb -/
theorem long_example_shortcut_distance_before :
    long_augmentation_network.residual_distance unit_capacity zero_amount 0 4 = 1 := by
  have h := long_augmentation_network.residual_distance_eq_of_length_minimal shortcut_before <|
    fun p => layer_le_length layer_before rfl before_arrow_bound p
  simpa [shortcut_before] using h

/-- The relay distance is exactly three before the push.

Math Workspace anchor: h-4a4ab4848ffafabb -/
theorem long_example_distance_before :
    long_augmentation_network.residual_distance unit_capacity zero_amount 0 3 = 3 := by
  have h := long_augmentation_network.residual_distance_eq_of_length_minimal path_to_relay_before <|
    fun p => layer_le_length layer_before rfl before_arrow_bound p
  simpa [path_to_relay_before] using h

/-- The shortcut followed by the newly available reverse arrow gives relay distance two.

Math Workspace anchor: h-4a4ab4848ffafabb -/
theorem long_example_distance_after :
    long_augmentation_network.residual_distance unit_capacity long_augmentation_flow 0 3 = 2 := by
  have h := long_augmentation_network.residual_distance_eq_of_length_minimal path_to_relay_after <|
    fun p => layer_le_length layer_after rfl after_arrow_bound p
  simpa [path_to_relay_after] using h

/-- The original shortcut and the last chain arc form a two-step path, so the five-step
augmentation is not shortest.

Math Workspace anchor: h-4a4ab4848ffafabb -/
theorem long_example_not_shortest :
    ¬ long_augmentation_network.IsShortestAugmentingPath long_augmentation_path := by
  intro shortest
  have h := long_augmentation_network.shortest_augmenting_path_le_length shortest shorter_initial_path
  change 5 ≤ 2 at h
  omega

end MathLibrary.NetworkFlow.Network
