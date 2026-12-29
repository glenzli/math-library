import MathLibrary.NetworkFlow.CostCertificates
import MathLibrary.NetworkFlow.ResidualReachability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual labelled threshold cuts in a finite flow network -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- One threshold step retains the exact original arc and its orientation.

Math Workspace anchor: h-77ea5422bde3ef6c -/
def ThresholdStep (cap f : E → ℝ) (threshold : ℝ) (v w : V) : Prop :=
  ∃ a : E ⊕ E, G.cost_residual_network.tail a = v ∧ G.cost_residual_network.head a = w ∧
    threshold ≤ cost_residual_capacity (fun _ => 0) cap f a

/-- Math Workspace anchor: h-77ea5422bde3ef6c -/
abbrev ThresholdReachable (cap f : E → ℝ) (threshold : ℝ) (s v : V) : Prop :=
  Relation.ReflTransGen (G.ThresholdStep cap f threshold) s v

variable [Fintype V]

/-- Math Workspace anchor: h-77ea5422bde3ef6c -/
noncomputable def threshold_source_set (cap f : E → ℝ) (threshold : ℝ) (s : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.ThresholdReachable cap f threshold s v

/-- Math Workspace anchor: h-77ea5422bde3ef6c -/
theorem mem_threshold_source_set {cap f : E → ℝ} {threshold : ℝ} {s v : V} :
    v ∈ G.threshold_source_set cap f threshold s ↔ G.ThresholdReachable cap f threshold s v := by
  classical
  simp [threshold_source_set]

/-- Every label leaving the actual threshold-reachable set has slack below the threshold.

Math Workspace anchor: h-77ea5422bde3ef6c -/
theorem threshold_cross_capacity_lt {cap f : E → ℝ} {threshold : ℝ} {s : V} (a : E ⊕ E)
    (tail : G.cost_residual_network.tail a ∈ G.threshold_source_set cap f threshold s)
    (head : G.cost_residual_network.head a ∉ G.threshold_source_set cap f threshold s) :
    cost_residual_capacity (fun _ => 0) cap f a < threshold := by
  apply lt_of_not_ge
  intro live
  exact head (G.mem_threshold_source_set.mpr
    ((G.mem_threshold_source_set.mp tail).tail ⟨a, rfl, rfl, live⟩))

variable [Fintype E] [DecidableEq V]

omit [Fintype V] in
/-- The actual cut in the signed residual network is exactly original cut capacity
minus flow value. Incoming original arcs contribute their reverse capacity.

Math Workspace anchor: h-77ea5422bde3ef6c -/
theorem residual_cut_identity {cap f : E → ℝ} {s t : V} (feasible : G.FeasibleFlow s t cap f)
    {S : Finset V} (inside : s ∈ S) (outside : t ∉ S) :
    G.cost_residual_network.cut_capacity (cost_residual_capacity (fun _ => 0) cap f) S =
      G.cut_capacity cap S - G.flow_value s f := by
  rw [G.cut_gap_eq feasible inside outside]
  simp only [cut_capacity, leaving, entering, Finset.sum_filter, Fintype.sum_sum_type,
    cost_residual_network, Sum.elim_inl, Sum.elim_inr, cost_residual_capacity, sub_zero]
  simp only [and_comm]

omit [Fintype V] in
/-- Every achievable increase is bounded by the actual residual cut.

Math Workspace anchor: h-77ea5422bde3ef6c -/
theorem residual_cut_bounds_increase {cap f g : E → ℝ} {s t : V}
    (old : G.FeasibleFlow s t cap f) (next : G.FeasibleFlow s t cap g)
    {S : Finset V} (inside : s ∈ S) (outside : t ∉ S) :
    G.flow_value s g - G.flow_value s f ≤
      G.cost_residual_network.cut_capacity (cost_residual_capacity (fun _ => 0) cap f) S := by
  rw [G.residual_cut_identity old inside outside]
  exact sub_le_sub_right (G.flow_value_le_cut_capacity next inside outside) _

/-- The terminal threshold cut for integral capacities and flows has at most m(d-1)
remaining capacity. Each original arc can cross the cut in only one direction.

Math Workspace anchor: h-77ea5422bde3ef6c -/
theorem integer_threshold_residual_cut_bound (cap f : E → ℤ) (s t : V) (d : ℕ)
    (positive : 0 < d)
    (feasible : G.FeasibleFlow s t (fun e => (cap e : ℝ)) (fun e => (f e : ℝ)))
    (stopped : ¬ G.ThresholdReachable (fun e => (cap e : ℝ)) (fun e => (f e : ℝ)) d s t) :
    let S := G.threshold_source_set (fun e => (cap e : ℝ)) (fun e => (f e : ℝ)) d s
    G.cost_residual_network.cut_capacity
      (cost_residual_capacity (fun _ => 0) (fun e => (cap e : ℝ)) (fun e => (f e : ℝ))) S
      ≤ (Fintype.card E : ℝ) * ((d : ℝ) - 1) := by
  let u : E → ℝ := fun e => cap e
  let x : E → ℝ := fun e => f e
  let S := G.threshold_source_set u x d s
  have inside : s ∈ S := G.mem_threshold_source_set.mpr .refl
  have outside : t ∉ S := fun ht => stopped (G.mem_threshold_source_set.mp ht)
  change G.cost_residual_network.cut_capacity (cost_residual_capacity (fun _ => 0) u x) S ≤ _
  rw [G.residual_cut_identity feasible inside outside, G.cut_gap_eq feasible inside outside]
  have outBound (e : E) (he : e ∈ G.leaving S) : u e - x e ≤ (d : ℝ) - 1 := by
    obtain ⟨tail, head⟩ := (Finset.mem_filter.mp he).2
    have small : (cap e : ℝ) - (f e : ℝ) < d :=
      G.threshold_cross_capacity_lt (Sum.inl e) tail head
    have z : cap e - f e < (d : ℤ) := by exact_mod_cast small
    have zz : cap e - f e ≤ (d : ℤ) - 1 := by omega
    change (cap e : ℝ) - (f e : ℝ) ≤ (d : ℝ) - 1
    exact_mod_cast zz
  have inBound (e : E) (he : e ∈ G.entering S) : x e ≤ (d : ℝ) - 1 := by
    obtain ⟨tail, head⟩ := (Finset.mem_filter.mp he).2
    have small := G.threshold_cross_capacity_lt (Sum.inr e) head tail
    change (f e : ℝ) - 0 < (d : ℝ) at small
    have small' : (f e : ℝ) < (d : ℝ) := by simpa only [sub_zero] using small
    have z : f e < (d : ℤ) := by exact_mod_cast small'
    have zz : f e ≤ (d : ℤ) - 1 := by omega
    change (f e : ℝ) ≤ (d : ℝ) - 1
    exact_mod_cast zz
  have separated : Disjoint (G.leaving S) (G.entering S) := by
    refine Finset.disjoint_left.mpr fun e left right => ?_
    exact (Finset.mem_filter.mp right).2.1 (Finset.mem_filter.mp left).2.1
  have count : (G.leaving S).card + (G.entering S).card ≤ Fintype.card E := by
    classical
    rw [← Finset.card_union_of_disjoint separated]
    exact Finset.card_le_univ _
  have positive' : 1 ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt positive)
  calc
    _ ≤ (∑ e ∈ G.leaving S, ((d : ℝ) - 1)) + ∑ e ∈ G.entering S, ((d : ℝ) - 1) :=
      add_le_add (Finset.sum_le_sum outBound) (Finset.sum_le_sum inBound)
    _ = (((G.leaving S).card : ℝ) + (G.entering S).card) * ((d : ℝ) - 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (sub_nonneg.mpr positive')

/-- In particular, the threshold-one certificate is an exact cut certificate for an
integer flow. It bounds all real competitors, even fractional ones.

Math Workspace anchor: h-77ea5422bde3ef6c -/
theorem optimal_of_integer_threshold_one (cap f : E → ℤ) (s t : V)
    (feasible : G.FeasibleFlow s t (fun e => (cap e : ℝ)) (fun e => (f e : ℝ)))
    (stopped : ¬ G.ThresholdReachable (fun e => (cap e : ℝ)) (fun e => (f e : ℝ)) 1 s t) :
    ∀ g, G.FeasibleFlow s t (fun e => (cap e : ℝ)) g →
      G.flow_value s g ≤ G.flow_value s (fun e => (f e : ℝ)) := by
  intro g hg
  have stopped' :
      ¬ G.ThresholdReachable (fun e => (cap e : ℝ)) (fun e => (f e : ℝ)) ((1 : ℕ) : ℝ) s t := by
    simpa only [Nat.cast_one] using stopped
  have bound := G.integer_threshold_residual_cut_bound cap f s t 1 (by decide) feasible stopped'
  let S := G.threshold_source_set (fun e => (cap e : ℝ)) (fun e => (f e : ℝ)) 1 s
  have pos : s ∈ S := G.mem_threshold_source_set.mpr .refl
  have neg : t ∉ S := fun ht => stopped (G.mem_threshold_source_set.mp ht)
  have work := G.residual_cut_bounds_increase feasible hg pos neg
  change _ ≤ G.cost_residual_network.cut_capacity
    (cost_residual_capacity (fun _ => 0) (fun e => (cap e : ℝ)) (fun e => (f e : ℝ))) S at work
  have zero :
      G.cost_residual_network.cut_capacity
        (cost_residual_capacity (fun _ => 0) (fun e => (cap e : ℝ)) (fun e => (f e : ℝ))) S ≤ 0 := by
    simpa only [Nat.cast_one, sub_self, mul_zero] using bound
  exact sub_nonpos.mp (work.trans zero)

end MathLibrary.NetworkFlow.Network
