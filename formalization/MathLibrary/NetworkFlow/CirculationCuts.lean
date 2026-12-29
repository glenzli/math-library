import MathLibrary.NetworkFlow.AuxiliaryNetwork
import MathLibrary.NetworkFlow.MaxFlowMinCut

/-! # The cut criterion for lower-bounded real circulations -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E) [DecidableEq V]

/-- A set of original vertices extended by the super-source and excluding the super-sink.

Math Workspace anchor: h-21eafc6ae1f363db -/
def lift_auxiliary_cut (S : Finset V) : Finset (AuxiliaryVertex V) :=
  insert (super_source V) (S.map ⟨Sum.inl, Sum.inl_injective⟩)

@[simp] theorem original_mem_lift_auxiliary_cut (S : Finset V) (v : V) :
    Sum.inl v ∈ lift_auxiliary_cut S ↔ v ∈ S := by
  simp [lift_auxiliary_cut, super_source]

@[simp] theorem source_mem_lift_auxiliary_cut (S : Finset V) :
    super_source V ∈ lift_auxiliary_cut S := by
  simp [lift_auxiliary_cut]

@[simp] theorem sink_not_mem_lift_auxiliary_cut (S : Finset V) :
    super_sink V ∉ lift_auxiliary_cut S := by
  simp [lift_auxiliary_cut, super_source, super_sink]

variable [Fintype E]

/-- A feasible circulation obeys the cut bounds by conservation and the arc inequalities.

Math Workspace anchor: h-21eafc6ae1f363db -/
theorem circulation_cut_bounds {lower upper f : E → ℝ}
    (hf : G.FeasibleCirculation lower upper f) (S : Finset V) :
    (∑ e ∈ G.entering S, lower e) ≤ ∑ e ∈ G.leaving S, upper e := by
  have balance := G.sum_divergence_eq_cut f S
  simp only [hf.2, Finset.sum_const_zero] at balance
  have hl : (∑ e ∈ G.entering S, lower e) ≤ ∑ e ∈ G.entering S, f e :=
    Finset.sum_le_sum fun e _ => (hf.1 e).1
  have hu : (∑ e ∈ G.leaving S, f e) ≤ ∑ e ∈ G.leaving S, upper e :=
    Finset.sum_le_sum fun e _ => (hf.1 e).2
  linarith

variable [Fintype V]

/-- Every auxiliary source-sink cut is the lift of its set of original vertices.

Math Workspace anchor: h-21eafc6ae1f363db -/
theorem exists_unique_lifted_auxiliary_cut {U : Finset (AuxiliaryVertex V)}
    (hs : super_source V ∈ U) (ht : super_sink V ∉ U) :
    ∃! S : Finset V, lift_auxiliary_cut S = U := by
  refine ⟨Finset.univ.filter fun v => Sum.inl v ∈ U, ?_, fun S h => ?_⟩
  swap
  · ext v
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (original_mem_lift_auxiliary_cut S v).symm.trans
        (show Sum.inl v ∈ lift_auxiliary_cut S ↔ Sum.inl v ∈ U from by rw [h])
  ext vertex
  rcases vertex with v | terminal
  · simp
  · cases terminal
    · change super_source V ∈ lift_auxiliary_cut _ ↔ super_source V ∈ U
      simp [hs]
    · change super_sink V ∈ lift_auxiliary_cut _ ↔ super_sink V ∈ U
      simp [ht]

/-- The three kinds of arcs crossing a lifted auxiliary cut.

Math Workspace anchor: h-21eafc6ae1f363db -/
theorem lifted_auxiliary_cut_capacity (cap : E → ℝ) (b : V → ℝ) (S : Finset V) :
    (G.auxiliary_network b).cut_capacity (auxiliary_capacity cap b) (lift_auxiliary_cut S) =
      G.cut_capacity cap S +
        (∑ v : {v : V // b v < 0}, if (v : V) ∉ S then -b v else 0) +
        ∑ v : {v : V // 0 < b v}, if (v : V) ∈ S then b v else 0 := by
  simp [cut_capacity, leaving, Finset.sum_filter, Fintype.sum_sum_type, auxiliary_network,
    auxiliary_capacity, add_assoc]

private theorem sum_subtype_inside (p : V → Prop) [DecidablePred p] (f : V → ℝ) (S : Finset V) :
    (∑ v : {v : V // p v}, if (v : V) ∈ S then f v else 0) =
      ∑ v ∈ S, if p v then f v else 0 := by
  have h := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset V)) (p := p)
    (fun v => if v ∈ S then f v else 0)
  rw [Finset.subtype_univ, Finset.sum_filter] at h
  have only_members : Finset.univ.filter (· ∈ S) = S := by
    ext v
    simp
  calc
    _ = ∑ v, if p v then (if v ∈ S then f v else 0) else 0 := h
    _ = ∑ v, if v ∈ S then (if p v then f v else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> rfl
    _ = _ := by rw [← Finset.sum_filter, only_members]

private theorem terminal_cut_capacity_sub_demand (b : V → ℝ)
    (hzero : ∑ v, b v = 0) (S : Finset V) :
    (∑ v : {v : V // b v < 0}, if (v : V) ∉ S then -b v else 0) +
      (∑ v : {v : V // 0 < b v}, if (v : V) ∈ S then b v else 0) - demand_mass b =
      ∑ v ∈ S, b v := by
  have split_supply :
      (∑ v : {v : V // b v < 0}, if (v : V) ∉ S then -b v else 0) +
        (∑ v : {v : V // b v < 0}, if (v : V) ∈ S then -b v else 0) = supply_mass b := by
    unfold supply_mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : (v : V) ∈ S <;> simp [hv]
  have net_inside :
      (∑ v : {v : V // 0 < b v}, if (v : V) ∈ S then b v else 0) -
        (∑ v : {v : V // b v < 0}, if (v : V) ∈ S then -b v else 0) = ∑ v ∈ S, b v := by
    rw [sum_subtype_inside (fun v => 0 < b v) b S,
      sum_subtype_inside (fun v => b v < 0) (fun v => -b v) S, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rcases lt_trichotomy (b v) 0 with h | h | h
    · simp [h, lt_asymm h]
    · simp [h]
    · simp [h, lt_asymm h]
  linarith [demand_mass_eq_supply_mass b hzero]

/-- The auxiliary cut capacity minus total demand is original upper outflow capacity minus
original lower inflow.

Math Workspace anchor: h-21eafc6ae1f363db -/
theorem auxiliary_cut_gap_eq_original_bounds (lower upper : E → ℝ) (S : Finset V) :
    let b := G.demand lower
    (G.auxiliary_network b).cut_capacity (auxiliary_capacity (remaining_capacity lower upper) b)
        (lift_auxiliary_cut S) - demand_mass b =
      (∑ e ∈ G.leaving S, upper e) - ∑ e ∈ G.entering S, lower e := by
  let b := G.demand lower
  change (G.auxiliary_network b).cut_capacity
    (auxiliary_capacity (remaining_capacity lower upper) b) (lift_auxiliary_cut S) - demand_mass b = _
  rw [G.lifted_auxiliary_cut_capacity]
  have terminal := terminal_cut_capacity_sub_demand b (G.sum_demand_eq_zero lower) S
  have net : (∑ v ∈ S, b v) = (∑ e ∈ G.leaving S, lower e) - ∑ e ∈ G.entering S, lower e :=
    G.sum_divergence_eq_cut lower S
  simp only [cut_capacity, remaining_capacity, Finset.sum_sub_distrib]
  linarith

/-- The lift of the empty original set has capacity exactly equal to total demand.

Math Workspace anchor: h-21eafc6ae1f363db -/
theorem auxiliary_cut_empty_eq_demand (lower upper : E → ℝ) :
    let b := G.demand lower
    (G.auxiliary_network b).cut_capacity (auxiliary_capacity (remaining_capacity lower upper) b)
      (lift_auxiliary_cut ∅) = demand_mass b := by
  apply sub_eq_zero.mp
  rw [G.auxiliary_cut_gap_eq_original_bounds]
  simp [leaving, entering]

/-- Hoffman's cut criterion for finite real lower-bounded circulations.

Math Workspace anchor: h-21eafc6ae1f363db -/
theorem circulation_exists_iff_cut_bounds (lower upper : E → ℝ) (hbound : ∀ e, lower e ≤ upper e) :
    (∃ f, G.FeasibleCirculation lower upper f) ↔
      ∀ S : Finset V, (∑ e ∈ G.entering S, lower e) ≤ ∑ e ∈ G.leaving S, upper e := by
  constructor
  · rintro ⟨f,hf⟩
    exact G.circulation_cut_bounds hf
  · intro cut_bounds
    let b := G.demand lower
    let H := G.auxiliary_network b
    let cap := auxiliary_capacity (remaining_capacity lower upper) b
    have hcap : ∀ a, 0 ≤ cap a := by
      intro a
      rcases a with e | v | v
      · exact sub_nonneg.mpr (hbound e)
      · exact neg_nonneg.mpr v.property.le
      · exact v.property.le
    obtain ⟨y, T, maximum, minimum, equal⟩ :=
      H.max_flow_min_cut_real (s := super_source V) (t := super_sink V) (by simp [super_source, super_sink]) cap hcap
    obtain ⟨S, rfl, _⟩ := exists_unique_lifted_auxiliary_cut minimum.1 minimum.2.1
    have shift : H.cut_capacity cap (lift_auxiliary_cut S) - demand_mass b =
        (∑ e ∈ G.leaving S, upper e) - ∑ e ∈ G.entering S, lower e :=
      G.auxiliary_cut_gap_eq_original_bounds lower upper S
    have hge : demand_mass b ≤ H.flow_value (super_source V) y := by
      rw [equal]
      linarith [cut_bounds S]
    have hle : H.flow_value (super_source V) y ≤ demand_mass b := calc
      _ = H.cut_capacity cap (lift_auxiliary_cut S) := equal
      _ ≤ H.cut_capacity cap (lift_auxiliary_cut ∅) :=
        minimum.2.2 _ (source_mem_lift_auxiliary_cut ∅) (sink_not_mem_lift_auxiliary_cut ∅)
      _ = demand_mass b := G.auxiliary_cut_empty_eq_demand lower upper
    exact ⟨_, G.circulation_from_full_auxiliary lower upper maximum.1 (le_antisymm hle hge)⟩

/-- An auxiliary cut below total demand projects to a violated original cut inequality.

Math Workspace anchor: h-21eafc6ae1f363db -/
theorem violated_cut_of_auxiliary_capacity_lt_demand (lower upper : E → ℝ)
    {U : Finset (AuxiliaryVertex V)} (hs : super_source V ∈ U) (ht : super_sink V ∉ U)
    (hsmall : (G.auxiliary_network (G.demand lower)).cut_capacity
      (auxiliary_capacity (remaining_capacity lower upper) (G.demand lower)) U <
        demand_mass (G.demand lower)) :
    ∃ S : Finset V, lift_auxiliary_cut S = U ∧
      (∑ e ∈ G.leaving S, upper e) < ∑ e ∈ G.entering S, lower e := by
  obtain ⟨S, rfl, _⟩ := exists_unique_lifted_auxiliary_cut hs ht
  exact ⟨S, rfl, by linarith [G.auxiliary_cut_gap_eq_original_bounds lower upper S]⟩

end MathLibrary.NetworkFlow.Network
