import MathLibrary.NetworkFlow.FlowAttainment
import MathLibrary.NetworkFlow.LowerBoundCirculation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! # The auxiliary source-sink network for lower-bounded circulation -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow

/-- The two new terminals are distinct from every original vertex. -/
abbrev AuxiliaryVertex (V : Type*) := V ⊕ Bool

def super_source (V : Type*) : AuxiliaryVertex V := .inr false

def super_sink (V : Type*) : AuxiliaryVertex V := .inr true

/-- Only vertices with strictly nonzero demand receive a new arc. -/
abbrev AuxiliaryArc {V : Type*} (E : Type*) (b : V → ℝ) :=
  E ⊕ ({v : V // b v < 0} ⊕ {v : V // 0 < b v})

namespace Network

variable {V E : Type*} (G : Network V E)

/-- Retain the original arcs and add the two families of terminal arcs.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
def auxiliary_network (b : V → ℝ) : Network (AuxiliaryVertex V) (AuxiliaryArc E b) where
  tail
    | .inl e => .inl (G.tail e)
    | .inr (.inl _) => super_source V
    | .inr (.inr v) => .inl v
  head
    | .inl e => .inl (G.head e)
    | .inr (.inl v) => .inl v
    | .inr (.inr _) => super_sink V

/-- Extra capacity on an original arc, or the absolute demand on a terminal arc.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
def auxiliary_capacity (cap : E → ℝ) (b : V → ℝ) : AuxiliaryArc E b → ℝ
  | .inl e => cap e
  | .inr (.inl v) => -b v
  | .inr (.inr v) => b v

/-- Extend a flow increment by saturating the added terminal arcs. -/
def saturated_extension (x : E → ℝ) (b : V → ℝ) : AuxiliaryArc E b → ℝ :=
  auxiliary_capacity x b

variable [Fintype V]

/-- Total capacity of the arcs entering the super-sink. -/
noncomputable def demand_mass (b : V → ℝ) : ℝ := ∑ v : {v : V // 0 < b v}, b v

/-- Total capacity of the arcs leaving the super-source. -/
noncomputable def supply_mass (b : V → ℝ) : ℝ := ∑ v : {v : V // b v < 0}, -b v

private theorem sum_by_subtype (p : V → Prop) [DecidablePred p] (f : V → ℝ) :
    (∑ v : {v : V // p v}, f v) = ∑ v, if p v then f v else 0 := by
  simpa [Finset.sum_filter] using
    (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset V)) (p := p) f)

private theorem signed_demand (a : ℝ) :
    (if 0 < a then a else 0) - (if a < 0 then -a else 0) = a := by
  rcases lt_trichotomy a 0 with h | h | h
  · simp [h, (lt_asymm h)]
  · simp [h]
  · simp [h, (lt_asymm h)]

/-- Both terminal capacity totals equal the demand mass when the demands sum to zero.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem demand_mass_eq_supply_mass (b : V → ℝ) (hzero : ∑ v, b v = 0) :
    demand_mass b = supply_mass b := by
  apply sub_eq_zero.mp
  unfold demand_mass supply_mass
  rw [sum_by_subtype (fun v => 0 < b v) b, sum_by_subtype (fun v => b v < 0) (fun v => -b v),
    ← Finset.sum_sub_distrib]
  simpa only [signed_demand] using hzero

variable [DecidableEq V] [Fintype E]

private theorem sum_at_vertex (p : V → Prop) [DecidablePred p]
    (f : {v : V // p v} → ℝ) (v : V) :
    (∑ w : {w : V // p w}, if (w : V) = v then f w else 0) = if hv : p v then f ⟨v, hv⟩ else 0 := by
  by_cases hv : p v
  · have same (w : {v : V // p v}) : (w : V) = v ↔ w = ⟨v, hv⟩ :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [same, Finset.sum_ite_eq', hv]
  · rw [dif_neg hv]
    apply Finset.sum_eq_zero
    intro w _
    have different : (w : V) ≠ v := fun h => hv (h ▸ w.property)
    simp [different]

/-- The flow value is the sum on the new arcs leaving the super-source. -/
theorem auxiliary_source_value (b : V → ℝ) (y : AuxiliaryArc E b → ℝ) :
    (G.auxiliary_network b).flow_value (super_source V) y =
      ∑ v : {v : V // b v < 0}, y (.inr (.inl v)) := by
  simp [flow_value, divergence, outflow, inflow, auxiliary_network, super_source, super_sink,
    Fintype.sum_sum_type]

/-- The super-sink has no outgoing arcs. -/
theorem auxiliary_sink_divergence (b : V → ℝ) (y : AuxiliaryArc E b → ℝ) :
    (G.auxiliary_network b).divergence y (super_sink V) =
      -(∑ v : {v : V // 0 < b v}, y (.inr (.inr v))) := by
  simp [divergence, outflow, inflow, auxiliary_network, super_source, super_sink, Fintype.sum_sum_type]

/-- At an original vertex only the corresponding terminal arc can change the balance. -/
theorem auxiliary_original_divergence (b : V → ℝ) (y : AuxiliaryArc E b → ℝ) (v : V) :
    (G.auxiliary_network b).divergence y (.inl v) =
      G.divergence (fun e => y (.inl e)) v +
      (if hp : 0 < b v then y (.inr (.inr ⟨v, hp⟩)) else 0) -
      (if hn : b v < 0 then y (.inr (.inl ⟨v, hn⟩)) else 0) := by
  simp [divergence, outflow, inflow, auxiliary_network, super_source, super_sink, Fintype.sum_sum_type,
    sum_at_vertex]
  abel

/-- When all original vertices conserve flow, the two terminal totals agree.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem auxiliary_terminal_totals_eq (b : V → ℝ) {cap : E → ℝ} {y : AuxiliaryArc E b → ℝ}
    (hy : (G.auxiliary_network b).FeasibleFlow (super_source V) (super_sink V)
      (auxiliary_capacity cap b) y) :
    (∑ v : {v : V // b v < 0}, y (.inr (.inl v))) =
      ∑ v : {v : V // 0 < b v}, y (.inr (.inr v)) := by
  have internal_zero : (∑ v : V, (G.auxiliary_network b).divergence y (.inl v)) = 0 :=
    Finset.sum_eq_zero fun v _ => hy.2 _ (by simp [super_source]) (by simp [super_sink])
  have total := (G.auxiliary_network b).sum_divergence_eq_zero y
  rw [Fintype.sum_sum_type, internal_zero, zero_add, Fintype.sum_bool] at total
  change (G.auxiliary_network b).divergence y (super_sink V) +
    (G.auxiliary_network b).flow_value (super_source V) y = 0 at total
  rw [G.auxiliary_sink_divergence, G.auxiliary_source_value] at total
  linarith

/-- The source capacity bounds every feasible flow value in the auxiliary network.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem auxiliary_value_le_supply (b : V → ℝ) {cap : E → ℝ} {y : AuxiliaryArc E b → ℝ}
    (hy : (G.auxiliary_network b).FeasibleFlow (super_source V) (super_sink V)
      (auxiliary_capacity cap b) y) :
    (G.auxiliary_network b).flow_value (super_source V) y ≤ supply_mass b := by
  rw [G.auxiliary_source_value]
  exact Finset.sum_le_sum fun v _ => (hy.1 (.inr (.inl v))).2

private theorem eq_of_sum_eq_of_le {I : Type*} [Fintype I] {a b : I → ℝ}
    (hle : ∀ i, a i ≤ b i) (heq : (∑ i, a i) = ∑ i, b i) (i : I) : a i = b i := by
  have zero : (∑ i, (b i - a i)) = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp
    zero i (Finset.mem_univ i)
  exact (sub_eq_zero.mp term).symm

/-- At full demand both families of added arcs are saturated.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem auxiliary_saturates_of_full_value (b : V → ℝ) (hzero : ∑ v, b v = 0)
    {cap : E → ℝ} {y : AuxiliaryArc E b → ℝ}
    (hy : (G.auxiliary_network b).FeasibleFlow (super_source V) (super_sink V)
      (auxiliary_capacity cap b) y)
    (hvalue : (G.auxiliary_network b).flow_value (super_source V) y = demand_mass b) :
    (∀ v : {v : V // b v < 0}, y (.inr (.inl v)) = -b v) ∧
      (∀ v : {v : V // 0 < b v}, y (.inr (.inr v)) = b v) := by
  rw [G.auxiliary_source_value] at hvalue
  have hsupply : (∑ v : {v : V // b v < 0}, y (.inr (.inl v))) = supply_mass b :=
    hvalue.trans (demand_mass_eq_supply_mass b hzero)
  have hdemand := (G.auxiliary_terminal_totals_eq b hy).symm.trans hvalue
  exact ⟨eq_of_sum_eq_of_le (fun v => (hy.1 (.inr (.inl v))).2) hsupply,
    eq_of_sum_eq_of_le (fun v => (hy.1 (.inr (.inr v))).2) hdemand⟩

/-- A feasible increment extends to a flow that fills both families of terminal arcs.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem saturated_extension_feasible (b : V → ℝ) {cap x : E → ℝ}
    (hcap : ∀ e, 0 ≤ x e ∧ x e ≤ cap e) (hbalance : ∀ v, G.inflow x v - G.outflow x v = b v) :
    (G.auxiliary_network b).FeasibleFlow (super_source V) (super_sink V)
      (auxiliary_capacity cap b) (saturated_extension x b) := by
  refine ⟨?_, ?_⟩
  · intro arc
    rcases arc with e | v | v
    · exact hcap e
    · exact ⟨neg_nonneg.mpr v.property.le, le_rfl⟩
    · exact ⟨v.property.le, le_rfl⟩
  · intro vertex hs ht
    rcases vertex with v | flag
    · rw [G.auxiliary_original_divergence]
      have hv := hbalance v
      have sign := signed_demand (b v)
      change G.divergence x v + (if 0 < b v then b v else 0) -
        (if b v < 0 then -b v else 0) = 0
      unfold divergence
      linarith
    · cases flag
      · exact (hs rfl).elim
      · exact (ht rfl).elim

/-- A full auxiliary flow restricts to a feasible increment on the original graph.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem restrict_full_auxiliary_flow (b : V → ℝ) (hzero : ∑ v, b v = 0)
    {cap : E → ℝ} {y : AuxiliaryArc E b → ℝ}
    (hy : (G.auxiliary_network b).FeasibleFlow (super_source V) (super_sink V)
      (auxiliary_capacity cap b) y)
    (hvalue : (G.auxiliary_network b).flow_value (super_source V) y = demand_mass b) :
    (∀ e, 0 ≤ y (.inl e) ∧ y (.inl e) ≤ cap e) ∧
      ∀ v, G.inflow (fun e => y (.inl e)) v - G.outflow (fun e => y (.inl e)) v = b v := by
  obtain ⟨supply_full, demand_full⟩ := G.auxiliary_saturates_of_full_value b hzero hy hvalue
  refine ⟨fun e => hy.1 (.inl e), fun v => ?_⟩
  have bal := hy.2 (.inl v) (by simp [super_source]) (by simp [super_sink])
  rw [G.auxiliary_original_divergence] at bal
  have plus : (if hp : 0 < b v then y (.inr (.inr ⟨v, hp⟩)) else 0) =
      (if 0 < b v then b v else 0) := by
    by_cases h : 0 < b v
    · rw [dif_pos h, if_pos h, demand_full ⟨v, h⟩]
    · rw [dif_neg h, if_neg h]
  have minus : (if hn : b v < 0 then y (.inr (.inl ⟨v, hn⟩)) else 0) =
      (if b v < 0 then -b v else 0) := by
    by_cases h : b v < 0
    · rw [dif_pos h, if_pos h, supply_full ⟨v, h⟩]
    · rw [dif_neg h, if_neg h]
  rw [plus, minus] at bal
  unfold divergence at bal
  linarith [signed_demand (b v)]

/-- Any full auxiliary flow recovers an original bounded circulation by adding the lower bounds.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem circulation_from_full_auxiliary (lower upper : E → ℝ)
    {y : AuxiliaryArc E (G.demand lower) → ℝ}
    (hy : (G.auxiliary_network (G.demand lower)).FeasibleFlow (super_source V) (super_sink V)
      (auxiliary_capacity (remaining_capacity lower upper) (G.demand lower)) y)
    (hvalue : (G.auxiliary_network (G.demand lower)).flow_value (super_source V) y =
      demand_mass (G.demand lower)) :
    G.FeasibleCirculation lower upper (fun e => lower e + y (.inl e)) :=
  (G.feasible_circulation_shift_iff lower upper _).mpr
    (G.restrict_full_auxiliary_flow _ (G.sum_demand_eq_zero lower) hy hvalue)

/-- An original circulation exists exactly when the attainable maximum in the actual auxiliary
network is the total demand. The greatest-element predicate includes attainment.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem circulation_iff_auxiliary_maximum (lower upper : E → ℝ) :
    let b := G.demand lower
    let H := G.auxiliary_network b
    (∃ f, G.FeasibleCirculation lower upper f) ↔
      IsGreatest {v : ℝ | ∃ y,
        H.FeasibleFlow (super_source V) (super_sink V)
          (auxiliary_capacity (remaining_capacity lower upper) b) y ∧
        H.flow_value (super_source V) y = v} (demand_mass b) := by
  let b := G.demand lower
  let H := G.auxiliary_network b
  change (∃ f, G.FeasibleCirculation lower upper f) ↔
    IsGreatest {v : ℝ | ∃ y, H.FeasibleFlow (super_source V) (super_sink V)
      (auxiliary_capacity (remaining_capacity lower upper) b) y ∧
      H.flow_value (super_source V) y = v} (demand_mass b)
  have hzero := G.sum_demand_eq_zero lower
  constructor
  · rintro ⟨f, hf⟩
    let x := fun e => f e - lower e
    have hfx : (fun e => lower e + x e) = f := by
      funext e
      dsimp [x]
      abel
    have hinc := (G.feasible_circulation_shift_iff lower upper x).mp (hfx ▸ hf)
    refine ⟨⟨saturated_extension x b, G.saturated_extension_feasible b hinc.1 hinc.2, ?_⟩, ?_⟩
    · rw [G.auxiliary_source_value]
      exact (demand_mass_eq_supply_mass b hzero).symm
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := hv
      exact (G.auxiliary_value_le_supply b hy).trans_eq (demand_mass_eq_supply_mass b hzero).symm
  · intro hmax
    obtain ⟨y, hy, hvalue⟩ := hmax.1
    exact ⟨_, G.circulation_from_full_auxiliary lower upper hy hvalue⟩

/-- Nonnegative original residual capacities make the auxiliary feasible-flow maximum attainable.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem auxiliary_maximum_exists (cap : E → ℝ) (b : V → ℝ) (hcap : ∀ e, 0 ≤ cap e) :
    let H := G.auxiliary_network b
    ∃ y, H.FeasibleFlow (super_source V) (super_sink V) (auxiliary_capacity cap b) y ∧
      ∀ z, H.FeasibleFlow (super_source V) (super_sink V) (auxiliary_capacity cap b) z →
        H.flow_value (super_source V) z ≤ H.flow_value (super_source V) y := by
  apply (G.auxiliary_network b).exists_maximum_flow
  intro arc
  rcases arc with e | v | v
  · exact hcap e
  · exact neg_nonneg.mpr v.property.le
  · exact v.property.le

/-- If the total demand is zero, assigning each arc its lower bound already conserves flow.

Math Workspace anchor: h-b9fe8e579ba6ad16 -/
theorem lower_circulation_of_zero_demand_mass (lower upper : E → ℝ)
    (hbound : ∀ e, lower e ≤ upper e) (hmass : demand_mass (G.demand lower) = 0) :
    G.FeasibleCirculation lower upper lower := by
  let b := G.demand lower
  have hsup : supply_mass b = 0 :=
    (demand_mass_eq_supply_mass b (G.sum_demand_eq_zero lower)).symm.trans hmass
  refine ⟨fun e => ⟨le_rfl, hbound e⟩, fun v => ?_⟩
  change b v = 0
  rcases lt_trichotomy (b v) 0 with h | h | h
  · have neg_nonnegative (w : {v : V // b v < 0}) (_ : w ∈ Finset.univ) :
        0 ≤ -b w := neg_nonneg.mpr w.property.le
    exact neg_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg neg_nonnegative).mp hsup ⟨v, h⟩ (Finset.mem_univ _))
  · exact h
  · have pos_nonnegative (w : {v : V // 0 < b v}) (_ : w ∈ Finset.univ) :
        0 ≤ b w := w.property.le
    exact (Finset.sum_eq_zero_iff_of_nonneg pos_nonnegative).mp hmass ⟨v, h⟩ (Finset.mem_univ _)

end Network

end MathLibrary.NetworkFlow
