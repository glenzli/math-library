import MathLibrary.NetworkFlow.LowerBoundCirculation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # An exact shipment as a bounded circulation -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Add one arc from sink to source. All original arc identities are retained.

Math Workspace anchor: h-1c220512f8bc1c63 -/
def return_network (s t : V) : Network V (Option E) where
  tail := fun e => e.elim t G.tail
  head := fun e => e.elim s G.head

variable [Fintype E] [DecidableEq V]

/-- Ship exactly the specified amount between a source and a sink. -/
def ExactShipment (s t : V) (lower upper : E → ℝ) (q : ℝ) (f : E → ℝ) : Prop :=
  (∀ e, lower e ≤ f e ∧ f e ≤ upper e) ∧
  (∀ v, v ≠ s → v ≠ t → G.divergence f v = 0) ∧
  G.outflow f s = q ∧ G.inflow f t = q

theorem return_network_divergence (s t : V) (f : Option E → ℝ) (v : V) :
    (G.return_network s t).divergence f v =
      G.divergence (fun e => f (some e)) v + (if t = v then f none else 0) -
        (if s = v then f none else 0) := by
  simp only [divergence, outflow, inflow, Fintype.sum_option, return_network,
    Option.elim_none, Option.elim_some]
  let outgoing := ∑ e : E, if G.tail e = v then f (some e) else 0
  let incoming := ∑ e : E, if G.head e = v then f (some e) else 0
  let return_out := if t = v then f none else 0
  let return_in := if s = v then f none else 0
  change return_out + outgoing - (return_in + incoming) = outgoing - incoming + return_out - return_in
  calc
    _ = return_out - return_in + (outgoing - incoming) := add_sub_add_comm _ _ _ _
    _ = _ := by rw [add_comm (return_out - return_in), add_sub_assoc]

/-- Adding the fixed return arc and restricting back to the original arcs transfer feasibility.

Math Workspace anchor: h-1c220512f8bc1c63 -/
theorem exact_shipment_iff_return_circulation {s t : V} (hst : s ≠ t)
    (hs : ∀ e, G.head e ≠ s) (ht : ∀ e, G.tail e ≠ t)
    (lower upper : E → ℝ) (q : ℝ) :
    (∃ f, G.ExactShipment s t lower upper q f) ↔
      ∃ y, (G.return_network s t).FeasibleCirculation
        (fun e => e.elim q lower) (fun e => e.elim q upper) y := by
  have source_balance (f : E → ℝ) : G.divergence f s = G.outflow f s := by
    simp [divergence, inflow, hs]
  have sink_balance (f : E → ℝ) : G.divergence f t = -G.inflow f t := by
    simp [divergence, outflow, ht]
  constructor
  · rintro ⟨f, bounds, conserve, hsource, hsink⟩
    refine ⟨fun e => e.elim q f, ?_, ?_⟩
    · intro e
      cases e with
      | none => exact ⟨le_rfl, le_rfl⟩
      | some a => exact bounds a
    · intro v
      rw [G.return_network_divergence]
      by_cases hvs : v = s
      · subst v
        simp [hst.symm, source_balance, hsource]
      · by_cases hvt : v = t
        · subst v
          simp [hst, sink_balance, hsink]
        · simp [Ne.symm hvs, Ne.symm hvt, conserve v hvs hvt]
  · rintro ⟨y, bounds, hbalance⟩
    have hreturn : y none = q := le_antisymm (bounds none).2 (bounds none).1
    refine ⟨fun e => y (some e), fun e => bounds (some e), ?_, ?_, ?_⟩
    · intro v hv hvt
      simpa [G.return_network_divergence, Ne.symm hv, Ne.symm hvt] using hbalance v
    · have hv := hbalance s
      rw [G.return_network_divergence, source_balance, if_neg hst.symm, if_pos rfl, hreturn] at hv
      linarith
    · have hv := hbalance t
      rw [G.return_network_divergence, sink_balance, if_pos rfl, if_neg hst, hreturn] at hv
      linarith

/-- The arcs are source to relay, relay to sink, and source to sink, in that order.

Math Workspace anchor: h-1c220512f8bc1c63 -/
def three_arc_shipment_network : Network (Fin 3) (Fin 3) where
  tail e := if e = 1 then 1 else 0
  head e := if e = 0 then 1 else 2

/-- On the three-arc network, the first two arc flows coincide and the third is independent.

Math Workspace anchor: h-1c220512f8bc1c63 -/
theorem three_arc_shipment_iff (q : ℝ) (f : Fin 3 → ℝ) :
    three_arc_shipment_network.ExactShipment 0 2 ![1, 2, 0] ![4, 3, 2] q f ↔
      f 0 = f 1 ∧ 2 ≤ f 0 ∧ f 0 ≤ 3 ∧ 0 ≤ f 2 ∧ f 2 ≤ 2 ∧ q = f 0 + f 2 := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hinternal : three_arc_shipment_network.divergence f 1 = f 1 - f 0 := by
    norm_num [divergence, outflow, inflow, three_arc_shipment_network, Fin.sum_univ_three, h12, h12.symm, h02, h02.symm]
  have hsource : three_arc_shipment_network.outflow f 0 = f 0 + f 2 := by
    norm_num [outflow, three_arc_shipment_network, Fin.sum_univ_three, h12, h12.symm, h02, h02.symm]
  have hsink : three_arc_shipment_network.inflow f 2 = f 1 + f 2 := by
    norm_num [inflow, three_arc_shipment_network, Fin.sum_univ_three, h12, h12.symm, h02, h02.symm]
  constructor
  · rintro ⟨bounds, balance, source, _⟩
    have h := balance 1 (by decide) (by decide)
    rw [hinternal] at h
    have h01 : f 0 = f 1 := by linarith
    have b1 := bounds 1
    have b2 := bounds 2
    change 2 ≤ f 1 ∧ f 1 ≤ 3 at b1
    change 0 ≤ f 2 ∧ f 2 ≤ 2 at b2
    exact ⟨h01, h01.symm ▸ b1.1, h01.symm ▸ b1.2, b2.1, b2.2,
      source.symm.trans hsource⟩
  · rintro ⟨h01, hlow, hupp, hdirect, hdirectUpp, rfl⟩
    refine ⟨?_, ?_, hsource, hsink.trans (congrArg (· + f 2) h01.symm)⟩
    · intro e
      fin_cases e
      · change 1 ≤ f 0 ∧ f 0 ≤ 4
        constructor <;> linarith
      · change 2 ≤ f 1 ∧ f 1 ≤ 3
        simpa only [← h01] using And.intro hlow hupp
      · exact ⟨hdirect, hdirectUpp⟩
    · intro v hv hvt
      fin_cases v
      · exact (hv rfl).elim
      · change three_arc_shipment_network.divergence f 1 = 0
        rw [hinternal, h01, sub_self]
      · exact (hvt rfl).elim

/-- The original three-arc example realizes exactly the closed interval from two to five.

Math Workspace anchor: h-1c220512f8bc1c63 -/
theorem three_arc_shipment_exists_iff (q : ℝ) :
    (∃ f, three_arc_shipment_network.ExactShipment 0 2 ![1, 2, 0] ![4, 3, 2] q f) ↔
      2 ≤ q ∧ q ≤ 5 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨_, hlow, hupp, hd, hdUpp, hq⟩ := (three_arc_shipment_iff q f).mp hf
    constructor <;> linarith
  · rintro ⟨hql, hqu⟩
    let z := min q 3
    have hz : 2 ≤ z := le_min hql (by norm_num)
    have hzu : z ≤ 3 := min_le_right _ _
    have hw : 0 ≤ q - z := sub_nonneg.mpr (min_le_left _ _)
    have hwu : q - z ≤ 2 := by
      by_cases hq : q ≤ 3
      · simp [z, min_eq_left hq]
      · dsimp [z]
        rw [min_eq_right (le_of_not_ge hq)]
        linarith
    refine ⟨![z, z, q - z], (three_arc_shipment_iff q _).mpr ?_⟩
    exact ⟨rfl, hz, hzu, hw, hwu, by change q = z + (q - z); linarith⟩

end MathLibrary.NetworkFlow.Network
