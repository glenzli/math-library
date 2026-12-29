import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cuts of finite directed networks

Arcs have their own index type. Distinct arcs can have the same endpoints, and loops
contribute to both inflow and outflow at their vertex. Capacities and flows are real.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow

/-- A directed graph with separately indexed arcs. -/
structure Network (V E : Type*) where
  tail : E → V
  head : E → V

namespace Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- Total flow on the arcs whose tail is the given vertex. -/
def outflow (f : E → ℝ) (v : V) : ℝ := ∑ e, if G.tail e = v then f e else 0

/-- Total flow on the arcs whose head is the given vertex. -/
def inflow (f : E → ℝ) (v : V) : ℝ := ∑ e, if G.head e = v then f e else 0

/-- Net outflow, with incoming arcs subtracted. -/
def divergence (f : E → ℝ) (v : V) : ℝ := G.outflow f v - G.inflow f v

/-- Arcs leaving a vertex set. -/
def leaving (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.tail e ∈ S ∧ G.head e ∉ S

/-- Arcs entering a vertex set. -/
def entering (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.tail e ∉ S ∧ G.head e ∈ S

/-- Capacity of the outgoing cut arcs. -/
def cut_capacity (cap : E → ℝ) (S : Finset V) : ℝ := ∑ e ∈ G.leaving S, cap e

/-- Feasibility uses the edge bounds and conservation at all internal vertices. -/
def FeasibleFlow (s t : V) (cap f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ cap e) ∧ ∀ v, v ≠ s → v ≠ t → G.divergence f v = 0

/-- The value of a flow is its net departure from the source. -/
def flow_value (s : V) (f : E → ℝ) : ℝ := G.divergence f s

/-- Summing vertex balances cancels every arc internal to the chosen set.

Math Workspace anchor: h-38d3df21d54fc715 -/
theorem sum_divergence_eq_cut (f : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, G.divergence f v =
      (∑ e ∈ G.leaving S, f e) - ∑ e ∈ G.entering S, f e := by
  unfold divergence outflow inflow
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := S), Finset.sum_comm (s := S)]
  simp only [Finset.sum_ite_eq, leaving, entering, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh]

/-- In particular, total divergence over all vertices is zero. -/
theorem sum_divergence_eq_zero [Fintype V] (f : E → ℝ) :
    ∑ v, G.divergence f v = 0 := by
  rw [G.sum_divergence_eq_cut f Finset.univ]
  simp [leaving, entering]

/-- A cut separates the source from the sink, so its net crossing flow is the flow value.

Math Workspace anchor: h-38d3df21d54fc715 -/
theorem cut_value_eq {s t : V} {cap f : E → ℝ} (hf : G.FeasibleFlow s t cap f)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.flow_value s f = (∑ e ∈ G.leaving S, f e) - ∑ e ∈ G.entering S, f e := by
  rw [← G.sum_divergence_eq_cut]
  symm
  exact Finset.sum_eq_single_of_mem s hs fun v hv hvs =>
    hf.2 v hvs fun hvt => ht (hvt ▸ hv)

/-- The cut gap is unused outgoing capacity plus incoming flow.

Math Workspace anchor: h-38d3df21d54fc715 -/
theorem cut_gap_eq {s t : V} {cap f : E → ℝ} (hf : G.FeasibleFlow s t cap f)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.cut_capacity cap S - G.flow_value s f =
      (∑ e ∈ G.leaving S, (cap e - f e)) + ∑ e ∈ G.entering S, f e := by
  rw [G.cut_value_eq hf hs ht, Finset.sum_sub_distrib]
  unfold cut_capacity
  linarith

/-- Every feasible flow is bounded above by every source-sink cut.

Math Workspace anchor: h-38d3df21d54fc715 -/
theorem flow_value_le_cut_capacity {s t : V} {cap f : E → ℝ}
    (hf : G.FeasibleFlow s t cap f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.flow_value s f ≤ G.cut_capacity cap S := by
  have ho : 0 ≤ ∑ e ∈ G.leaving S, (cap e - f e) :=
    Finset.sum_nonneg fun e _ => sub_nonneg.mpr (hf.1 e).2
  have hi : 0 ≤ ∑ e ∈ G.entering S, f e :=
    Finset.sum_nonneg fun e _ => (hf.1 e).1
  linarith [G.cut_gap_eq hf hs ht]

/-- Equality requires saturation of all outgoing arcs and zero flow on all incoming arcs.

Math Workspace anchor: h-38d3df21d54fc715 -/
theorem flow_value_eq_cut_capacity_iff {s t : V} {cap f : E → ℝ}
    (hf : G.FeasibleFlow s t cap f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.flow_value s f = G.cut_capacity cap S ↔
      (∀ e ∈ G.leaving S, f e = cap e) ∧ (∀ e ∈ G.entering S, f e = 0) := by
  have ho := fun e (_ : e ∈ G.leaving S) => sub_nonneg.mpr (hf.1 e).2
  have hi := fun e (_ : e ∈ G.entering S) => (hf.1 e).1
  have gap := G.cut_gap_eq hf hs ht
  constructor
  · intro heq
    have hout : ∑ e ∈ G.leaving S, (cap e - f e) = 0 := by
      linarith [Finset.sum_nonneg ho, Finset.sum_nonneg hi]
    have hin : ∑ e ∈ G.entering S, f e = 0 := by
      linarith [Finset.sum_nonneg ho]
    exact ⟨fun e he => (sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg ho).mp hout e he)).symm,
      (Finset.sum_eq_zero_iff_of_nonneg hi).mp hin⟩
  · rintro ⟨hout, hin⟩
    rw [Finset.sum_eq_zero (fun e he => sub_eq_zero.mpr (hout e he).symm),
      Finset.sum_eq_zero hin] at gap
    linarith

end Network

end MathLibrary.NetworkFlow
