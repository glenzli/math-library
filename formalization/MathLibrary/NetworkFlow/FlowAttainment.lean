import MathLibrary.NetworkFlow.FiniteNetwork
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-! # Attainment of the maximum real flow value -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

private theorem continuous_divergence (v : V) :
    Continuous fun f : E → ℝ => G.divergence f v := by
  have incident (endpoint : E → V) :
      Continuous fun f : E → ℝ => ∑ e, if endpoint e = v then f e else 0 := by
    apply continuous_finset_sum
    intro e _
    by_cases h : endpoint e = v
    · simpa only [if_pos h] using (continuous_apply e : Continuous fun f : E → ℝ => f e)
    · simp only [if_neg h]
      exact continuous_const
  exact (incident G.tail).sub (incident G.head)

/-- The set of real feasible flows is compact and contains the zero flow for nonnegative capacities.
The continuous net source outflow therefore attains a maximum.

Math Workspace anchor: h-55e5018dd44e28fb -/
theorem exists_maximum_flow (s t : V) (cap : E → ℝ) (hcap : ∀ e, 0 ≤ cap e) :
    ∃ f, G.FeasibleFlow s t cap f ∧
      ∀ g, G.FeasibleFlow s t cap g → G.flow_value s g ≤ G.flow_value s f := by
  let box := Set.pi Set.univ fun e : E => Set.Icc 0 (cap e)
  let balances := ⋂ v : V, ⋂ (_ : v ≠ s), ⋂ (_ : v ≠ t), {f : E → ℝ | G.divergence f v = 0}
  have box_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have balances_closed : IsClosed balances :=
    isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (G.continuous_divergence v) continuous_const
  have membership (f : E → ℝ) : f ∈ box ∩ balances ↔ G.FeasibleFlow s t cap f := by
    simp [box, balances, FeasibleFlow, Pi.le_def, forall_and]
  have feasible_zero : G.FeasibleFlow s t cap (fun _ => 0) := by
    simp [FeasibleFlow, divergence, inflow, outflow, hcap]
  obtain ⟨f, hf, hmax⟩ := (box_compact.inter_right balances_closed).exists_isMaxOn
    ⟨_, (membership _).mpr feasible_zero⟩ (G.continuous_divergence s).continuousOn
  exact ⟨f, (membership f).mp hf, fun g hg => hmax ((membership g).mpr hg)⟩

end MathLibrary.NetworkFlow.Network
