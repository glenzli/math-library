import MathLibrary.NetworkFlow.LowerBoundCirculation
import MathLibrary.NetworkFlow.ResidualReachability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-! # Improving a feasible real flow along residual reachability

A walk determines a signed change of the original arc coordinates. At a tight bound its sign
points into the feasible box. Finiteness gives one positive step size that works on all arcs,
even if the walk uses the same arc more than once.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

private theorem divergence_single_arc [DecidableEq E] (e : E) (r : ℝ) (v : V) :
    G.divergence (fun a => if a = e then r else 0) v =
      (if G.tail e = v then r else 0) - (if G.head e = v then r else 0) := by
  have incident (endpoint : E → V) :
      (∑ a, if endpoint a = v then (if a = e then r else 0) else 0) =
        if endpoint e = v then r else 0 := by
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · simp
    · intro a _ different
      simp [different]
  simp only [divergence, outflow, inflow, incident]

private theorem divergence_scale (r : ℝ) (adjustment : E → ℝ) (v : V) :
    G.divergence (fun e => r * adjustment e) v = r * G.divergence adjustment v := by
  simp [divergence, outflow, inflow, mul_sub, Finset.mul_sum, mul_ite]

/-- At an active lower or upper bound, the sign of the change points into the flow box. -/
private def AdmissibleDirection (cap f adjustment : E → ℝ) : Prop :=
  (∀ e, f e = 0 → 0 ≤ adjustment e) ∧ ∀ e, f e = cap e → adjustment e ≤ 0

private theorem direction_of_residual_step {cap f : E → ℝ} {s t : V}
    (step : G.ResidualStep cap f s t) :
    ∃ δ, AdmissibleDirection cap f δ ∧ ∀ v,
      G.divergence δ v = (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
  classical
  cases step with
  | forward e positive =>
      refine ⟨fun a => if a = e then 1 else 0, ⟨?_, ?_⟩, ?_⟩
      · intro a _
        by_cases same : a = e <;> norm_num [same]
      · intro a saturated
        by_cases same : a = e
        · subst a
          exact ((ne_of_lt positive) saturated).elim
        · simp [same]
      · exact G.divergence_single_arc e 1
  | backward e positive =>
      refine ⟨fun a => if a = e then -1 else 0, ⟨?_, ?_⟩, ?_⟩
      · intro a empty
        by_cases same : a = e
        · subst a
          exact ((ne_of_gt positive) empty).elim
        · simp [same]
      · intro a _
        by_cases same : a = e <;> norm_num [same]
      · intro v
        rw [G.divergence_single_arc]
        by_cases htail : G.tail e = v <;> by_cases hhead : G.head e = v <;>
          simp [htail, hhead]

private theorem direction_of_residual_walk {cap f : E → ℝ} {s t : V}
    (walk : G.ResidualReachable cap f s t) :
    ∃ δ, AdmissibleDirection cap f δ ∧ ∀ v,
      G.divergence δ v = (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
  induction walk with
  | refl =>
      refine ⟨fun _ => 0, ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩, fun v => ?_⟩
      simp [divergence, outflow, inflow]
  | tail _ step ih =>
      obtain ⟨δ, ⟨δlow, δup⟩, hδ⟩ := ih
      obtain ⟨σ, ⟨σlow, σup⟩, hσ⟩ := G.direction_of_residual_step step
      refine ⟨fun e => δ e + σ e, ⟨?_, ?_⟩, fun v => ?_⟩
      · exact fun e tight => add_nonneg (δlow e tight) (σlow e tight)
      · exact fun e tight => add_nonpos (δup e tight) (σup e tight)
      · rw [G.divergence_add, hδ, hσ]
        abel

private theorem exists_positive_feasible_step {cap f δ : E → ℝ}
    (bounds : ∀ e, 0 ≤ f e ∧ f e ≤ cap e) (direction : AdmissibleDirection cap f δ) :
    ∃ k > 0, ∀ e, 0 ≤ f e + k * δ e ∧ f e + k * δ e ≤ cap e := by
  classical
  have local_step (e : E) : ∃ ε > 0, ∀ k, 0 ≤ k → k ≤ ε →
      0 ≤ f e + k * δ e ∧ f e + k * δ e ≤ cap e := by
    rcases lt_trichotomy (δ e) 0 with negative | zero | positive
    · have positive_f : 0 < f e := (bounds e).1.lt_of_ne' fun at_zero =>
        (not_le_of_gt negative) (direction.1 e at_zero)
      refine ⟨f e / -δ e, div_pos positive_f (neg_pos.mpr negative), fun k hk hsmall => ?_⟩
      have hmul := (le_div_iff₀ (neg_pos.mpr negative)).mp hsmall
      rw [mul_neg] at hmul
      have hu := mul_nonpos_of_nonneg_of_nonpos hk negative.le
      exact ⟨by linarith, by linarith [(bounds e).2]⟩
    · exact ⟨1, zero_lt_one, fun k _ _ => by simpa [zero] using bounds e⟩
    · have slack : 0 < cap e - f e := sub_pos.mpr ((bounds e).2.lt_of_ne fun at_cap =>
        (not_le_of_gt positive) (direction.2 e at_cap))
      refine ⟨(cap e - f e) / δ e, div_pos slack positive, fun k hk hsmall => ?_⟩
      have hmul := (le_div_iff₀ positive).mp hsmall
      exact ⟨add_nonneg (bounds e).1 (mul_nonneg hk positive.le), by linarith⟩
  choose ε positive works using local_step
  have uniform (S : Finset E) : ∃ k > 0, ∀ e ∈ S, k ≤ ε e := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert e S _ ih =>
        obtain ⟨k, hk, hsmall⟩ := ih
        refine ⟨min (ε e) k, lt_min (positive e) hk, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | member
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hsmall a member)
  obtain ⟨k, hk, hsmall⟩ := uniform Finset.univ
  exact ⟨k, hk, fun e => works e k hk.le (hsmall e (Finset.mem_univ e))⟩

/-- A residual path between distinct terminals gives a feasible flow with strictly greater value.

Math Workspace anchor: h-55e5018dd44e28fb -/
theorem exists_improved_flow_of_residual_reachability {s t : V} (hst : s ≠ t)
    {cap f : E → ℝ} (hf : G.FeasibleFlow s t cap f)
    (walk : G.ResidualReachable cap f s t) :
    ∃ g, G.FeasibleFlow s t cap g ∧ G.flow_value s f < G.flow_value s g := by
  obtain ⟨δ, signs, hδ⟩ := G.direction_of_residual_walk walk
  obtain ⟨k, hk, bounds⟩ := exists_positive_feasible_step hf.1 signs
  let g := fun e => f e + k * δ e
  have balance (v : V) : G.divergence g v = G.divergence f v +
      k * ((if s = v then 1 else 0) - (if t = v then 1 else 0)) := by
    dsimp [g]
    rw [G.divergence_add, G.divergence_scale, hδ]
  refine ⟨g, ⟨bounds, ?_⟩, ?_⟩
  · intro v hvs hvt
    rw [balance, hf.2 v hvs hvt]
    simp [Ne.symm hvs, Ne.symm hvt]
  · unfold flow_value
    rw [balance]
    simp [Ne.symm hst, hk]

end MathLibrary.NetworkFlow.Network
