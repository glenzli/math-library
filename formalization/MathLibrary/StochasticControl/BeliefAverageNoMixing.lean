import MathLibrary.StochasticControl.PositiveBeliefFilterExamples
import MathLibrary.StochasticControl.BeliefBellman

/-! Identity hidden dynamics and uninformative observations preserve initial average costs. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.PartialObservation

open StochasticProcesses (tvDistance)

noncomputable section

/-- Math Workspace anchor: h-1d61b2694db3e63b

The unique action has running costs zero and one in the two original states. -/
def identityBeliefRunningCost (x : Bool) (_ : Unit) : ℝ := if x then 1 else 0

private theorem identityBeliefRunningCost_mean (b : Distribution Bool) (a : Unit) :
    b.mean (fun x => identityBeliefRunningCost x a) = b.weight true := by
  rw [Distribution.mean, Fintype.sum_bool]
  norm_num [identityBeliefRunningCost]

/-- Math Workspace anchor: h-1d61b2694db3e63b

Every actual finite horizon has expected cost equal to its length times the initial second-state probability. -/
theorem identityBelief_expected_cost (fallback b : Distribution Bool) {n : ℕ} (π : Policy Unit Bool n) :
    expectedCost identityExampleKernel identityBeliefRunningCost (fun _ => 0) 1 b π =
      (n : ℝ) * b.weight true := by
  induction π with
  | stop => simp [expectedCost, stateCost]
  | @step n μ next ih =>
    rw [expectedCost_step identityExampleKernel identityBeliefRunningCost (fun _ => 0) 1 b fallback]
    have ho (a : Unit) : ∑ o, observationMass identityExampleKernel b a o = 1 :=
      (observationLaw identityExampleKernel b a).sum_eq_one
    have hpost (a : Unit) (o : Bool) : posterior identityExampleKernel fallback b a o = b := by
      cases a
      exact identityExample_posterior fallback b o
    simp only [identityBeliefRunningCost_mean, one_mul, weightedContinuation, hpost, ih, ← Finset.sum_mul,
      ho, one_mul, Distribution.mean_const, Nat.cast_succ, add_mul]
    ring

/-- Math Workspace anchor: h-1d61b2694db3e63b

The expected per-period cost converges to the initial second-state mass. -/
theorem identityBelief_average_cost (fallback b : Distribution Bool) (π : (n : ℕ) → Policy Unit Bool n) :
    Tendsto (fun n : ℕ => expectedCost identityExampleKernel identityBeliefRunningCost (fun _ => 0)
      1 b (π n) / (n : ℝ)) atTop (𝓝 (b.weight true)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [identityBelief_expected_cost fallback, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

private theorem identityBelief_action_value (fallback b : Distribution Bool) (h : Distribution Bool → ℝ)
    (a : Unit) :
    actionCost identityExampleKernel identityBeliefRunningCost 1 fallback h b a =
      b.weight true + h b := by
  have ho : ∑ o, observationMass identityExampleKernel b a o = 1 :=
    (observationLaw identityExampleKernel b a).sum_eq_one
  have hp (o : Bool) : posterior identityExampleKernel fallback b a o = b := by
    cases a
    exact identityExample_posterior fallback b o
  simp only [actionCost, identityBeliefRunningCost_mean, weightedContinuation, hp,
    one_mul, ← Finset.sum_mul, ho]

/-- Math Workspace anchor: h-1d61b2694db3e63b

There is no common additive average Bellman solution on all initial beliefs. -/
theorem identityBelief_no_common_average_solution (fallback : Distribution Bool) :
    ¬ ∃ g : ℝ, ∃ h : Distribution Bool → ℝ,
      ∀ b, g + h b = finiteMin (actionCost identityExampleKernel identityBeliefRunningCost 1 fallback h b) := by
  rintro ⟨g, h, hh⟩
  have he (b : Distribution Bool) : g = b.weight true := by
    obtain ⟨a, ha⟩ := finiteMin_attained (actionCost identityExampleKernel identityBeliefRunningCost 1 fallback h b)
    rw [identityBelief_action_value, ← hh b] at ha
    linarith only [ha]
  have h₀ := he (Distribution.dirac false)
  have h₁ := he (Distribution.dirac true)
  norm_num [Distribution.dirac] at h₀ h₁
  linarith only [h₀, h₁]

/-- Math Workspace anchor: h-1d61b2694db3e63b

The original two identity rows have total variation one. -/
theorem identityBelief_row_variation : tvDistance (identityExampleTransition () false).weight
    (identityExampleTransition () true).weight = 1 := by
  norm_num [tvDistance, Fintype.sum_bool, identityExampleTransition, Distribution.dirac]

end

end MathLibrary.StochasticControl.PartialObservation
