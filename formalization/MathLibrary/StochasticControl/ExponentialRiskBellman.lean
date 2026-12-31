import MathLibrary.StochasticControl.ExponentialCertaintyEquivalent

/-! Multiplicative Bellman recursion for finite fully observed exponential risk. -/

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

/-- The true expected exponential of the total cost of a finite history strategy. -/
def pathMoment (θ : ℝ) (g : S → ℝ) {ms : List (Stage.{u, v} S)} {x : S} (p : PolicyTree ms x) : ℝ :=
  p.expect (fun h => Real.exp (θ * Trajectory.total_cost g ms x h))

/-- The policy's certainty equivalent of the finite total cost. -/
def pathCertaintyEquivalent (θ : ℝ) (g : S → ℝ) {ms : List (Stage.{u, v} S)} {x : S}
    (p : PolicyTree ms x) : ℝ :=
  Real.log (pathMoment θ g p) / θ

/-- Math Workspace anchor: h-59e7ee0b09864abe

Under each actual history tree, the current exponential factor separates from continuation moments. -/
theorem pathMoment_cons (θ : ℝ) (g : S → ℝ) {m : Stage.{u, v} S} {ms} {x : S}
    (p : PolicyTree (m :: ms) x) :
    pathMoment θ g p = p.1.mean (fun a =>
      Real.exp (θ * m.cost x a) * (m.transition x a).mean (fun y => pathMoment θ g (p.2 a y))) := by
  unfold pathMoment
  simp only [PolicyTree.expect, Trajectory.total_cost, mul_add, Real.exp_add]
  congr 1
  funext a
  have hmul : ∀ {ys : List (Stage.{u, v} S)} {z : S} (q : PolicyTree ys z) (c : ℝ)
      (f : Trajectory ys z → ℝ), q.expect (fun h => c * f h) = c * q.expect f := by
    intro ys z q c f
    rw [q.expect_eq_weighted_sum, q.expect_eq_weighted_sum, Trajectory.mul_sum]
    congr 1
    funext record
    ring
  simp only [hmul, mean_scale]

theorem pathMoment_pos (θ : ℝ) (g : S → ℝ) {ms : List (Stage.{u, v} S)} {x : S}
    (p : PolicyTree ms x) : 0 < pathMoment θ g p := by
  induction ms generalizing x with
  | nil => exact Real.exp_pos _
  | cons m ms ih =>
    rw [pathMoment_cons]
    exact mean_pos_of_pos p.1 fun a => mul_pos (Real.exp_pos _) (mean_pos_of_pos _ fun y => ih _)

private def actionMoment (θ : ℝ) (m : Stage.{u, v} S) (w : S → ℝ) (x : S)
    (a : m.Action x) : ℝ := Real.exp (θ * m.cost x a) * (m.transition x a).mean w

/-- Minimize the exponential moment of the continuation multiplied by the instantaneous factor. -/
def momentStep (θ : ℝ) (m : Stage.{u, v} S) (w : S → ℝ) (x : S) : ℝ := by
  classical
  exact (Finset.univ.image (actionMoment θ m w x)).min' (Finset.univ_nonempty.image _)

theorem momentStep_le (θ : ℝ) (m : Stage.{u, v} S) (w : S → ℝ) (x : S) (a : m.Action x) :
    momentStep θ m w x ≤ actionMoment θ m w x a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))

theorem exists_moment_minimizer (θ : ℝ) (m : Stage.{u, v} S) (w : S → ℝ) (x : S) :
    ∃ a : m.Action x, actionMoment θ m w x a = momentStep θ m w x := by
  classical
  have h : momentStep θ m w x ∈ Finset.univ.image (actionMoment θ m w x) :=
    Finset.min'_mem _ _
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
  exact ⟨a, ha⟩

/-- Math Workspace anchor: h-59e7ee0b09864abe

The multiplicative terminal value and backward recursion. -/
def momentValue (θ : ℝ) (g : S → ℝ) : List (Stage.{u, v} S) → S → ℝ
  | [], x => Real.exp (θ * g x)
  | m :: ms, x => momentStep θ m (momentValue θ g ms) x

/-- The same value on the original cost scale. -/
def riskValue (θ : ℝ) (g : S → ℝ) (ms : List (Stage.{u, v} S)) (x : S) : ℝ :=
  Real.log (momentValue θ g ms x) / θ

theorem momentValue_le_pathMoment (θ : ℝ) (g : S → ℝ) {ms : List (Stage.{u, v} S)} {x : S}
    (p : PolicyTree ms x) : momentValue θ g ms x ≤ pathMoment θ g p := by
  induction ms generalizing x with
  | nil => exact le_rfl
  | cons m ms ih =>
    rw [pathMoment_cons]
    have h (a : m.Action x) : momentValue θ g (m :: ms) x ≤
        Real.exp (θ * m.cost x a) * (m.transition x a).mean (fun y => pathMoment θ g (p.2 a y)) :=
      (momentStep_le θ m (momentValue θ g ms) x a).trans
        (mul_le_mul_of_nonneg_left (Discounted.mean_mono _ fun y => ih (p.2 a y)) (Real.exp_pos _).le)
    simpa only [Distribution.mean_const] using
      Discounted.mean_mono p.1 (f := fun _ => momentValue θ g (m :: ms) x) h

/-- A table minimizing each local moment attains the value at every state, including every suffix. -/
def momentGreedy (θ : ℝ) (g : S → ℝ) : {ms : List (Stage.{u, v} S)} → MarkovPolicy ms → Prop
  | [], _ => True
  | m :: ms, p => (∀ x, actionMoment θ m (momentValue θ g ms) x (p.1 x) =
      momentValue θ g (m :: ms) x) ∧ momentGreedy θ g p.2

theorem exists_momentGreedy (θ : ℝ) (g : S → ℝ) (ms : List (Stage.{u, v} S)) :
    ∃ p : MarkovPolicy ms, momentGreedy θ g p := by
  induction ms with
  | nil => exact ⟨PUnit.unit, trivial⟩
  | cons m ms ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨⟨fun x => (exists_moment_minimizer θ m (momentValue θ g ms) x).choose, p⟩,
      fun x => (exists_moment_minimizer θ m (momentValue θ g ms) x).choose_spec, hp⟩

/-- Math Workspace anchor: h-59e7ee0b09864abe

A table greedy at every state and every remaining stage attains the multiplicative value. -/
theorem momentGreedy_pathMoment_eq (θ : ℝ) (g : S → ℝ) {ms : List (Stage.{u, v} S)}
    {p : MarkovPolicy ms} (h : momentGreedy θ g p) (x : S) :
    pathMoment θ g (p.to_tree x) = momentValue θ g ms x := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    rw [pathMoment_cons]
    change (Distribution.dirac (p.1 x)).mean _ = _
    rw [Distribution.mean_dirac]
    simp only [MarkovPolicy.to_tree, ih h.2]
    exact h.1 x

theorem momentValue_pos (θ : ℝ) (g : S → ℝ) (ms : List (Stage.{u, v} S)) (x : S) :
    0 < momentValue θ g ms x := by
  obtain ⟨p, hp⟩ := exists_momentGreedy θ g ms
  rw [← momentGreedy_pathMoment_eq θ g hp x]
  exact pathMoment_pos θ g _

/-- Math Workspace anchor: h-59e7ee0b09864abe

The terminal certainty equivalent is the terminal cost. -/
theorem riskValue_terminal {θ : ℝ} (hθ : 0 < θ) (g : S → ℝ) (x : S) :
    riskValue θ g [] x = g x := by
  rw [riskValue, momentValue, Real.log_exp, mul_div_cancel_left₀ _ hθ.ne']

/-- Math Workspace anchor: h-59e7ee0b09864abe

A deterministic Markov table is optimal against all history-dependent randomized trees. -/
theorem riskValue_optimal {θ : ℝ} (hθ : 0 < θ) (g : S → ℝ) (ms : List (Stage.{u, v} S)) :
    ∃ p : MarkovPolicy ms, momentGreedy θ g p ∧ ∀ x : S,
      pathCertaintyEquivalent θ g (p.to_tree x) = riskValue θ g ms x ∧
      IsLeast (Set.range fun q : PolicyTree ms x => pathCertaintyEquivalent θ g q) (riskValue θ g ms x) := by
  obtain ⟨p, hp⟩ := exists_momentGreedy θ g ms
  refine ⟨p, hp, fun x => ?_⟩
  have hh : pathCertaintyEquivalent θ g (p.to_tree x) = riskValue θ g ms x := by
    rw [pathCertaintyEquivalent, momentGreedy_pathMoment_eq θ g hp x, riskValue]
  refine ⟨hh, ⟨⟨p.to_tree x, hh⟩, ?_⟩⟩
  rintro _ ⟨q, rfl⟩
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (momentValue_pos θ g ms x) (momentValue_le_pathMoment θ g q)) hθ.le

theorem exp_riskValue_eq_momentValue {θ : ℝ} (hθ : 0 < θ)
    (g : S → ℝ) (ms : List (Stage.{u, v} S)) (x : S) :
    Real.exp (θ * riskValue θ g ms x) = momentValue θ g ms x := by
  rw [riskValue, mul_comm, div_mul_cancel₀ _ hθ.ne', Real.exp_log (momentValue_pos θ g ms x)]

private theorem log_actionMoment {θ : ℝ} (hθ : 0 < θ) (g : S → ℝ) (m : Stage.{u, v} S)
    (ms : List (Stage.{u, v} S)) (x : S) (a : m.Action x) :
    Real.log (actionMoment θ m (momentValue θ g ms) x a) / θ =
      m.cost x a + certaintyEquivalent (m.transition x a) θ (riskValue θ g ms) := by
  unfold actionMoment certaintyEquivalent exponentialMoment
  simp_rw [exp_riskValue_eq_momentValue hθ]
  rw [Real.log_mul (Real.exp_ne_zero _) (mean_pos_of_pos _ (momentValue_pos θ g ms)).ne',
    Real.log_exp, add_div, mul_div_cancel_left₀ _ hθ.ne']

/-- Math Workspace anchor: h-59e7ee0b09864abe

In cost units, the Bellman step minimizes the stage cost plus the continuation certainty equivalent. -/
theorem riskValue_Bellman {θ : ℝ} (hθ : 0 < θ) (g : S → ℝ) (m : Stage.{u, v} S)
    (ms : List (Stage.{u, v} S)) (x : S) :
    IsLeast (Set.range fun a : m.Action x =>
      m.cost x a + certaintyEquivalent (m.transition x a) θ (riskValue θ g ms)) (riskValue θ g (m :: ms) x) := by
  obtain ⟨a, ha⟩ := exists_moment_minimizer θ m (momentValue θ g ms) x
  refine ⟨⟨a, ?_⟩, ?_⟩
  · change m.cost x a + certaintyEquivalent (m.transition x a) θ (riskValue θ g ms) = _
    rw [← log_actionMoment hθ g m ms x a, ha]
    rfl
  · rintro _ ⟨b, rfl⟩
    change riskValue θ g (m :: ms) x ≤ m.cost x b + certaintyEquivalent (m.transition x b) θ (riskValue θ g ms)
    rw [← log_actionMoment hθ g m ms x b, riskValue]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (momentValue_pos θ g (m :: ms) x) (momentStep_le θ m (momentValue θ g ms) x b)) hθ.le

end

end MathLibrary.StochasticControl.ExponentialRisk
