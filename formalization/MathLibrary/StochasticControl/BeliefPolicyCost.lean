import MathLibrary.StochasticControl.BeliefContinuity

/-! Actual finite traces and expected discounted costs of partially observed policies. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (mean_add mean_scale mean_mix mix)

universe u v w

noncomputable section

variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Fintype A] [Fintype O]

/-- A finite policy tree branches on its public action and observation, with an action law at each node. -/
inductive Policy (A : Type v) (O : Type w) [Fintype A] : ℕ → Type (max v w)
  | stop : Policy A O 0
  | step {n : ℕ} (actions : Distribution A) (next : A → O → Policy A O n) : Policy A O (n + 1)

/-- The hidden state after each action is retained in this trace for computing probabilities. -/
def Trace (S : Type u) (A : Type v) (O : Type w) : ℕ → Type (max u v w)
  | 0 => PUnit
  | n + 1 => (A × (S × O)) × Trace S A O n

instance traceFintype (n : ℕ) : Fintype (Trace S A O n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih => change Fintype ((A × (S × O)) × Trace S A O n); infer_instance

def traceMass (K : Kernel S A O) : {n : ℕ} → Policy A O n → S → Trace S A O n → ℝ
  | 0, .stop, _, _ => 1
  | _ + 1, .step μ next, x, ((a, y, o), rest) =>
      μ.weight a * (K x a).weight (y, o) * traceMass K (next a o) y rest

theorem traceMass_nonneg (K : Kernel S A O) {n : ℕ} (π : Policy A O n) :
    ∀ x t, 0 ≤ traceMass K π x t := by
  induction π with
  | stop => exact fun _ _ => zero_le_one
  | step μ next ih =>
      rintro x ⟨⟨a, y, o⟩, rest⟩
      exact mul_nonneg (mul_nonneg (μ.nonneg a) ((K x a).nonneg (y, o))) (ih a o y rest)

theorem traceMass_sum (K : Kernel S A O) {n : ℕ} (π : Policy A O n) :
    ∀ x, ∑ t, traceMass K π x t = 1 := by
  induction π with
  | stop => intro x; change (∑ _ : PUnit, (1 : ℝ)) = 1; simp
  | @step n μ next ih =>
      intro x
      change (∑ z : (A × (S × O)) × Trace S A O n,
        μ.weight z.1.1 * (K x z.1.1).weight z.1.2 * traceMass K (next z.1.1 z.1.2.2) z.1.2.1 z.2) = 1
      calc
        _ = ∑ z : A × (S × O), μ.weight z.1 * (K x z.1).weight z.2 := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.mul_sum, ih, mul_one]
        _ = 1 := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.mul_sum, Distribution.sum_eq_one, mul_one]

def traceLaw (K : Kernel S A O) {n : ℕ} (π : Policy A O n) (b : Distribution S) :
    Distribution (S × Trace S A O n) where
  weight z := b.weight z.1 * traceMass K π z.1 z.2
  nonneg z := mul_nonneg (b.nonneg z.1) (traceMass_nonneg K π z.1 z.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, traceMass_sum, mul_one, Distribution.sum_eq_one]

/-- Iterated conditional expectation of current-state costs, with the terminal cost discounted. -/
def stateCost (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) :
    {n : ℕ} → Policy A O n → S → ℝ
  | 0, .stop, x => terminal x
  | _ + 1, .step μ next, x => μ.mean fun a =>
      c x a + γ * (K x a).mean fun z => stateCost K c terminal γ (next a z.2) z.1

def expectedCost (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (b : Distribution S) {n : ℕ} (π : Policy A O n) : ℝ :=
  b.mean (stateCost K c terminal γ π)

private theorem mean_comm (b : Distribution S) (μ : Distribution A) (g : S → A → ℝ) :
    (b.mean fun x => μ.mean (g x)) = μ.mean fun a => b.mean fun x => g x a := by
  simp only [Distribution.mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] in
theorem weighted_posterior_mean (K : Kernel S A O) (fallback b : Distribution S) (a : A) (o : O)
    (f : S → ℝ) :
    observationMass K b a o * (posterior K fallback b a o).mean f = ∑ y, nextMass K b a y o * f y := by
  simp only [Distribution.mean, Finset.mul_sum, ← mul_assoc, mass_mul_posterior]

omit [Fintype A] in
theorem mean_over_posteriors (K : Kernel S A O) (fallback b : Distribution S) (a : A) (f : S → ℝ) :
    (∑ o, observationMass K b a o * (posterior K fallback b a o).mean f) = (prediction K b a).mean f := by
  have h (y : S) : (∑ o, nextMass K b a y o) = (prediction K b a).weight y := by
    simpa only [mass_mul_posterior] using average_posterior K fallback b a y
  calc
    _ = ∑ o, ∑ y, nextMass K b a y o * f y :=
      Finset.sum_congr rfl fun o _ => weighted_posterior_mean K fallback b a o f
    _ = _ := by
      unfold Distribution.mean
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h]

def stageExpectedCost (K : Kernel S A O) (c : S → A → ℝ) (γ : ℝ) (b : Distribution S)
    (μ : Distribution A) (tail : A → O → S → ℝ) : ℝ :=
  b.mean fun x => μ.mean fun a => c x a + γ * (K x a).mean fun z => tail a z.2 z.1

/-- Condition any hidden-state continuation cost on the actual action and observation. -/
theorem stageExpectedCost_eq (K : Kernel S A O) (c : S → A → ℝ) (γ : ℝ)
    (b fallback : Distribution S) (μ : Distribution A) (tail : A → O → S → ℝ) :
    stageExpectedCost K c γ b μ tail = μ.mean fun a =>
      b.mean (fun x => c x a) + γ * ∑ o,
        weightedContinuation K fallback (fun q => q.mean (tail a o)) b a o := by
  rw [stageExpectedCost, mean_comm]
  apply congrArg μ.mean
  funext a
  rw [mean_add, mean_scale, ← mean_mix]
  simp only [weightedContinuation, weighted_posterior_mean]
  congr 2
  change (∑ z : S × O, nextMass K b a z.1 z.2 * tail a z.2 z.1) = _
  exact Fintype.sum_prod_type_right _

/-- The expected policy cost conditions on actual observations, weighted by their probabilities. -/
theorem expectedCost_step (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (b fallback : Distribution S) {n : ℕ} (μ : Distribution A) (next : A → O → Policy A O n) :
    expectedCost K c terminal γ b (.step μ next) = μ.mean fun a =>
      b.mean (fun x => c x a) + γ * ∑ o,
        weightedContinuation K fallback (fun q => expectedCost K c terminal γ q (next a o)) b a o :=
  stageExpectedCost_eq K c γ b fallback μ fun a o => stateCost K c terminal γ (next a o)

def actionCost (K : Kernel S A O) (c : S → A → ℝ) (γ : ℝ)
    (fallback : Distribution S) (V : Distribution S → ℝ) (b : Distribution S) (a : A) : ℝ :=
  b.mean (fun x => c x a) + γ * ∑ o, weightedContinuation K fallback V b a o

omit [Fintype A] in
theorem actionCost_fallback_irrelevant (K : Kernel S A O) (c : S → A → ℝ) (γ : ℝ)
    (d d' : Distribution S) (V : Distribution S → ℝ) (b : Distribution S) (a : A) :
    actionCost K c γ d V b a = actionCost K c γ d' V b a := by
  simp only [actionCost, weightedContinuation_fallback_irrelevant K d d' V]

end

end MathLibrary.StochasticControl.PartialObservation
