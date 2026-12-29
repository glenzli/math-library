import MathLibrary.StochasticControl.BeliefPolicyCost

/-! The finite discounted ledger as a function of actual hidden states and chosen actions. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (mean_scale)

noncomputable section

variable {S A O : Type*}

def traceCharge (c : S → A → ℝ) : {n : ℕ} → S → Trace S A O n → Fin n → ℝ
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, x, ((a, y, _), rest), i => Fin.cases (c x a) (traceCharge c y rest) i

def traceTerminalState : {n : ℕ} → S → Trace S A O n → S
  | 0, x, _ => x
  | _ + 1, _, ((_, y, _), rest) => traceTerminalState y rest

/-- Math Workspace anchor: h-31ee3cf794e03ccf

The realized ledger discounts each future charge once per elapsed step. -/
def realizedCost (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) : {n : ℕ} → S → Trace S A O n → ℝ
  | 0, x, _ => terminal x
  | _ + 1, x, ((a, y, _), rest) => c x a + γ * realizedCost c terminal γ y rest

theorem realizedCost_sum (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) {n : ℕ} (x : S) (r : Trace S A O n) :
    realizedCost c terminal γ x r = (∑ i : Fin n, γ ^ (i : ℕ) * traceCharge c x r i) +
      γ ^ n * terminal (traceTerminalState x r) := by
  induction n generalizing x with
  | zero => simp [realizedCost, traceTerminalState]
  | succ n ih =>
      rcases r with ⟨⟨a, y, o⟩, r⟩
      rw [realizedCost, ih y r, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, traceCharge, Fin.cases_zero, Fin.val_succ, pow_succ,
        Fin.cases_succ, one_mul, traceTerminalState, mul_add, add_assoc]
      rw [Finset.mul_sum]
      congr 2
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · ring

variable [Fintype S] [Fintype A] [Fintype O]

private def traceLawAt (K : Kernel S A O) {n : ℕ} (p : Policy A O n) (x : S) : Distribution (Trace S A O n) :=
  ⟨traceMass K p x, traceMass_nonneg K p x, traceMass_sum K p x⟩

theorem stateCost_eq_trace_mean (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    {n : ℕ} (p : Policy A O n) (x : S) :
    stateCost K c terminal γ p x = ∑ r, traceMass K p x r * realizedCost c terminal γ x r := by
  induction p generalizing x with
  | stop =>
      change terminal x = ∑ _ : PUnit, 1 * terminal x
      simp
  | @step n μ next ih =>
      symm
      change (∑ z : (A × (S × O)) × Trace S A O n,
          (μ.weight z.1.1 * (K x z.1.1).weight z.1.2 * traceMass K (next z.1.1 z.1.2.2) z.1.2.1 z.2) *
            (c x z.1.1 + γ * realizedCost c terminal γ z.1.2.1 z.2)) = _
      rw [Fintype.sum_prod_type]
      have hsum (a : A) (z : S × O) :
          (∑ r : Trace S A O n, (μ.weight a * (K x a).weight z * traceMass K (next a z.2) z.1 r) *
            (c x a + γ * realizedCost c terminal γ z.1 r)) =
          μ.weight a * (K x a).weight z * (c x a + γ * stateCost K c terminal γ (next a z.2) z.1) := by
        simp_rw [mul_assoc (μ.weight a * (K x a).weight z)]
        rw [← Finset.mul_sum]
        change _ * (traceLawAt K (next a z.2) z.1).mean (fun r => c x a + γ * realizedCost c terminal γ z.1 r) = _
        rw [Distribution.mean_const_add, mean_scale]
        exact congrArg (fun r => μ.weight a * (K x a).weight z * (c x a + γ * r)) (ih a z.2 z.1).symm
      simp_rw [hsum]
      have hstage : (∑ z : A × (S × O), μ.weight z.1 * (K x z.1).weight z.2 *
          (c x z.1 + γ * stateCost K c terminal γ (next z.1 z.2.2) z.2.1)) =
        μ.mean fun a => (K x a).mean (fun z => c x a + γ * stateCost K c terminal γ (next a z.2) z.1) := by
        rw [Fintype.sum_prod_type]
        simp only [Distribution.mean, mul_assoc, ← Finset.mul_sum]
      rw [hstage]
      change _ = μ.mean fun a => c x a + γ * (K x a).mean (fun z => stateCost K c terminal γ (next a z.2) z.1)
      apply congrArg μ.mean
      funext a
      rw [Distribution.mean_const_add, mean_scale]

theorem expectedCost_eq_trace_mean (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (b : Distribution S) {n : ℕ} (p : Policy A O n) :
    expectedCost K c terminal γ b p = (traceLaw K p b).mean fun z => realizedCost c terminal γ z.1 z.2 := by
  simp only [expectedCost, Distribution.mean, traceLaw, Fintype.sum_prod_type, stateCost_eq_trace_mean,
    mul_assoc, Finset.mul_sum]

end

end MathLibrary.StochasticControl.PartialObservation
