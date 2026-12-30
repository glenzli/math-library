import MathLibrary.StochasticControl.BeliefBellman
import MathLibrary.StochasticControl.BeliefTraceLedger

/-! Exact finite path simulation under a deterministic coarsening of observations. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (distribution_eq_of_weights)

noncomputable section

open Classical in
def pushLaw {X Y : Type*} [Fintype X] [Fintype Y] (p : Distribution X) (f : X → Y) : Distribution Y where
  weight y := ∑ x, if f x = y then p.weight x else 0
  nonneg y := Finset.sum_nonneg fun x _ => by
    split
    · exact p.nonneg x
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp [p.sum_eq_one]

theorem pushLaw_mean {X Y : Type*} [Fintype X] [Fintype Y] (p : Distribution X) (f : X → Y) (g : Y → ℝ) :
    (pushLaw p f).mean g = p.mean (g ∘ f) := by
  classical
  simp only [Distribution.mean, pushLaw, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable {S A O Z : Type*} [Fintype S] [Fintype O] [Fintype Z]

def coarseKernel (K : Kernel S A O) (d : O → Z) : Kernel S A Z :=
  fun x a => pushLaw (K x a) fun z => (z.1, d z.2)

open Classical in
theorem coarseKernel_weight (K : Kernel S A O) (d : O → Z) (x : S) (a : A) (y : S) (z : Z) :
    (coarseKernel K d x a).weight (y, z) = ∑ o, if d o = z then (K x a).weight (y, o) else 0 := by
  simp only [coarseKernel, pushLaw, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ h
    simp [h]
  · simp

omit [Fintype S] [Fintype O] [Fintype Z] in
def coarseTrace (d : O → Z) : {n : ℕ} → Trace S A O n → Trace S A Z n
  | 0, _ => PUnit.unit
  | _ + 1, ((a, y, o), r) => ((a, y, d o), coarseTrace d r)

variable [Fintype A]

omit [Fintype O] [Fintype Z] in
def liftCoarsePolicy (d : O → Z) : {n : ℕ} → Policy A Z n → Policy A O n
  | 0, .stop => .stop
  | _ + 1, .step μ next => .step μ fun a o => liftCoarsePolicy d (next a (d o))

open Classical in
theorem coarseTrace_mass (K : Kernel S A O) (d : O → Z) {n : ℕ} (p : Policy A Z n) :
    ∀ (x : S) (r : Trace S A Z n),
      (∑ t, if coarseTrace d t = r then traceMass K (liftCoarsePolicy d p) x t else 0) =
        traceMass (coarseKernel K d) p x r := by
  induction p with
  | stop =>
      intro x r
      cases r
      simp only [coarseTrace, liftCoarsePolicy, traceMass]
      change (∑ _ : PUnit, (1 : ℝ)) = 1
      simp
  | @step n μ next ih =>
      rintro x ⟨⟨a, y, z⟩, r⟩
      change (∑ t : (A × (S × O)) × Trace S A O n,
        if coarseTrace (n := n + 1) d t = ((a, y, z), r) then
          traceMass K (liftCoarsePolicy d (.step μ next)) x t else 0) = _
      simp only [Fintype.sum_prod_type, coarseTrace, liftCoarsePolicy, traceMass]
      -- Expose the product type of the trace equality so it splits into coordinate equalities.
      change (∑ a' : A, ∑ y' : S, ∑ o : O, ∑ t : Trace S A O n,
        @ite ℝ ((((a', y', d o), coarseTrace d t) : (A × (S × Z)) × Trace S A Z n) = ((a, y, z), r))
          (Classical.propDecidable _)
          (μ.weight a' * (K x a').weight (y', o) * traceMass K (liftCoarsePolicy d (next a' (d o))) y' t) 0) = _
      simp only [Prod.mk.injEq, and_assoc]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single y]
        · simp only [true_and]
          have hsum (o : O) :
              (∑ t : Trace S A O n, if d o = z ∧ coarseTrace d t = r then
                μ.weight a * (K x a).weight (y, o) * traceMass K (liftCoarsePolicy d (next a (d o))) y t else 0) =
                if d o = z then μ.weight a * (K x a).weight (y, o) *
                  traceMass (coarseKernel K d) (next a z) y r else 0 := by
            by_cases ho : d o = z
            · rw [if_pos ho, ← ho, ← ih a (d o) y r, Finset.mul_sum]
              simp [ho, mul_ite]
            · simp [ho]
          simp only [hsum, coarseKernel_weight, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
        · intro y' _ hh
          simp [hh]
        · simp
      · intro a' _ hh
        simp [hh]
      · simp

/-- Math Workspace anchor: h-f690a8067231cee6

If a fine policy uses only the coarsened observations, the complete coarse path distribution is exact. -/
theorem coarseTrace_law (K : Kernel S A O) (d : O → Z) (b : Distribution S) {n : ℕ} (p : Policy A Z n) :
    pushLaw (traceLaw K (liftCoarsePolicy d p) b) (fun z => (z.1, coarseTrace d z.2)) =
      traceLaw (coarseKernel K d) p b := by
  classical
  apply distribution_eq_of_weights
  rintro ⟨x, r⟩
  simp only [pushLaw, traceLaw, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single x]
  · simp only [true_and]
    rw [← coarseTrace_mass K d p x r, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : coarseTrace d t = r <;> simp [ht]
  · intro x' _ hx
    simp [hx]
  · simp

omit [Fintype S] [Fintype A] [Fintype O] [Fintype Z] in
theorem realizedCost_coarseTrace (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) (d : O → Z)
    {n : ℕ} (x : S) (r : Trace S A O n) :
    realizedCost c terminal γ x (coarseTrace d r) = realizedCost c terminal γ x r := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rcases r with ⟨⟨a, y, o⟩, r⟩
      simp only [coarseTrace, realizedCost, ih]

theorem coarsening_expectedCost (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (d : O → Z) (b : Distribution S) {n : ℕ} (p : Policy A Z n) :
    expectedCost K c terminal γ b (liftCoarsePolicy d p) = expectedCost (coarseKernel K d) c terminal γ b p := by
  rw [expectedCost_eq_trace_mean, expectedCost_eq_trace_mean, ← coarseTrace_law K d b p, pushLaw_mean]
  apply congrArg (traceLaw K (liftCoarsePolicy d p) b).mean
  funext z
  exact (realizedCost_coarseTrace c terminal γ d z.1 z.2).symm

/-- Math Workspace anchor: h-f690a8067231cee6

Giving the fine observations cannot raise the least expected cost. -/
theorem fine_value_le_coarse [Nonempty A] (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (hγ : 0 ≤ γ) (d : O → Z) (fallback b : Distribution S) (n : ℕ) :
    beliefValue K c terminal γ fallback n b ≤ beliefValue (coarseKernel K d) c terminal γ fallback n b := by
  let p := optimalPolicy (coarseKernel K d) c terminal γ fallback n b
  calc
    _ ≤ expectedCost K c terminal γ b (liftCoarsePolicy d p) :=
      beliefValue_le_expectedCost K c terminal γ fallback hγ _ b
    _ = _ := (coarsening_expectedCost K c terminal γ d b p).trans
      (optimalPolicy_cost (coarseKernel K d) c terminal γ fallback n b)

end

end MathLibrary.StochasticControl.PartialObservation
