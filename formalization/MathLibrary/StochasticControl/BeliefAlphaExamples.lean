import MathLibrary.StochasticControl.BeliefPruning
import MathLibrary.StochasticControl.BeliefObservationValue

/-! The value of an observation and the complete two-state continuation-tree calculation. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation.Alpha

open AverageCost (atom distribution_eq_of_weights mean_atom mean_mix mix)

noncomputable section

variable {S A O : Type*} [Fintype S] [Fintype O]

theorem envelope_mean_le {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (w : Distribution O)
    (B : O → Distribution S) :
    (w.mean fun o => lowerEnvelope Γ hΓ (B o).weight) ≤ lowerEnvelope Γ hΓ (mix w B).weight := by
  apply le_lowerEnvelope hΓ
  intro α ha
  rw [linearCost_mean, mean_mix]
  exact Discounted.mean_mono w fun o => lowerEnvelope_le _ _ ha

theorem envelope_mean_eq_of_common_region {Γ : Finset (S → ℝ)} (w : Distribution O) (B : O → Distribution S)
    {α : S → ℝ} (hα : α ∈ Γ) (hB : ∀ o, 0 < w.weight o → (B o).weight ∈ minimizingRegion Γ α) :
    (w.mean fun o => lowerEnvelope Γ ⟨α, hα⟩ (B o).weight) = lowerEnvelope Γ ⟨α, hα⟩ (mix w B).weight := by
  refine le_antisymm (envelope_mean_le _ _ _) ?_
  have he : (w.mean fun o => lowerEnvelope Γ ⟨α, hα⟩ (B o).weight) = (mix w B).mean α := by
    rw [mean_mix]
    simp only [Distribution.mean]
    apply Finset.sum_congr rfl
    intro o _
    rcases (w.nonneg o).eq_or_lt with hn | hp
    · rw [← hn, zero_mul, zero_mul]
    · rw [lowerEnvelope_on_region hα (hB o hp), linearCost_mean, Distribution.mean]
  rw [he]
  exact lowerEnvelope_le _ _ hα

def observeOnly (Q : S → Distribution O) : Kernel S PUnit.{1} O :=
  transitionThenObserve (fun x _ => Distribution.dirac x) Q

theorem observeOnly_prediction (Q : S → Distribution O) (b : Distribution S) :
    prediction (observeOnly Q) b PUnit.unit = b := by
  rw [observeOnly, prediction_transitionThenObserve]
  apply distribution_eq_of_weights
  intro x
  change (b.mean fun y => (Distribution.dirac y).weight x) = _
  have he : (fun y => (Distribution.dirac y).weight x) = atom x := by
    funext y
    simp only [Distribution.dirac, atom]
    rw [eq_comm (a := x) (b := y)]
  rw [he, mean_atom]

/-- Math Workspace anchor: h-aafed79827f71357

The mean posterior of a free state-preserving observation is the original prior. -/
theorem observeOnly_mean_posterior (Q : S → Distribution O) (d b : Distribution S) :
    mix (observationLaw (observeOnly Q) b PUnit.unit) (posterior (observeOnly Q) d b PUnit.unit) = b := by
  apply distribution_eq_of_weights
  intro x
  change (∑ o, observationMass (observeOnly Q) b PUnit.unit o * (posterior (observeOnly Q) d b PUnit.unit o).weight x) = _
  rw [average_posterior (observeOnly Q) d b PUnit.unit x, observeOnly_prediction]

variable [Fintype A] [Nonempty A]

def observedValue (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (d b : Distribution S) (Q : S → Distribution O) (n : ℕ) : ℝ :=
  (observationLaw (observeOnly Q) b PUnit.unit).mean (fun o =>
    beliefValue K c terminal γ d n (posterior (observeOnly Q) d b PUnit.unit o))

/-- Math Workspace anchor: h-aafed79827f71357

Finite Jensen comparison for a state-preserving observation followed by optimal control. -/
theorem observedValue_le (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (d b : Distribution S) (Q : S → Distribution O) (n : ℕ) :
    observedValue K c terminal γ d b Q n ≤ beliefValue K c terminal γ d n b := by
  simp only [observedValue, beliefValue_eq_lowerEnvelope K c terminal γ d hγ n]
  have h := envelope_mean_le (vectors_nonempty K c terminal γ n) (observationLaw (observeOnly Q) b PUnit.unit)
    (posterior (observeOnly Q) d b PUnit.unit)
  rwa [observeOnly_mean_posterior] at h

theorem observedValue_eq_of_common_region (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (hγ : 0 ≤ γ) (d b : Distribution S) (Q : S → Distribution O) (n : ℕ) {α : S → ℝ}
    (hα : α ∈ vectors K c terminal γ n)
    (hB : ∀ o, 0 < observationMass (observeOnly Q) b PUnit.unit o →
      (posterior (observeOnly Q) d b PUnit.unit o).weight ∈ minimizingRegion (vectors K c terminal γ n) α) :
    observedValue K c terminal γ d b Q n = beliefValue K c terminal γ d n b := by
  simp only [observedValue, beliefValue_eq_lowerEnvelope K c terminal γ d hγ n]
  have h := envelope_mean_eq_of_common_region (observationLaw (observeOnly Q) b PUnit.unit)
    (posterior (observeOnly Q) d b PUnit.unit) hα hB
  rwa [observeOnly_mean_posterior] at h

theorem observedValue_fee_iff (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (d b : Distribution S) (Q : S → Distribution O) (n : ℕ) (fee : ℝ) :
    fee + observedValue K c terminal γ d b Q n < beliefValue K c terminal γ d n b ↔
      fee < beliefValue K c terminal γ d n b - observedValue K c terminal γ d b Q n :=
  lt_sub_iff_add_lt.symm

namespace FiniteExample

open ObservationValue

def continuationAction (positive negative o : Bool) : Bool := if o then positive else negative

def oneActionPolicy (a : Bool) : Policy Bool PUnit.{1} 1 :=
  .step (Distribution.dirac a) fun _ _ => .stop

theorem oneActionPolicy_cost (a x : Bool) : stateCost lateKernel loss 0 1 (oneActionPolicy a) x = loss x a := by
  simp [oneActionPolicy, stateCost]

/-- Math Workspace anchor: h-576d492f75063d30

The cost vector for a fixed two-stage experiment and a specified child action in each observation branch. -/
def experimentVector (k : ℝ) (a positive negative x : Bool) : ℝ :=
  observationFee k x a + (Noisy.kernel x a).mean fun z => loss z.1 (continuationAction positive negative z.2)

theorem experimentVector_mean (k : ℝ) (b : Distribution Bool) (a positive negative : Bool) :
    b.mean (experimentVector k a positive negative) = stageExpectedCost Noisy.kernel (observationFee k) 1 b
      (Distribution.dirac a) (fun _ o => stateCost lateKernel loss 0 1
        (oneActionPolicy (continuationAction positive negative o))) := by
  unfold experimentVector
  simp only [stageExpectedCost, Distribution.mean_dirac, one_mul, oneActionPolicy_cost]

theorem experimentVector_row (k : ℝ) (a positive negative x : Bool) : experimentVector k a positive negative x =
    observationFee k x a + (readings BinaryPrediction.emission x a).mean
      (fun o => loss x (continuationAction positive negative o)) := by
  cases x <;> cases a <;>
    norm_num [experimentVector, Noisy.kernel, experiment, observationExperiment, transitionThenObserve,
      Distribution.mean, Fintype.sum_prod_type, Distribution.dirac]

theorem skipped_vector (k : ℝ) (p n x : Bool) : experimentVector k false p n x = loss x n := by
  simp [experimentVector_row, observationFee, readings, continuationAction]

theorem skipped_vectors (k : ℝ) (p : Bool) :
    (experimentVector k false p true false, experimentVector k false p true true) = ((1 : ℝ), 1) ∧
      (experimentVector k false p false false, experimentVector k false p false true) = ((0 : ℝ), 4) := by
  simp [skipped_vector, loss]

theorem fixed_vector (k : ℝ) (x : Bool) : experimentVector k true true true x = k + 1 := by
  rw [experimentVector_row]
  simp [observationFee, loss, continuationAction]

theorem risky_vector (k : ℝ) (x : Bool) : experimentVector k true false false x = k + (if x then 4 else 0) := by
  rw [experimentVector_row]
  simp [observationFee, loss, continuationAction]

theorem positive_vector (k : ℝ) (x : Bool) : experimentVector k true true false x = k + (if x then 7 / 4 else 1 / 4) := by
  rw [experimentVector_row]
  cases x <;> norm_num [observationFee, readings, continuationAction, BinaryPrediction.emission, loss,
    Distribution.mean, Distribution.bernoulli]

theorem negative_vector (k : ℝ) (x : Bool) : experimentVector k true false true x = k + (if x then 13 / 4 else 3 / 4) := by
  rw [experimentVector_row]
  cases x <;> norm_num [observationFee, readings, continuationAction, BinaryPrediction.emission, loss,
    Distribution.mean, Distribution.bernoulli]

theorem positive_vector_mean (k : ℝ) (b : Distribution Bool) :
    b.mean (experimentVector k true true false) = k + 1 / 4 + (3 / 2) * b.weight true := by
  have hb := b.sum_eq_one
  rw [Fintype.sum_bool] at hb
  simp only [Distribution.mean, Fintype.sum_bool, positive_vector, if_true, Bool.false_eq_true, if_false]
  rw [show b.weight false = 1 - b.weight true by linarith only [hb]]
  ring

theorem firstChoice_le_tree (k : ℝ) (d b : Distribution Bool) (a p n : Bool) :
    firstChoiceCost Noisy.kernel k d b a ≤ b.mean (experimentVector k a p n) := by
  rw [experimentVector_mean]
  exact (firstChoiceCost_isLeast Noisy.kernel k d b a).2 ⟨fun o => oneActionPolicy (continuationAction p n o), rfl⟩

private def bestChild (b : Distribution Bool) : Bool := if 1 ≤ 4 * b.weight true then true else false

private theorem bestChild_cost (b : Distribution Bool) : b.mean (fun x => loss x (bestChild b)) = decisionValue b := by
  rw [bestChild, decisionValue, mean_loss]
  by_cases h : 1 ≤ 4 * b.weight true
  · rw [if_pos h, min_eq_left h]
    rfl
  · rw [if_neg h, min_eq_right (le_of_not_ge h)]
    rfl

theorem some_tree_attains (k : ℝ) (d b : Distribution Bool) (a : Bool) :
    ∃ p n, b.mean (experimentVector k a p n) = firstChoiceCost Noisy.kernel k d b a := by
  let stem (o : Bool) := bestChild (posterior Noisy.kernel d b a o)
  have hs (o : Bool) : continuationAction (stem true) (stem false) o = stem o := by cases o <;> rfl
  have hc (k : Bool) : stateCost lateKernel loss 0 1 (oneActionPolicy k) = fun x => loss x k :=
    funext (oneActionPolicy_cost k)
  refine ⟨stem true, stem false, ?_⟩
  rw [experimentVector_mean, stageExpectedCost_eq Noisy.kernel (observationFee k) 1 b d, Distribution.mean_dirac]
  simp only [firstChoiceCost, actionCost, weightedContinuation, hc, hs, stem, bestChild_cost]

private theorem skip_le_loss (b : Distribution Bool) (a : Bool) :
    decisionValue b ≤ b.mean (fun x => loss x a) := by
  rw [mean_loss]
  cases a
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem best_signal_ge_skip_of_positive_ge {k : ℝ} (hk : 0 ≤ k) (d b : Distribution Bool)
    (h : decisionValue b ≤ b.mean (experimentVector k true true false)) :
    decisionValue b ≤ firstChoiceCost Noisy.kernel k d b true := by
  obtain ⟨p, n, hn⟩ := some_tree_attains k d b true
  rw [← hn]
  cases p <;> cases n
  · exact (skip_le_loss b false).trans (Discounted.mean_mono b fun x => by
      rw [risky_vector]; simp only [loss, Bool.false_eq_true, if_false]; linarith only [hk])
  · exact h.trans (Discounted.mean_mono b fun x => by
      rw [positive_vector, negative_vector]; cases x <;> norm_num)
  · exact h
  · exact (skip_le_loss b true).trans (Discounted.mean_mono b fun x => by
      rw [fixed_vector]; simp only [loss, if_true]; linarith only [hk])

theorem firstChoice_strict_iff {k : ℝ} (hk : 0 ≤ k) (d b : Distribution Bool) :
    firstChoiceCost Noisy.kernel k d b true < firstChoiceCost Noisy.kernel k d b false ↔
      k + 1 / 4 + (3 / 2) * b.weight true < min 1 (4 * b.weight true) := by
  have hs : firstChoiceCost Noisy.kernel k d b false = decisionValue b := skip_cost BinaryPrediction.emission k d b
  rw [hs, ← positive_vector_mean]
  constructor
  · intro hh
    exact lt_of_not_ge fun h => (not_le_of_gt hh) (best_signal_ge_skip_of_positive_ge hk d b h)
  · exact fun h => (firstChoice_le_tree k d b true true false).trans_lt h

/-- Math Workspace anchor: h-576d492f75063d30

With a fee of one eighth the actual optimum after a signal strictly improves on skipping precisely on this interval. -/
theorem strict_interval (d : Distribution Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let b := Distribution.bernoulli p hp hp'
    firstChoiceCost Noisy.kernel (1 / 8) d b true < firstChoiceCost Noisy.kernel (1 / 8) d b false ↔
      3 / 20 < p ∧ p < 5 / 12 := by
  dsimp only
  rw [firstChoice_strict_iff (by norm_num) d _, lt_min_iff]
  change (1 / 8 + 1 / 4 + (3 / 2) * p < 1 ∧ 1 / 8 + 1 / 4 + (3 / 2) * p < 4 * p) ↔ _
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

private theorem tie_if_positive_tree_ties {k : ℝ} (hk : 0 ≤ k) (d b : Distribution Bool)
    (h : b.mean (experimentVector k true true false) = decisionValue b) :
    firstChoiceCost Noisy.kernel k d b true = firstChoiceCost Noisy.kernel k d b false := by
  have hs : firstChoiceCost Noisy.kernel k d b false = decisionValue b := skip_cost BinaryPrediction.emission k d b
  rw [hs]
  exact le_antisymm ((firstChoice_le_tree k d b true true false).trans_eq h)
    (best_signal_ge_skip_of_positive_ge hk d b h.symm.le)

theorem endpoint_left_tie (d : Distribution Bool) :
    let b := Distribution.bernoulli (3 / 20) (by norm_num) (by norm_num)
    firstChoiceCost Noisy.kernel (1 / 8) d b true = firstChoiceCost Noisy.kernel (1 / 8) d b false := by
  apply tie_if_positive_tree_ties (by norm_num)
  rw [positive_vector_mean]
  norm_num [decisionValue, Distribution.bernoulli]

theorem endpoint_right_tie (d : Distribution Bool) :
    let b := Distribution.bernoulli (5 / 12) (by norm_num) (by norm_num)
    firstChoiceCost Noisy.kernel (1 / 8) d b true = firstChoiceCost Noisy.kernel (1 / 8) d b false := by
  apply tie_if_positive_tree_ties (by norm_num)
  rw [positive_vector_mean]
  norm_num [decisionValue, Distribution.bernoulli]

theorem noisy_observation_action (d : Distribution Bool) (o : Bool) :
    let b := posterior (observeOnly BinaryPrediction.emission) d oneThird PUnit.unit o
    b.mean (fun x => loss x o) = decisionValue b ∧ decisionValue b < b.mean (fun x => loss x (!o)) :=
  Noisy.posterior_action d o

theorem noisy_observation_gain (d : Distribution Bool) :
    decisionValue oneThird - (observationLaw (observeOnly BinaryPrediction.emission) oneThird PUnit.unit).mean
      (fun o => decisionValue (posterior (observeOnly BinaryPrediction.emission) d oneThird PUnit.unit o)) = 1 / 4 := by
  change decisionValue oneThird - (∑ o, weightedContinuation Noisy.kernel d decisionValue oneThird true o) = _
  rw [Noisy.continuation_cost]
  norm_num [decisionValue, oneThird, Distribution.bernoulli]

end FiniteExample

end

end MathLibrary.StochasticControl.PartialObservation.Alpha
