import MathLibrary.StochasticControl.BeliefCoarsening
import MathLibrary.StochasticControl.BeliefExamples

/-! Two-state finite experiments, exact observation values, and strict information comparison. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation.ObservationValue

open AverageCost (distribution_eq_of_weights)

noncomputable section

theorem finiteMin_bool (f : Bool → ℝ) : finiteMin f = min (f true) (f false) := by
  refine le_antisymm (le_min (finiteMin_le f true) (finiteMin_le f false)) (le_finiteMin f ?_)
  intro a
  cases a
  · exact min_le_right _ _
  · exact min_le_left _ _

def loss (x a : Bool) : ℝ := if a then 1 else if x then 4 else 0

def decisionValue (b : Distribution Bool) : ℝ := min 1 (4 * b.weight true)

theorem mean_loss (b : Distribution Bool) (a : Bool) :
    b.mean (fun x => loss x a) = if a then 1 else 4 * b.weight true := by
  cases a
  · simp [Distribution.mean, loss, mul_comm]
  · exact b.mean_const 1

private theorem decisionValue_le_mean (b : Distribution Bool) (a : Bool) :
    decisionValue b ≤ b.mean (fun x => loss x a) := by
  rw [mean_loss]
  cases a
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem common_decision_gives_no_gain {O : Type*} [Fintype O] (K : Kernel Bool Bool O)
    (d b : Distribution Bool) (a k : Bool)
    (hk : ∀ o, 0 < observationMass K b a o → decisionValue (posterior K d b a o) =
      (posterior K d b a o).mean (fun x => loss x k)) :
    (∑ o, weightedContinuation K d decisionValue b a o) = decisionValue (prediction K b a) := by
  have he : (∑ o, weightedContinuation K d decisionValue b a o) =
      (prediction K b a).mean (fun x => loss x k) := by
    rw [← mean_over_posteriors K d b a]
    apply Finset.sum_congr rfl
    intro o _
    rw [weightedContinuation]
    rcases (observationMass_nonneg K b a o).eq_or_lt with hn | hp
    · simp only [← hn, zero_mul]
    · rw [hk o hp]
  have hl (j : Bool) : (prediction K b a).mean (fun x => loss x k) ≤
      (prediction K b a).mean (fun x => loss x j) := by
    rw [← he, ← mean_over_posteriors K d b a (fun x => loss x j)]
    exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (decisionValue_le_mean _ j)
      (observationMass_nonneg K b a o)
  refine he.trans (le_antisymm ?_ (decisionValue_le_mean _ k))
  simpa only [mean_loss, if_true, Bool.false_eq_true, if_false] using (le_min (hl true) (hl false))

theorem oneStepValue {O : Type*} [Fintype O] (K : Kernel Bool Bool O) (d b : Distribution Bool) :
    beliefValue K loss 0 1 d 1 b = decisionValue b := by
  change finiteMin (actionCost K loss 1 d (fun q => q.mean (fun _ => 0)) b) = _
  simp [finiteMin_bool, actionCost, weightedContinuation, mean_loss, decisionValue]

def lateKernel : Kernel Bool Bool PUnit.{1} := deterministicObservation fun _ => PUnit.unit

theorem decisionValue_isLeast (b : Distribution Bool) :
    IsLeast (Set.range fun p : Policy Bool PUnit.{1} 1 => b.mean (stateCost lateKernel loss 0 1 p))
      (decisionValue b) := by
  simpa only [expectedCost, oneStepValue] using
    beliefValue_isLeast lateKernel loss 0 1 b (by norm_num) 1 b

def observationFee (k : ℝ) (_ : Bool) (a : Bool) : ℝ := if a then k else 0

def firstChoiceCost {O : Type*} [Fintype O] (K : Kernel Bool Bool O) (k : ℝ) (d b : Distribution Bool)
    (a : Bool) : ℝ := actionCost K (observationFee k) 1 d decisionValue b a

def twoStepValue {O : Type*} [Fintype O] (K : Kernel Bool Bool O) (k : ℝ) (d b : Distribution Bool) : ℝ :=
  finiteMin (firstChoiceCost K k d b)

theorem firstChoiceCost_isLeast {O : Type*} [Fintype O] (K : Kernel Bool Bool O) (k : ℝ) (d b : Distribution Bool)
    (a : Bool) :
    IsLeast (Set.range fun p : O → Policy Bool PUnit.{1} 1 =>
      stageExpectedCost K (observationFee k) 1 b (Distribution.dirac a) (fun _ o => stateCost lateKernel loss 0 1 (p o)))
      (firstChoiceCost K k d b a) :=
  stageActionValue_isLeast K (observationFee k) 1 d (stateCost lateKernel loss 0 1)
    decisionValue decisionValue_isLeast (by norm_num) b a

theorem twoStepValue_isLeast {O : Type*} [Fintype O] (K : Kernel Bool Bool O) (k : ℝ) (d b : Distribution Bool) :
    IsLeast (Set.range fun p : Distribution Bool × (Bool → O → Policy Bool PUnit.{1} 1) =>
      stageExpectedCost K (observationFee k) 1 b p.1 (fun a o => stateCost lateKernel loss 0 1 (p.2 a o)))
      (twoStepValue K k d b) :=
  stageValue_isLeast K (observationFee k) 1 d (stateCost lateKernel loss 0 1)
    decisionValue decisionValue_isLeast (by norm_num) b

def observationExperiment {O : Type*} [Fintype O] (Q : Bool → Bool → Distribution O) : Kernel Bool Bool O :=
  fun x a => transitionThenObserve (fun y (_ : Bool) => Distribution.dirac y) (fun y => Q y a) x a

private theorem mean_point_masses (b : Distribution Bool) (y : Bool) :
    b.mean (fun x => (Distribution.dirac x).weight y) = b.weight y := by
  cases y <;> simp [Distribution.mean, Distribution.dirac]

theorem observationExperiment_joint {O : Type*} [Fintype O] (Q : Bool → Bool → Distribution O)
    (b : Distribution Bool) (a y : Bool) (o : O) :
    nextMass (observationExperiment Q) b a y o = b.weight y * (Q y a).weight o := by
  change nextMass (transitionThenObserve (fun x (_ : Bool) => Distribution.dirac x) (fun y => Q y a)) b a y o = _
  rw [nextMass_transitionThenObserve, prediction_transitionThenObserve]
  change (b.mean fun x => (Distribution.dirac x).weight y) * (Q y a).weight o = _
  rw [mean_point_masses]

def readings (report : Bool → Distribution Bool) (x a : Bool) : Distribution Bool :=
  if a then report x else Distribution.dirac false

def experiment (report : Bool → Distribution Bool) : Kernel Bool Bool Bool :=
  observationExperiment (readings report)

theorem skip_joint (report : Bool → Distribution Bool) (b : Distribution Bool) (y o : Bool) :
    nextMass (experiment report) b false y o = if o then 0 else b.weight y := by
  rw [experiment, observationExperiment_joint]
  cases o <;> simp [readings, Distribution.dirac]

theorem skip_mass (report : Bool → Distribution Bool) (b : Distribution Bool) (o : Bool) :
    observationMass (experiment report) b false o = if o then 0 else 1 := by
  cases o
  · simpa [observationMass, skip_joint] using b.sum_eq_one
  · simp [observationMass, skip_joint]

theorem skip_posterior (report : Bool → Distribution Bool) (d b : Distribution Bool) :
    posterior (experiment report) d b false false = b := by
  apply distribution_eq_of_weights
  intro y
  have hp : 0 < observationMass (experiment report) b false false := by simp [skip_mass]
  rw [posterior_weight_of_pos _ _ _ _ _ hp]
  simp [skip_mass, skip_joint]

theorem skip_cost (report : Bool → Distribution Bool) (k : ℝ) (d b : Distribution Bool) :
    firstChoiceCost (experiment report) k d b false = decisionValue b := by
  simp [firstChoiceCost, actionCost, observationFee, weightedContinuation, skip_mass, skip_posterior]

def oneThird : Distribution Bool := Distribution.bernoulli (1 / 3) (by norm_num) (by norm_num)

namespace Noisy

def kernel : Kernel Bool Bool Bool := experiment BinaryPrediction.emission

/-- Math Workspace anchor: h-4950637f0ce19a34

The positive and negative signal masses follow from the original two-by-two joint table. -/
theorem joint_weights (x o : Bool) : nextMass kernel oneThird true x o =
    if x then (if o then 1 / 4 else 1 / 12) else (if o then 1 / 6 else 1 / 2) := by
  rw [kernel, experiment, observationExperiment_joint]
  cases x <;> cases o <;> norm_num [readings, oneThird, BinaryPrediction.emission, Distribution.bernoulli]

theorem observation_weights (o : Bool) : observationMass kernel oneThird true o =
    if o then 5 / 12 else 7 / 12 := by
  cases o <;> norm_num [observationMass, joint_weights]

theorem posterior_weight (d : Distribution Bool) (o : Bool) :
    (posterior kernel d oneThird true o).weight true = if o then 3 / 5 else 1 / 7 := by
  have hp : 0 < observationMass kernel oneThird true o := by
    rw [observation_weights]
    cases o <;> norm_num
  rw [posterior_weight_of_pos _ _ _ _ _ hp, observation_weights, joint_weights]
  cases o <;> norm_num

theorem posterior_action (d : Distribution Bool) (o : Bool) :
    let b := posterior kernel d oneThird true o
    b.mean (fun x => loss x o) = decisionValue b ∧
      decisionValue b < b.mean (fun x => loss x (!o)) := by
  dsimp only
  rw [decisionValue, mean_loss, mean_loss, posterior_weight]
  cases o <;> norm_num

theorem continuation_cost (d : Distribution Bool) :
    ∑ o, weightedContinuation kernel d decisionValue oneThird true o = 3 / 4 := by
  simp only [Fintype.sum_bool, weightedContinuation, observation_weights, decisionValue, posterior_weight]
  norm_num

theorem choice_costs (k : ℝ) (d : Distribution Bool) :
    firstChoiceCost kernel k d oneThird false = 1 ∧ firstChoiceCost kernel k d oneThird true = k + 3 / 4 := by
  constructor
  · rw [kernel, skip_cost]
    norm_num [decisionValue, oneThird, Distribution.bernoulli]
  · unfold firstChoiceCost actionCost
    rw [continuation_cost]
    simp [observationFee]

theorem fee_threshold (k : ℝ) (d : Distribution Bool) :
    (firstChoiceCost kernel k d oneThird true < firstChoiceCost kernel k d oneThird false ↔ k < 1 / 4) ∧
      (firstChoiceCost kernel k d oneThird true = firstChoiceCost kernel k d oneThird false ↔ k = 1 / 4) := by
  rw [(choice_costs k d).1, (choice_costs k d).2]
  constructor <;> constructor <;> intro h <;> linarith only [h]

theorem optimal_cost (k : ℝ) (d : Distribution Bool) : twoStepValue kernel k d oneThird = min (k + 3 / 4) 1 := by
  rw [twoStepValue, finiteMin_bool, (choice_costs k d).1, (choice_costs k d).2]

end Noisy

namespace Exact

def kernel : Kernel Bool Bool Bool := experiment Distribution.dirac

theorem joint_weights (b : Distribution Bool) (y o : Bool) : nextMass kernel b true y o =
    if o = y then b.weight y else 0 := by
  rw [kernel, experiment, observationExperiment_joint]
  simp [readings, Distribution.dirac, mul_ite]

theorem observation_weight (b : Distribution Bool) (o : Bool) : observationMass kernel b true o = b.weight o := by
  cases o <;> simp [observationMass, joint_weights]

theorem posterior_dirac (d b : Distribution Bool) (o : Bool) (h : 0 < b.weight o) :
    posterior kernel d b true o = Distribution.dirac o := by
  apply distribution_eq_of_weights
  intro y
  have hp : 0 < observationMass kernel b true o := observation_weight b o ▸ h
  rw [posterior_weight_of_pos _ _ _ _ _ hp, observation_weight, joint_weights]
  by_cases ho : o = y
  · subst y
    simp [Distribution.dirac, h.ne']
  · simp [ho, Ne.symm ho, Distribution.dirac]

theorem weighted_value (d b : Distribution Bool) (o : Bool) : weightedContinuation kernel d decisionValue b true o =
    if o then b.weight true else 0 := by
  rcases (b.nonneg o).eq_or_lt with hz | hp
  · rw [weightedContinuation_of_zero _ _ _ _ _ _ ((observation_weight b o).trans hz.symm)]
    cases o <;> simp [← hz]
  · rw [weightedContinuation, posterior_dirac d b o hp, observation_weight]
    cases o <;> norm_num [decisionValue, Distribution.dirac]

theorem choice_costs (k : ℝ) (d b : Distribution Bool) :
    firstChoiceCost kernel k d b false = decisionValue b ∧ firstChoiceCost kernel k d b true = k + b.weight true := by
  constructor
  · exact skip_cost Distribution.dirac k d b
  · simp [firstChoiceCost, actionCost, observationFee, weighted_value]

/-- Math Workspace anchor: h-4c9884a7601455d8

The value of a free exact signal equals the improvement in the actual optimal one-step cost. -/
def saving (p : ℝ) : ℝ := min 1 (4 * p) - p

theorem saving_at_prior (d : Distribution Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    firstChoiceCost kernel 0 d (Distribution.bernoulli p hp hp') false -
      firstChoiceCost kernel 0 d (Distribution.bernoulli p hp hp') true = saving p := by
  rw [(choice_costs 0 d _).1, (choice_costs 0 d _).2]
  simp [saving, decisionValue, Distribution.bernoulli]

theorem saving_of_le {p : ℝ} (hp : p ≤ 1 / 4) : saving p = 3 * p := by
  rw [saving, min_eq_right (by linarith only [hp])]
  ring

theorem saving_of_ge {p : ℝ} (hp : 1 / 4 ≤ p) : saving p = 1 - p := by
  rw [saving, min_eq_left (by linarith only [hp])]

theorem saving_increasing {p q : ℝ} (h : p < q) (hq : q ≤ 1 / 4) : saving p < saving q := by
  rw [saving_of_le (h.le.trans hq), saving_of_le hq]
  linarith only [h]

theorem saving_decreasing {p q : ℝ} (h : p < q) (hp : 1 / 4 ≤ p) : saving q < saving p := by
  rw [saving_of_ge hp, saving_of_ge (hp.trans h.le)]
  linarith only [h]

theorem maximum_saving (p : ℝ) : saving p ≤ 3 / 4 ∧ (saving p = 3 / 4 ↔ p = 1 / 4) := by
  rcases le_total p (1 / 4) with h | h
  · rw [saving_of_le h]
    exact ⟨by linarith only [h], ⟨fun e => by linarith only [e], fun e => by linarith only [e]⟩⟩
  · rw [saving_of_ge h]
    exact ⟨by linarith only [h], ⟨fun e => by linarith only [e], fun e => by linarith only [e]⟩⟩

theorem unobserved_actions_tie_iff (b : Distribution Bool) :
    b.mean (fun x => loss x true) = b.mean (fun x => loss x false) ↔ b.weight true = 1 / 4 := by
  rw [mean_loss, mean_loss]
  change (1 : ℝ) = 4 * b.weight true ↔ _
  exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

theorem fee_threshold (k : ℝ) (d : Distribution Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    firstChoiceCost kernel k d (Distribution.bernoulli p hp hp') true <
      firstChoiceCost kernel k d (Distribution.bernoulli p hp hp') false ↔ k < saving p := by
  rw [(choice_costs k d _).1, (choice_costs k d _).2]
  change k + p < min 1 (4 * p) ↔ k < min 1 (4 * p) - p
  exact lt_sub_iff_add_lt.symm

end Exact

namespace StrictCoarsening

def forget (_ : Bool) : PUnit.{1} := PUnit.unit

def kernel : Kernel Bool Bool PUnit.{1} := coarseKernel Exact.kernel forget

theorem erased_joint (b : Distribution Bool) (a y : Bool) : nextMass kernel b a y PUnit.unit = b.weight y := by
  rw [nextMass, ← mean_point_masses b y]
  apply congrArg b.mean
  funext x
  rw [kernel, coarseKernel_weight]
  simp only [forget]
  change (∑ o, (Distribution.dirac x).weight y * (readings Distribution.dirac y a).weight o) = _
  simp only [← Finset.mul_sum, Distribution.sum_eq_one, mul_one]

theorem erased_mass (b : Distribution Bool) (a : Bool) : observationMass kernel b a PUnit.unit = 1 := by
  simpa [observationMass, erased_joint] using b.sum_eq_one

theorem erased_posterior (d b : Distribution Bool) (a : Bool) : posterior kernel d b a PUnit.unit = b := by
  apply distribution_eq_of_weights
  intro y
  have hp : 0 < observationMass kernel b a PUnit.unit := erased_mass b a ▸ zero_lt_one
  rw [posterior_weight_of_pos _ _ _ _ _ hp, erased_mass, erased_joint, div_one]

theorem erased_choice_cost (d b : Distribution Bool) (a : Bool) :
    firstChoiceCost kernel 0 d b a = decisionValue b := by
  have h : (fun x => observationFee 0 x a) = (fun _ : Bool => 0) := by
    funext x
    cases a <;> simp [observationFee]
  simp [firstChoiceCost, actionCost, weightedContinuation, erased_mass, erased_posterior, h]

/-- Math Workspace anchor: h-f690a8067231cee6

For the very same two-stage experiment, a constant coarsening raises the minimum from `1/3` to `1`. -/
theorem strict_values (d : Distribution Bool) :
    twoStepValue Exact.kernel 0 d oneThird = 1 / 3 ∧
      twoStepValue kernel 0 d oneThird = 1 ∧
      twoStepValue Exact.kernel 0 d oneThird < twoStepValue kernel 0 d oneThird := by
  have hf : twoStepValue Exact.kernel 0 d oneThird = 1 / 3 := by
    rw [twoStepValue, finiteMin_bool, (Exact.choice_costs 0 d oneThird).1, (Exact.choice_costs 0 d oneThird).2]
    norm_num [decisionValue, oneThird, Distribution.bernoulli]
  have hc : twoStepValue kernel 0 d oneThird = 1 := by
    rw [twoStepValue, finiteMin_bool, erased_choice_cost, erased_choice_cost]
    norm_num [decisionValue, oneThird, Distribution.bernoulli]
  exact ⟨hf, hc, by rw [hf, hc]; norm_num⟩

end StrictCoarsening

end

end MathLibrary.StochasticControl.PartialObservation.ObservationValue
