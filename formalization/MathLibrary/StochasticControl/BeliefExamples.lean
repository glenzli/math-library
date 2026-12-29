import MathLibrary.StochasticControl.BeliefPolicyCost

/-! Exact finite observation examples and the zero-mass boundary of the posterior map. -/

open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.PartialObservation

open Filter
open AverageCost (distribution_eq_of_weights mix)

noncomputable section

variable {S A O : Type*} [Fintype S] [Fintype O]

def transitionThenObserve (P : S → A → Distribution S) (Q : S → Distribution O) : Kernel S A O :=
  fun x a =>
    { weight z := (P x a).weight z.1 * (Q z.1).weight z.2
      nonneg z := mul_nonneg ((P x a).nonneg z.1) ((Q z.1).nonneg z.2)
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, Distribution.sum_eq_one, mul_one] }

theorem prediction_transitionThenObserve (P : S → A → Distribution S) (Q : S → Distribution O)
    (b : Distribution S) (a : A) : prediction (transitionThenObserve P Q) b a = mix b fun x => P x a := by
  apply distribution_eq_of_weights
  intro y
  simp only [prediction, mix, Distribution.mean, stateRow, transitionThenObserve,
    ← Finset.mul_sum, Distribution.sum_eq_one, mul_one]

theorem nextMass_transitionThenObserve (P : S → A → Distribution S) (Q : S → Distribution O)
    (b : Distribution S) (a : A) (y : S) (o : O) :
    nextMass (transitionThenObserve P Q) b a y o =
      (prediction (transitionThenObserve P Q) b a).weight y * (Q y).weight o := by
  rw [prediction_transitionThenObserve]
  simp only [nextMass, transitionThenObserve, mix, Distribution.mean, Finset.sum_mul, mul_assoc]

def deterministicObservation (report : S → O) : Kernel S A O :=
  fun x _ => Distribution.dirac (x, report x)

open Classical in
theorem nextMass_deterministic (report : S → O) (b : Distribution S) (a : A) (y : S) (o : O) :
    nextMass (deterministicObservation report) b a y o = if o = report y then b.weight y else 0 := by
  classical
  rw [nextMass, Distribution.mean, Finset.sum_eq_single y]
  · simp [deterministicObservation, Distribution.dirac, mul_ite]
  · intro x _ hx
    simp [deterministicObservation, Distribution.dirac, Ne.symm hx]
  · simp

namespace BinaryPrediction

def prior : Distribution Bool := Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)

def transition (x : Bool) (_ : PUnit.{1}) : Distribution Bool :=
  if x then Distribution.bernoulli (3 / 5) (by norm_num) (by norm_num)
  else Distribution.bernoulli (1 / 5) (by norm_num) (by norm_num)

def emission (x : Bool) : Distribution Bool :=
  if x then Distribution.bernoulli (3 / 4) (by norm_num) (by norm_num)
  else Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)

def kernel : Kernel Bool PUnit.{1} Bool := transitionThenObserve transition emission

/-- Math Workspace anchor: h-506defd9eade411b

Predicting before seeing the observation gives hidden-state probabilities `(7/10, 3/10)`. -/
theorem predicted_weights (y : Bool) : (prediction kernel prior PUnit.unit).weight y =
    if y then 3 / 10 else 7 / 10 := by
  unfold kernel
  rw [prediction_transitionThenObserve]
  change prior.mean (fun x => (transition x PUnit.unit).weight y) = _
  rw [prior, Distribution.mean_bernoulli]
  cases y <;> norm_num [transition, Distribution.bernoulli]

theorem joint_weights (y o : Bool) : nextMass kernel prior PUnit.unit y o =
    if y then (if o then 9 / 40 else 3 / 40) else (if o then 7 / 40 else 21 / 40) := by
  have h := nextMass_transitionThenObserve transition emission prior PUnit.unit y o
  change nextMass kernel prior PUnit.unit y o =
    (prediction kernel prior PUnit.unit).weight y * (emission y).weight o at h
  rw [h, predicted_weights]
  cases y <;> cases o <;> norm_num [emission, Distribution.bernoulli]

theorem observation_weights (o : Bool) : observationMass kernel prior PUnit.unit o =
    if o then 2 / 5 else 3 / 5 := by
  rw [observationMass, Fintype.sum_bool, joint_weights, joint_weights]
  cases o <;> norm_num

theorem posterior_weights (fallback : Distribution Bool) (o : Bool) :
    (posterior kernel fallback prior PUnit.unit o).weight true = if o then 9 / 16 else 1 / 8 := by
  have h : 0 < observationMass kernel prior PUnit.unit o := by
    rw [observation_weights]
    cases o <;> norm_num
  rw [posterior_weight_of_pos kernel fallback prior PUnit.unit o h, observation_weights, joint_weights]
  cases o <;> norm_num

theorem weighted_posterior_prediction (fallback : Distribution Bool) :
    (∑ o, observationMass kernel prior PUnit.unit o *
      (posterior kernel fallback prior PUnit.unit o).weight true) = 3 / 10 ∧
      (2 / 5 : ℝ) * (9 / 16) + (3 / 5) * (1 / 8) = 3 / 10 := by
  rw [average_posterior kernel fallback prior PUnit.unit true, predicted_weights]
  norm_num

end BinaryPrediction

namespace ImpossibleObservation

def kernel : Kernel Bool PUnit.{1} Bool := deterministicObservation id

def prior : Distribution Bool := Distribution.dirac false

/-- Math Workspace anchor: h-59d2392786e6a815

The two observation fibers have mass vectors `(1, 0)` and `(0, 0)`. -/
theorem joint_weights (y o : Bool) : nextMass kernel prior PUnit.unit y o =
    if y = false ∧ o = false then 1 else 0 := by
  rw [kernel, nextMass_deterministic]
  cases y <;> cases o <;> norm_num [prior, Distribution.dirac]

theorem observation_weights : observationMass kernel prior PUnit.unit false = 1 ∧
    observationMass kernel prior PUnit.unit true = 0 := by
  simp only [observationMass, Fintype.sum_bool, joint_weights]
  norm_num

theorem supported_posterior (fallback : Distribution Bool) :
    posterior kernel fallback prior PUnit.unit false = prior := by
  apply distribution_eq_of_weights
  intro y
  have hp : 0 < observationMass kernel prior PUnit.unit false := observation_weights.1 ▸ zero_lt_one
  rw [posterior_weight_of_pos kernel fallback prior PUnit.unit false hp y, observation_weights.1, div_one,
    joint_weights]
  cases y <;> norm_num [prior, Distribution.dirac]

theorem impossible_history (π : Rule PUnit.{1} Bool) :
    historyMass kernel prior π 1 ((PUnit.unit, true), PUnit.unit) = 0 := by
  rw [history_step_mass kernel prior prior π 0, historyBelief_initial, observation_weights.2, mul_zero]

theorem actionCost_eq (c : Bool → PUnit.{1} → ℝ) (γ : ℝ) (fallback : Distribution Bool)
    (V : Distribution Bool → ℝ) : actionCost kernel c γ fallback V prior PUnit.unit =
    c false PUnit.unit + γ * V prior := by
  change (Distribution.dirac false).mean (fun x => c x PUnit.unit) + γ *
    (∑ o, weightedContinuation kernel fallback V prior PUnit.unit o) = _
  simp [Distribution.mean_dirac, weightedContinuation, observation_weights, supported_posterior]

/-- Math Workspace anchor: h-59d2392786e6a815

Changing only the rule below the impossible public observation leaves every complete trace mass unchanged. -/
theorem trace_law_unchanged {n : ℕ} (μ : Distribution PUnit.{1}) (p q : PUnit.{1} → Bool → Policy PUnit.{1} Bool n)
    (he : p PUnit.unit false = q PUnit.unit false) :
    traceLaw kernel (.step μ p) prior = traceLaw kernel (.step μ q) prior := by
  apply distribution_eq_of_weights
  rintro ⟨x, ⟨⟨a, y, o⟩, rest⟩⟩
  cases a
  cases x <;> cases y <;> cases o <;>
    simp [traceLaw, traceMass, prior, kernel, deterministicObservation, Distribution.dirac, he]

theorem expected_cost_unchanged {n : ℕ} (μ : Distribution PUnit.{1}) (p q : PUnit.{1} → Bool → Policy PUnit.{1} Bool n)
    (he : p PUnit.unit false = q PUnit.unit false) (c : Bool → PUnit.{1} → ℝ) (terminal : Bool → ℝ) (γ : ℝ) :
    expectedCost kernel c terminal γ prior (.step μ p) = expectedCost kernel c terminal γ prior (.step μ q) := by
  rw [expectedCost_step kernel c terminal γ prior prior μ p, expectedCost_step kernel c terminal γ prior prior μ q]
  apply congrArg μ.mean
  funext a
  cases a
  simp [weightedContinuation, observation_weights, he]

end ImpossibleObservation

namespace DiscontinuousPosterior

/-- States one, two, and three are `none`, `some false`, and `some true`. -/
abbrev State := Option Bool

def report (x : State) : Bool := x.isSome

def kernel : Kernel State PUnit.{1} Bool := deterministicObservation report

theorem plus_mass (b : Distribution State) : observationMass kernel b PUnit.unit true =
    b.weight (some false) + b.weight (some true) := by
  rw [observationMass, Fintype.sum_option, Fintype.sum_bool]
  simp [kernel, nextMass_deterministic, report, add_comm]

theorem plus_posterior (fallback b : Distribution State) (h : 0 < b.weight (some false) + b.weight (some true)) :
    (posterior kernel fallback b PUnit.unit true).weight none = 0 ∧
      (posterior kernel fallback b PUnit.unit true).weight (some false) =
        b.weight (some false) / (b.weight (some false) + b.weight (some true)) ∧
      (posterior kernel fallback b PUnit.unit true).weight (some true) =
        b.weight (some true) / (b.weight (some false) + b.weight (some true)) := by
  have hp : 0 < observationMass kernel b PUnit.unit true := (plus_mass b).symm ▸ h
  simp only [posterior_weight_of_pos kernel fallback b PUnit.unit true hp, plus_mass]
  simp [kernel, nextMass_deterministic, report]

def approach (j : Bool) (t : ℝ) : Distribution State :=
  if ht : 0 ≤ t ∧ t ≤ 1 then
    mix (Distribution.bernoulli t ht.1 ht.2) fun b =>
      if b then Distribution.dirac (some j) else Distribution.dirac none
  else Distribution.dirac none

theorem approach_weight (j : Bool) (t : ℝ) (h : 0 ≤ t ∧ t ≤ 1) (x : State) :
    (approach j t).weight x = (1 - t) * (Distribution.dirac none : Distribution State).weight x +
      t * (Distribution.dirac (some j)).weight x := by
  rw [approach, dif_pos h]
  change (Distribution.bernoulli t h.1 h.2).mean
    (fun b => (if b then Distribution.dirac (some j) else Distribution.dirac none).weight x) = _
  rw [Distribution.mean_bernoulli]
  rfl

theorem approach_plus_mass (j : Bool) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    observationMass kernel (approach j t) PUnit.unit true = t := by
  rw [plus_mass, approach_weight j t h, approach_weight j t h]
  cases j <;> simp [Distribution.dirac]

theorem approach_posterior (fallback : Distribution State) (j : Bool) {t : ℝ} (hp : 0 < t) (ht : t ≤ 1) :
    posterior kernel fallback (approach j t) PUnit.unit true = Distribution.dirac (some j) := by
  have hobs := approach_plus_mass j ⟨hp.le, ht⟩
  apply distribution_eq_of_weights
  intro y
  rw [posterior_weight_of_pos kernel fallback (approach j t) PUnit.unit true (hobs.symm ▸ hp), hobs,
    kernel, nextMass_deterministic]
  cases y with
  | none => simp [report, Distribution.dirac]
  | some y =>
      simp only [report, Option.isSome_some, if_true, approach_weight j t ⟨hp.le, ht⟩]
      rw [show (Distribution.dirac none : Distribution State).weight (some y) = 0 by simp [Distribution.dirac],
        mul_zero, zero_add, mul_div_cancel_left₀ _ hp.ne']

theorem approach_tendsto (j : Bool) :
    Tendsto (approach j) (𝓝[>] (0 : ℝ)) (𝓝 (Distribution.dirac none)) := by
  apply tendsto_belief_iff_coordinates.2
  intro y
  let z : ℝ := (Distribution.dirac none : Distribution State).weight y
  let w : ℝ := (Distribution.dirac (some j)).weight y
  have hc : Continuous fun t : ℝ => (1 - t) * z + t * w :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  have h0 : Tendsto (fun t : ℝ => (1 - t) * z + t * w) (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using (hc.continuousAt (x := 0)).tendsto
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact (approach_weight j t ⟨ht.1.le, ht.2⟩ y).symm

/-- Math Workspace anchor: h-2ab15c64d70d28d4

The two one-sided approaches have different point-mass limits for the positive observation. -/
theorem no_continuous_extension (fallback : Distribution State) (F : Distribution State → Distribution State)
    (agrees : ∀ b, 0 < observationMass kernel b PUnit.unit true → F b = posterior kernel fallback b PUnit.unit true) :
    ¬ ContinuousAt F (Distribution.dirac none) := by
  intro h
  letI : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have he (j : Bool) : F (Distribution.dirac none) = Distribution.dirac (some j) := by
    refine tendsto_nhds_unique (h.tendsto.comp (approach_tendsto j)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hp : 0 < observationMass kernel (approach j t) PUnit.unit true := by
      rw [approach_plus_mass j ⟨ht.1.le, ht.2⟩]
      exact ht.1
    exact (agrees _ hp |>.trans (approach_posterior fallback j ht.1 ht.2)).symm
  have hx := congrArg (fun b : Distribution State => b.weight (some false)) ((he false).symm.trans (he true))
  norm_num [Distribution.dirac] at hx

theorem no_continuous_posterior (fallback : Distribution State) :
    ¬ ContinuousAt (fun b => posterior kernel fallback b PUnit.unit true) (Distribution.dirac none) :=
  no_continuous_extension fallback _ fun _ _ => rfl

/-- Math Workspace anchor: h-2ab15c64d70d28d4

Multiplication by the observation mass gives a continuous extension with boundary value zero. -/
theorem weighted_plus_continuous (fallback : Distribution State) (V : Distribution State → ℝ) (hV : Continuous V) :
    Continuous (fun b => weightedContinuation kernel fallback V b PUnit.unit true) ∧
      weightedContinuation kernel fallback V (Distribution.dirac none) PUnit.unit true = 0 := by
  refine ⟨weightedContinuation_continuous kernel fallback V hV PUnit.unit true, ?_⟩
  apply weightedContinuation_of_zero
  simp [plus_mass, Distribution.dirac]

end DiscontinuousPosterior

end

end MathLibrary.StochasticControl.PartialObservation
