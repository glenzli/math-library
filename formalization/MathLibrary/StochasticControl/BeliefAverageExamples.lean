import MathLibrary.StochasticControl.BeliefStepLipschitz

/-! Exact contraction constants and the fixed-row finite filter examples. -/

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (distribution_eq_of_weights)
open StochasticProcesses (tvDistance)

noncomputable section

/-- Math Workspace anchor: h-32da21365a617335

The two original probability rows have the given rational entries. -/
def exampleAverageTransition (_ : Unit) (x : Bool) : Distribution Bool :=
  if x then Distribution.bernoulli (51 / 100) (by norm_num) (by norm_num)
  else Distribution.bernoulli (49 / 100) (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-32da21365a617335

The two observation rows have the original probabilities. -/
def exampleAverageObservation (_ : Unit) (y : Bool) : Distribution Bool :=
  if y then Distribution.bernoulli (3 / 5) (by norm_num) (by norm_num)
  else Distribution.bernoulli (2 / 5) (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-32da21365a617335

All transition probabilities lie between the stated exact endpoints. -/
theorem exampleAverageTransition_bounds (x y : Bool) :
    49 / 100 ≤ (exampleAverageTransition () x).weight y ∧
      (exampleAverageTransition () x).weight y ≤ 51 / 100 := by
  cases x <;> cases y <;> norm_num [exampleAverageTransition, Distribution.bernoulli]

/-- Math Workspace anchor: h-32da21365a617335

All observation probabilities attain or exceed the stated positive lower bound. -/
theorem exampleAverageObservation_bounds (y o : Bool) :
    2 / 5 ≤ (exampleAverageObservation () y).weight o := by
  cases y <;> cases o <;> norm_num [exampleAverageObservation, Distribution.bernoulli]

/-- Math Workspace anchor: h-32da21365a617335

The original transition and observation bounds are attained. -/
theorem exampleAverageProbabilityBounds_attained :
    (exampleAverageTransition () false).weight true = 49 / 100 ∧
      (exampleAverageTransition () false).weight false = 51 / 100 ∧
      (exampleAverageObservation () false).weight true = 2 / 5 := by
  norm_num [exampleAverageTransition, exampleAverageObservation, Distribution.bernoulli]

/-- Math Workspace anchor: h-32da21365a617335

The maximum total variation between transition rows is exactly one fiftieth. -/
theorem exampleAverageRowMixing_exact :
    (∀ x y : Bool, tvDistance (exampleAverageTransition () x).weight
      (exampleAverageTransition () y).weight ≤ 1 / 50) ∧
    tvDistance (exampleAverageTransition () false).weight
      (exampleAverageTransition () true).weight = 1 / 50 := by
  constructor
  · intro x y
    cases x <;> cases y <;> norm_num [tvDistance, Fintype.sum_bool, exampleAverageTransition, Distribution.bernoulli]
  · norm_num [tvDistance, Fintype.sum_bool, exampleAverageTransition, Distribution.bernoulli]

def exampleAverageContraction : ℝ :=
  (1 - (49 / 100 : ℝ) / (51 / 100)) + 2 * Real.log (1 / ((49 / 100 : ℝ) * (2 / 5))) * (1 / 50)

/-- Math Workspace anchor: h-32da21365a617335

The combined coefficient equals the exact rational-log expression. -/
theorem exampleAverageContraction_value :
    exampleAverageContraction = 2 / 51 + Real.log (250 / 49) / 25 := by
  unfold exampleAverageContraction
  norm_num
  ring

/-- Math Workspace anchor: h-32da21365a617335

The original diameter and same-observation factor yield a strict contraction certificate. -/
theorem exampleAverage_certificate_constants :
    1 - (49 / 100 : ℝ) / (51 / 100) = 2 / 51 ∧
      2 * Real.log (1 / ((49 / 100 : ℝ) * (2 / 5))) = 2 * Real.log (250 / 49) ∧
      exampleAverageContraction < 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [exampleAverageContraction_value]
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 250 / 49)
  linarith only [hh]

/-- Math Workspace anchor: h-65a777908052b910

The exact two-step bound is at most one hundredth using the smaller common-history prediction diameter. -/
theorem exampleAverage_two_step_bound {L : ℝ} (hL : L ≤ 1) :
    2 * (L / (1 - exampleAverageContraction)) * (2 * Real.log (51 / 49)) * (2 / 51) ≤ 1 / 100 ∧
      2 * Real.log (51 / 49) < 2 * Real.log (250 / 49) := by
  have hη : exampleAverageContraction < 1 := exampleAverage_certificate_constants.2.2
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 250 / 49)
  have hD := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 49)
  have hd₀ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 51 / 49)
  have hηbound : exampleAverageContraction ≤ 2 / 51 + ((250 / 49 : ℝ) - 1) / 25 := by
    rw [exampleAverageContraction_value]
    linarith only [hh]
  refine ⟨?_, mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)⟩
  have hpos : 0 < 1 - exampleAverageContraction := sub_pos.mpr hη
  have heq : 2 * (L / (1 - exampleAverageContraction)) * (2 * Real.log (51 / 49)) * (2 / 51) =
      (2 * L * (2 * Real.log (51 / 49)) * (2 / 51)) / (1 - exampleAverageContraction) := by
    field_simp [hpos.ne']
  rw [heq, div_le_iff₀ hpos]
  have hh₁ := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ 2 * Real.log (51 / 49))
  linarith only [hηbound, hD, hh₁]

universe u v w
variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Fintype O]

/-- Math Workspace anchor: h-bfaee9eabdddb8bc

The finite-state label indexes a precomputable posterior update using the common action row. -/
def lastObservationBelief (R : A → Distribution S) (G : A → S → Distribution O)
    (fallback : Distribution S) (a : A) (o : O) : Distribution S :=
  posterior (productObservationKernel (fun a _ => R a) G) fallback (R a) a o

/-- Math Workspace anchor: h-bfaee9eabdddb8bc

Every prior predicts exactly the action's common transition row. -/
theorem constantTransition_prediction (R : A → Distribution S) (G : A → S → Distribution O)
    (b : Distribution S) (a : A) :
    prediction (productObservationKernel (fun a _ => R a) G) b a = R a := by
  apply distribution_eq_of_weights
  intro y
  rw [productObservationKernel_prediction, Distribution.mean_const]

private theorem constantTransition_nextMass (R : A → Distribution S) (G : A → S → Distribution O)
    (b : Distribution S) (a : A) (y : S) (o : O) :
    nextMass (productObservationKernel (fun a _ => R a) G) b a y o =
      (R a).weight y * (G a y).weight o := by
  change b.mean (fun _ => (R a).weight y * (G a y).weight o) = _
  exact Distribution.mean_const _ _

/-- Math Workspace anchor: h-bfaee9eabdddb8bc

The actual next posterior depends only on the most recent action and observation. -/
theorem constantTransition_posterior_uses_only_last_pair (R : A → Distribution S) (G : A → S → Distribution O)
    (fallback b : Distribution S) (a : A) (o : O) :
    posterior (productObservationKernel (fun a _ => R a) G) fallback b a o =
      lastObservationBelief R G fallback a o := by
  let K := productObservationKernel (fun a _ => R a) G
  have hn (y : S) : nextMass K b a y o = nextMass K (R a) a y o :=
    (constantTransition_nextMass R G b a y o).trans (constantTransition_nextMass R G (R a) a y o).symm
  have hm : observationMass K b a o = observationMass K (R a) a o :=
    Finset.sum_congr rfl fun y _ => hn y
  change posterior K fallback b a o = posterior K fallback (R a) a o
  by_cases hp : 0 < observationMass K b a o
  · apply distribution_eq_of_weights
    intro y
    rw [posterior_weight_of_pos _ _ _ _ _ hp, posterior_weight_of_pos _ _ _ _ _ (hm ▸ hp), hn, hm]
  · have hz : observationMass K b a o = 0 :=
      le_antisymm (not_lt.mp hp) (observationMass_nonneg _ _ _ _)
    rw [posterior_of_zero _ _ _ _ _ hz, posterior_of_zero _ _ _ _ _ (hm ▸ hz)]

/-- Math Workspace anchor: h-bfaee9eabdddb8bc

The last pair determines the actual posterior after every nonempty record. -/
theorem constantTransition_replay_uses_only_last_pair (R : A → Distribution S) (G : A → S → Distribution O)
    (fallback b : Distribution S) (record : List (A × O)) (a : A) (o : O) :
    replayBeliefFilter (productObservationKernel (fun a _ => R a) G) fallback (record ++ [(a, o)]) b =
      lastObservationBelief R G fallback a o := by
  induction record generalizing b with
  | nil => exact constantTransition_posterior_uses_only_last_pair R G fallback b a o
  | cons step rest ih =>
    obtain ⟨a', o'⟩ := step
    exact ih (posterior (productObservationKernel (fun a _ => R a) G) fallback b a' o')

end

end MathLibrary.StochasticControl.PartialObservation
