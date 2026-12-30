import MathLibrary.StochasticControl.EntropyRegularizedOccupation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A one-state model with two actions and a positive reference law. -/

open Filter
open scoped Topology
open MathLibrary.StochasticControl.AverageCost (distribution_eq_of_weights)

namespace MathLibrary.StochasticControl.Discounted.EntropyRegularized.OneState

noncomputable section

/-- Both actions return to the only state. Action `true` has the additional cost `d`. -/
def model (d : ℝ) : Stage Unit where
  Action _ := Bool
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition _ _ := Distribution.dirac ()
  cost _ a := if a then d else 0

/-- The reference law gives the free action probability `q`. -/
def reference (q : ℝ) (hq : 0 < q) (hq' : q < 1) : PositiveLaw Bool where
  toDistribution := Distribution.bernoulli (1 - q) (sub_nonneg.mpr hq'.le) (by linarith)
  pos a := by
    cases a
    · change 0 < 1 - (1 - q)
      linarith
    · exact sub_pos.mpr hq'

theorem reference_low (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (reference q hq hq').weight false = q := by
  change 1 - (1 - q) = q
  ring

theorem reference_high (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (reference q hq hq').weight true = 1 - q := rfl

def baseline (d q : ℝ) (hq : 0 < q) (hq' : q < 1) : Baseline (model d) :=
  fun _ => reference q hq hq'

def partitionZ (q d τ : ℝ) : ℝ := q + (1 - q) * Real.exp (-d / τ)

theorem partitionZ_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d τ : ℝ) :
    0 < partitionZ q d τ :=
  add_pos_of_pos_of_nonneg hq (mul_nonneg (sub_nonneg.mpr hq'.le) (Real.exp_pos _).le)

private theorem action_value_at_unit (d β : ℝ) (v : Unit → ℝ) (a : Bool) :
    action_value (model d) β v () a = (if a then d else 0) + β * v () := by
  rw [action_value_eq]
  change (if a then d else 0) + β * (Distribution.dirac ()).mean v = _
  rw [Distribution.mean_dirac]

theorem partition_factors {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d β τ : ℝ) (v : Unit → ℝ) :
    partition (reference q hq hq') τ (action_value (model d) β v ()) =
      Real.exp (-(β * v ()) / τ) * partitionZ q d τ := by
  rw [partition, Fintype.sum_bool]
  simp only [reference_low, reference_high, action_value_at_unit, Bool.false_eq_true, if_false,
    if_true, zero_add, partitionZ]
  rw [show -(d + β * v ()) / τ = -d / τ + -(β * v ()) / τ by ring, Real.exp_add]
  ring

theorem softBellman_scalar {q τ : ℝ} (hq : 0 < q) (hq' : q < 1) (hτ : 0 < τ)
    (d β : ℝ) (v : Unit → ℝ) :
    softBellman (model d) (baseline d q hq hq') β τ v () =
      β * v () - τ * Real.log (partitionZ q d τ) := by
  change -τ * Real.log (partition (reference q hq hq') τ (action_value (model d) β v ())) = _
  rw [partition_factors hq hq', Real.log_mul (Real.exp_pos _).ne' (partitionZ_pos hq hq' d τ).ne',
    Real.log_exp]
  field_simp
  ring

def value (q d β τ : ℝ) : ℝ := -τ / (1 - β) * Real.log (partitionZ q d τ)

theorem value_fixed {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ' : β < 1) (hτ : 0 < τ) (d : ℝ) :
    softBellman (model d) (baseline d q hq hq') β τ (fun _ => value q d β τ) =
      fun _ => value q d β τ := by
  funext x
  cases x
  rw [softBellman_scalar hq hq' hτ]
  unfold value
  have hn : 1 - β ≠ 0 := sub_ne_zero.mpr hβ'.ne'
  field_simp
  ring

theorem softRule_probabilities {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d β τ : ℝ) (v : Unit → ℝ) :
    (softRule (model d) (baseline d q hq hq') β τ v ()).weight false = q / partitionZ q d τ ∧
      (softRule (model d) (baseline d q hq hq') β τ v ()).weight true =
        (1 - q) * Real.exp (-d / τ) / partitionZ q d τ := by
  have hex : Real.exp (-(β * v ()) / τ) ≠ 0 := (Real.exp_pos _).ne'
  have hz : partitionZ q d τ ≠ 0 := (partitionZ_pos hq hq' d τ).ne'
  constructor
  · change (gibbs (reference q hq hq') τ (action_value (model d) β v ())).weight false = _
    rw [gibbs_weight, reference_low, partition_factors hq hq', action_value_at_unit]
    simp only [Bool.false_eq_true, if_false, zero_add]
    field_simp
  · change (gibbs (reference q hq hq') τ (action_value (model d) β v ())).weight true = _
    rw [gibbs_weight, reference_high, partition_factors hq hq', action_value_at_unit]
    simp only [if_true]
    rw [show -(d + β * v ()) / τ = -d / τ + -(β * v ()) / τ by ring, Real.exp_add]
    field_simp

theorem value_positive {q β τ d : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ' : β < 1)
    (hτ : 0 < τ) (hd : 0 < d) : 0 < value q d β τ := by
  have he : Real.exp (-d / τ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hτ)
  have hZ : partitionZ q d τ < 1 := by
    unfold partitionZ
    linarith only [mul_lt_mul_of_pos_left he (sub_pos.mpr hq')]
  unfold value
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) (sub_pos.mpr hβ'))
    (Real.log_neg (partitionZ_pos hq hq' d τ) hZ)

theorem hardBellman_zero {d : ℝ} (hd : 0 ≤ d) (β : ℝ) :
    bellman (model d) β 0 = 0 := by
  funext x
  cases x
  apply le_antisymm
  · have h := bellman_le (model d) β 0 () false
    rw [action_value_at_unit] at h
    simpa using h
  · obtain ⟨a, ha⟩ := exists_minimizing_action (model d) β 0 ()
    rw [← ha, action_value_at_unit]
    cases a <;> simp [hd]

theorem exp_cost_tendsto_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun τ : ℝ => Real.exp (-d / τ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun τ : ℝ => d * τ⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_id.const_mul_atTop hd).comp tendsto_inv_nhdsGT_zero
  have hn := tendsto_neg_atTop_atBot.comp h
  simpa only [Function.comp_def, div_eq_mul_inv, neg_mul] using Real.tendsto_exp_atBot.comp hn

theorem dirac_free_relativeEntropy {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    relativeEntropy (Distribution.dirac false) (reference q hq hq') = Real.log (1 / q) := by
  classical
  rw [relativeEntropy, Fintype.sum_bool]
  simp [Distribution.dirac, reference_low]

theorem entropy_when_always_free {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (p : Distribution Bool) (hp : p.weight true = 0) :
    relativeEntropy p (reference q hq hq') = Real.log (1 / q) := by
  classical
  have hlow : p.weight false = 1 := by simpa [Fintype.sum_bool, hp] using p.sum_eq_one
  have he : p = Distribution.dirac false :=
    distribution_eq_of_weights fun a => by cases a <;> simp [Distribution.dirac, hp, hlow]
  rw [he, dirac_free_relativeEntropy hq hq']

def uniformBaseline (d : ℝ) : Baseline (model d) :=
  baseline d (1 / 2) (by norm_num) (by norm_num)

def uniformHighProbability (d β τ : ℝ) : ℝ :=
  (softRule (model d) (uniformBaseline d) β τ (fun _ => value (1 / 2) d β τ) ()).weight true

theorem uniformHighProbability_eq (d β τ : ℝ) :
    uniformHighProbability d β τ = Real.exp (-d / τ) / (1 + Real.exp (-d / τ)) := by
  unfold uniformHighProbability uniformBaseline
  rw [(softRule_probabilities (q := 1 / 2) (by norm_num) (by norm_num) d β τ _).2]
  unfold partitionZ
  have hpos : 0 < 1 + Real.exp (-d / τ) := by positivity
  field_simp
  ring

theorem uniformHighProbability_pos (d β τ : ℝ) : 0 < uniformHighProbability d β τ := by
  rw [uniformHighProbability_eq]
  positivity

theorem uniformHighProbability_tendsto_zero {d : ℝ} (hd : 0 < d) (β : ℝ) :
    Tendsto (fun τ => uniformHighProbability d β τ) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [uniformHighProbability_eq]
  have he := exp_cost_tendsto_zero hd
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add he
  simpa only [add_zero, zero_div] using he.div hden (by norm_num)

theorem uniformValue_eq (d β τ : ℝ) :
    value (1 / 2) d β τ = -τ / (1 - β) * Real.log ((1 + Real.exp (-d / τ)) / 2) := by
  unfold value
  rw [show partitionZ (1 / 2) d τ = (1 + Real.exp (-d / τ)) / 2 by unfold partitionZ; ring]

/-- Math Workspace anchor: h-cea2b9fdb8c3b476

The positive regularized value and the zero hard value are attained in the uniform one-state model. -/
theorem uniform_regularized_and_hard_values {d β τ : ℝ} (hd : 0 < d) (hβ : 0 ≤ β)
    (hβ' : β < 1) (hτ : 0 < τ) :
    let v := value (1 / 2) d β τ
    IsLeast (Set.range fun π : Strategy (model d) () => regularizedCost (uniformBaseline d) β τ π) v ∧
      regularizedCost (uniformBaseline d) β τ
        (softStrategy (uniformBaseline d) β τ (fun _ => v) ()) = v ∧
      0 < v ∧ IsLeast (Set.range fun π : Strategy (model d) () => infinite_cost β π) 0 := by
  have hv := value_fixed (q := 1 / 2) (by norm_num) (by norm_num) hβ' hτ d
  exact ⟨soft_regularized_optimality (uniformBaseline d) hβ hβ' hτ hv (),
    softStrategy_regularizedCost (uniformBaseline d) hβ hβ' hτ hv (),
    value_positive (by norm_num) (by norm_num) hβ' hτ hd,
    (stationary_optimality (model d) hβ hβ' (hardBellman_zero hd.le β)).2.1 ()⟩

theorem uniform_always_free_entropy_positive (p : Distribution Bool) (hp : p.weight true = 0) :
    0 < relativeEntropy p (reference (1 / 2) (by norm_num) (by norm_num)) := by
  rw [entropy_when_always_free (by norm_num) (by norm_num) p hp]
  apply Real.log_pos
  norm_num

end

end MathLibrary.StochasticControl.Discounted.EntropyRegularized.OneState
