import MathLibrary.StochasticControl.EntropyRegularizedExamples

/-! Temperature limits and the regularized cost of the free action in the one-state model. -/

open Filter
open scoped BigOperators Topology
open MathLibrary.StochasticControl.AverageCost.Kernel (induced_strategy)
open MathLibrary.StochasticControl.Discounted.Occupation

namespace MathLibrary.StochasticControl.Discounted.EntropyRegularized.OneState

noncomputable section

def optimalRule (d q β τ : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (x : Unit) → Distribution ((model d).Action x) :=
  softRule (model d) (baseline d q hq hq') β τ (fun _ => value q d β τ)

theorem optimalRule_low {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d β τ : ℝ) :
    (optimalRule d q β τ hq hq' ()).weight false = q / partitionZ q d τ :=
  (softRule_probabilities hq hq' d β τ _).1

theorem optimalRule_high {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d β τ : ℝ) :
    (optimalRule d q β τ hq hq' ()).weight true = (1 - q) * Real.exp (-d / τ) / partitionZ q d τ :=
  (softRule_probabilities hq hq' d β τ _).2

theorem optimal_value_attained {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ : 0 ≤ β)
    (hβ' : β < 1) (hτ : 0 < τ) (d : ℝ) :
    IsLeast (Set.range fun π : Strategy (model d) () =>
      regularizedCost (baseline d q hq hq') β τ π) (value q d β τ) ∧
    regularizedCost (baseline d q hq hq') β τ
      (induced_strategy (optimalRule d q β τ hq hq') : Strategy (model d) ()) = value q d β τ := by
  have hv := value_fixed hq hq' hβ' hτ d
  exact ⟨soft_regularized_optimality (baseline d q hq hq') hβ hβ' hτ hv (),
    softStrategy_regularizedCost (baseline d q hq hq') hβ hβ' hτ hv ()⟩

theorem partitionZ_tendsto_cold (q : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (partitionZ q d) (𝓝[>] 0) (𝓝 q) := by
  simpa only [partitionZ, mul_zero, add_zero] using
    (tendsto_const_nhds (x := q)).add ((exp_cost_tendsto_zero hd).const_mul (1 - q))

/-- Math Workspace anchor: h-7b82ce2f4baa46e8

The optimal value has a first-order entropy cost in the positive zero-temperature limit. -/
theorem value_div_temperature_tendsto {q d β : ℝ} (hq : 0 < q) (hd : 0 < d) (hβ' : β < 1) :
    Tendsto (fun τ : ℝ => value q d β τ / τ) (𝓝[>] 0) (𝓝 (-Real.log q / (1 - β))) := by
  have hlog := (partitionZ_tendsto_cold q hd).log hq.ne'
  refine hlog.neg.div_const (1 - β) |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ ht
  have hτ : 0 < τ := ht
  have hden : 1 - β ≠ 0 := sub_ne_zero.mpr hβ'.ne'
  unfold value
  field_simp

theorem optimalRule_high_tendsto_cold {q d : ℝ} (hq : 0 < q) (hq' : q < 1) (hd : 0 < d) (β : ℝ) :
    Tendsto (fun τ : ℝ => (optimalRule d q β τ hq hq' ()).weight true) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [optimalRule_high hq hq']
  simpa only [mul_zero, zero_div] using
    ((exp_cost_tendsto_zero hd).const_mul (1 - q)).div (partitionZ_tendsto_cold q hd) hq.ne'

/-- An explicit quadratic bound for the high-temperature exponential remainder. -/
theorem exponential_high_temperature_remainder (d : ℝ) :
    ∀ᶠ τ : ℝ in atTop, |Real.exp (-d / τ) - (1 - d / τ)| ≤ d ^ 2 / τ ^ 2 := by
  filter_upwards [eventually_ge_atTop (max |d| 1)] with τ hτ
  have ht : 0 < τ := zero_lt_one.trans_le ((le_max_right _ _).trans hτ)
  have hx : |-d / τ| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht, one_mul]
    exact (le_max_left _ _).trans hτ
  calc
    |Real.exp (-d / τ) - (1 - d / τ)| = |Real.exp (-d / τ) - 1 - (-d / τ)| := by
      congr 1
      ring
    _ ≤ (-d / τ) ^ 2 := Real.abs_exp_sub_one_sub_id_le hx
    _ = d ^ 2 / τ ^ 2 := by rw [div_pow, neg_sq]

theorem partitionZ_high_temperature_remainder {q : ℝ} (hq' : q ≤ 1) (d : ℝ) :
    ∀ᶠ τ : ℝ in atTop, |partitionZ q d τ - (1 - (1 - q) * d / τ)| ≤
      (1 - q) * d ^ 2 / τ ^ 2 := by
  filter_upwards [exponential_high_temperature_remainder d] with τ hτ
  have h : partitionZ q d τ - (1 - (1 - q) * d / τ) =
      (1 - q) * (Real.exp (-d / τ) - (1 - d / τ)) := by
    unfold partitionZ
    ring
  rw [h, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq')]
  calc
    (1 - q) * |Real.exp (-d / τ) - (1 - d / τ)| ≤ (1 - q) * (d ^ 2 / τ ^ 2) :=
      mul_le_mul_of_nonneg_left hτ (sub_nonneg.mpr hq')
    _ = _ := by rw [mul_div_assoc]

private theorem exp_cost_tendsto_hot (d : ℝ) :
    Tendsto (fun τ : ℝ => Real.exp (-d / τ)) atTop (𝓝 1) := by
  have h : Tendsto (fun τ : ℝ => -d / τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [Function.comp_def, Real.exp_zero] using
    (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp h

theorem partitionZ_tendsto_hot (q d : ℝ) : Tendsto (partitionZ q d) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := q)).add ((exp_cost_tendsto_hot d).const_mul (1 - q))
  simpa only [partitionZ, mul_one, add_sub_cancel] using h

theorem optimalRule_tendsto_baseline {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d β : ℝ) :
    Tendsto (fun τ : ℝ => (optimalRule d q β τ hq hq' ()).weight false) atTop (𝓝 q) ∧
    Tendsto (fun τ : ℝ => (optimalRule d q β τ hq hq' ()).weight true) atTop (𝓝 (1 - q)) := by
  constructor
  · simp_rw [optimalRule_low hq hq']
    simpa only [div_one] using (tendsto_const_nhds (x := q)).div (partitionZ_tendsto_hot q d) one_ne_zero
  · simp_rw [optimalRule_high hq hq']
    simpa only [mul_one, div_one] using ((exp_cost_tendsto_hot d).const_mul (1 - q)).div
      (partitionZ_tendsto_hot q d) one_ne_zero

private theorem scaled_partition_tendsto_hot {q : ℝ} (hq' : q ≤ 1) (d : ℝ) :
    Tendsto (fun τ : ℝ => τ * (partitionZ q d τ - 1)) atTop (𝓝 (-((1 - q) * d))) := by
  have hmod : Tendsto (fun τ : ℝ => (1 - q) * d ^ 2 / τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hbound : ∀ᶠ τ : ℝ in atTop,
      ‖τ * (partitionZ q d τ - (1 - (1 - q) * d / τ))‖ ≤ (1 - q) * d ^ 2 / τ := by
    filter_upwards [partitionZ_high_temperature_remainder hq' d, eventually_ge_atTop (1 : ℝ)] with τ he ht
    have hτ : 0 < τ := zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ]
    calc
      τ * |partitionZ q d τ - (1 - (1 - q) * d / τ)| ≤ τ * ((1 - q) * d ^ 2 / τ ^ 2) :=
        mul_le_mul_of_nonneg_left he hτ.le
      _ = _ := by
        field_simp [hτ.ne']
  have hz := (squeeze_zero_norm' hbound hmod).sub_const ((1 - q) * d)
  rw [zero_sub] at hz
  refine hz.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ ht
  have hn : τ ≠ 0 := (zero_lt_one.trans_le ht).ne'
  field_simp [hn]
  ring

private theorem scaled_log_partition_tendsto_hot {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d : ℝ) :
    Tendsto (fun τ : ℝ => τ * Real.log (partitionZ q d τ)) atTop (𝓝 (-((1 - q) * d))) := by
  have hu := scaled_partition_tendsto_hot hq'.le d
  have hl := hu.div (partitionZ_tendsto_hot q d) one_ne_zero
  rw [div_one] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    let z := partitionZ q d τ
    have hz : 0 < z := partitionZ_pos hq hq' d τ
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at he
    have hlow : (z - 1) / z ≤ Real.log z := by
      rw [sub_div, div_self hz.ne', one_div]
      linarith only [he]
    change τ * (z - 1) / z ≤ τ * Real.log z
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlow hτ
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (partitionZ_pos hq hq' d τ)) hτ

/-- Math Workspace anchor: h-a5dbb9e8087ef60a

At high temperature the regularized value tends to the reference law's discounted stage cost. -/
theorem value_high_temperature {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d β : ℝ) :
    Tendsto (fun τ : ℝ => value q d β τ) atTop (𝓝 ((1 - q) * d / (1 - β))) := by
  have h := (scaled_log_partition_tendsto_hot hq hq' d).neg.div_const (1 - β)
  simp only [neg_neg] at h
  refine h.congr fun τ => ?_
  unfold value
  ring

theorem stationary_rowMass_eq_one {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (d : ℝ)
    (ν : Distribution Unit) (μ : (x : Unit) → Distribution ((model d).Action x)) :
    rowMass (stationaryOccupation β ν μ) () = 1 := by
  have h := occupation_sum hβ hβ' ν (fun _ => induced_strategy μ)
  rw [Fintype.sum_sigma, Fintype.sum_unique] at h
  exact h

private theorem stationary_tableCost_eq_mean {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (d : ℝ)
    (ν : Distribution Unit) (μ : (x : Unit) → Distribution ((model d).Action x)) :
    tableCost (model d) (stationaryOccupation β ν μ) = (μ ()).mean ((model d).cost ()) := by
  rw [tableCost, Fintype.sum_sigma, Fintype.sum_unique, Distribution.mean]
  apply Finset.sum_congr rfl
  intro a _
  change stationaryOccupation β ν μ ⟨(), a⟩ * (model d).cost () a = _
  have he := occupation_stationary_factor hβ hβ' ν μ () a
  change stationaryOccupation β ν μ ⟨(), a⟩ =
    rowMass (stationaryOccupation β ν μ) () * (μ ()).weight a at he
  rw [he, stationary_rowMass_eq_one hβ hβ' d ν μ, one_mul]

theorem stationary_regularizedOccupationCost_eq_stage {q β : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1) (d τ : ℝ) (ν : Distribution Unit)
    (μ : (x : Unit) → Distribution ((model d).Action x)) :
    regularizedOccupationCost (baseline d q hq hq') β τ ν μ =
      regularizedMean (μ ()) (reference q hq hq') τ ((model d).cost ()) := by
  rw [regularizedOccupationCost, stationary_tableCost_eq_mean hβ hβ' d ν μ,
    Fintype.sum_unique, stationary_rowMass_eq_one hβ hβ' d ν μ, one_mul]
  rfl

private theorem stationary_cost_eq_stage_div {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (d : ℝ) (μ : (x : Unit) → Distribution ((model d).Action x)) :
    infinite_cost β (induced_strategy μ : Strategy (model d) ()) =
      (μ ()).mean ((model d).cost ()) / (1 - β) := by
  have he := tableCost_eq_normalized_cost hβ hβ' (Distribution.dirac ()) (fun _ => induced_strategy μ)
  rw [Distribution.mean_dirac] at he
  apply (eq_div_iff (sub_ne_zero.mpr hβ'.ne')).2
  rw [mul_comm]
  exact he.symm.trans (stationary_tableCost_eq_mean hβ hβ' d (Distribution.dirac ()) μ)

private theorem stationary_regularizedCost_eq_stage_div {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 ≤ τ) (d : ℝ)
    (μ : (x : Unit) → Distribution ((model d).Action x)) :
    regularizedCost (baseline d q hq hq') β τ (induced_strategy μ : Strategy (model d) ()) =
      regularizedMean (μ ()) (reference q hq hq') τ ((model d).cost ()) / (1 - β) := by
  have he := regularizedOccupationCost_eq_normalized (baseline d q hq hq') hβ hβ' hτ
    (Distribution.dirac ()) μ
  rw [Distribution.mean_dirac] at he
  apply (eq_div_iff (sub_ne_zero.mpr hβ'.ne')).2
  rw [mul_comm]
  exact he.symm.trans
    (stationary_regularizedOccupationCost_eq_stage hq hq' hβ hβ' d τ (Distribution.dirac ()) μ)

theorem reference_stage_mean {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d : ℝ) :
    (reference q hq hq').toDistribution.mean ((model d).cost ()) = (1 - q) * d := by
  rw [Distribution.mean, Fintype.sum_bool]
  change (reference q hq hq').weight true * d + (reference q hq hq').weight false * 0 = _
  rw [reference_high, mul_zero, add_zero]

theorem baseline_discounted_costs {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ : 0 ≤ β)
    (hβ' : β < 1) (hτ : 0 ≤ τ) (d : ℝ) :
    let μ : (x : Unit) → Distribution ((model d).Action x) :=
      fun _ => (reference q hq hq').toDistribution
    relativeEntropy (μ ()) (reference q hq hq') = 0 ∧
    infinite_cost β (induced_strategy μ : Strategy (model d) ()) = (1 - q) * d / (1 - β) ∧
    regularizedCost (baseline d q hq hq') β τ (induced_strategy μ : Strategy (model d) ()) =
      (1 - q) * d / (1 - β) := by
  let μ : (x : Unit) → Distribution ((model d).Action x) :=
    fun _ => (reference q hq hq').toDistribution
  have hz := relativeEntropy_self (reference q hq hq')
  refine ⟨hz, ?_, ?_⟩
  · rw [stationary_cost_eq_stage_div hβ hβ' d μ]
    exact congrArg (· / (1 - β)) (reference_stage_mean hq hq' d)
  · rw [stationary_regularizedCost_eq_stage_div hq hq' hβ hβ' hτ d μ, regularizedMean]
    change ((reference q hq hq').toDistribution.mean ((model d).cost ()) +
      τ * relativeEntropy (reference q hq hq').toDistribution (reference q hq hq')) / (1 - β) = _
    rw [hz, mul_zero, add_zero, reference_stage_mean]

def freeRule (d : ℝ) (x : Unit) : Distribution ((model d).Action x) := Distribution.dirac false

theorem freeRule_normalized_cost {q β : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ : 0 ≤ β)
    (hβ' : β < 1) (d τ : ℝ) (ν : Distribution Unit) :
    regularizedOccupationCost (baseline d q hq hq') β τ ν (freeRule d) = τ * Real.log (1 / q) := by
  rw [stationary_regularizedOccupationCost_eq_stage hq hq' hβ hβ' d τ ν (freeRule d), regularizedMean]
  change (Distribution.dirac false).mean ((model d).cost ()) +
    τ * relativeEntropy (Distribution.dirac false) (reference q hq hq') = _
  rw [Distribution.mean_dirac, dirac_free_relativeEntropy hq hq']
  change 0 + τ * Real.log (1 / q) = _
  exact zero_add _

theorem optimalRule_normalized_cost {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ : 0 ≤ β)
    (hβ' : β < 1) (hτ : 0 < τ) (d : ℝ) (ν : Distribution Unit) :
    regularizedOccupationCost (baseline d q hq hq') β τ ν (optimalRule d q β τ hq hq') =
      -τ * Real.log (partitionZ q d τ) := by
  have hv := value_fixed hq hq' hβ' hτ d
  unfold optimalRule
  rw [softRule_regularizedOccupationCost (baseline d q hq hq') hβ hβ' hτ ν hv,
    dualValue, Distribution.mean_const]
  unfold value
  have hden : 1 - β ≠ 0 := sub_ne_zero.mpr hβ'.ne'
  field_simp

theorem freeRule_normalized_gap_direct {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ : 0 ≤ β)
    (hβ' : β < 1) (hτ : 0 < τ) (d : ℝ) (ν : Distribution Unit) :
    regularizedOccupationCost (baseline d q hq hq') β τ ν (freeRule d) -
      regularizedOccupationCost (baseline d q hq hq') β τ ν (optimalRule d q β τ hq hq') =
      τ * Real.log (partitionZ q d τ / q) := by
  rw [freeRule_normalized_cost hq hq' hβ hβ' d τ ν, optimalRule_normalized_cost hq hq' hβ hβ' hτ d ν,
    Real.log_div one_ne_zero hq.ne', Real.log_div (partitionZ_pos hq hq' d τ).ne' hq.ne', Real.log_one]
  ring

private theorem dirac_free_against_gibbs (r : PositiveLaw Bool) :
    relativeEntropy (Distribution.dirac false) r = Real.log (1 / r.weight false) := by
  classical
  rw [relativeEntropy, Fintype.sum_bool]
  simp [Distribution.dirac]

/-- Math Workspace anchor: h-368427e3cd36a2a4

The always-free rule's gap from (8.4) equals the difference of the two directly calculated costs. -/
theorem freeRule_normalized_gap_from_entropy {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1) (hβ : 0 ≤ β)
    (hβ' : β < 1) (hτ : 0 < τ) (d : ℝ) (ν : Distribution Unit) :
    regularizedOccupationCost (baseline d q hq hq') β τ ν (freeRule d) -
      regularizedOccupationCost (baseline d q hq hq') β τ ν (optimalRule d q β τ hq hq') =
      τ * Real.log (partitionZ q d τ / q) := by
  have hv := value_fixed hq hq' hβ' hτ d
  unfold optimalRule
  rw [softRule_regularizedOccupationCost (baseline d q hq hq') hβ hβ' hτ ν hv,
    regularized_gap_identity (baseline d q hq hq') hβ hβ' hτ ν (freeRule d) hv,
    Fintype.sum_unique, stationary_rowMass_eq_one hβ hβ' d ν (freeRule d), one_mul]
  congr 1
  change relativeEntropy (Distribution.dirac false)
    (gibbs (reference q hq hq') τ (action_value (model d) β (fun _ => value q d β τ) ())) = _
  rw [dirac_free_against_gibbs]
  have hlow := optimalRule_low hq hq' d β τ
  change (gibbs (reference q hq hq') τ
    (action_value (model d) β (fun _ => value q d β τ) ())).weight false = q / partitionZ q d τ at hlow
  rw [hlow]
  congr 1
  rw [one_div, inv_div]

theorem freeRule_normalized_gap_nonneg {q β τ : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) (d : ℝ) (ν : Distribution Unit) :
    0 ≤ τ * Real.log (partitionZ q d τ / q) := by
  rw [← freeRule_normalized_gap_from_entropy hq hq' hβ hβ' hτ d ν, sub_nonneg]
  have hv := value_fixed hq hq' hβ' hτ d
  unfold optimalRule
  rw [softRule_regularizedOccupationCost (baseline d q hq hq') hβ hβ' hτ ν hv]
  exact regularized_gap_nonneg (baseline d q hq hq') hβ hβ' hτ ν (freeRule d) hv

theorem freeRule_hard_optimal {β d : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hd : 0 ≤ d) :
    infinite_cost β (induced_strategy (freeRule d) : Strategy (model d) ()) = 0 ∧
      IsLeast (Set.range fun π : Strategy (model d) () => infinite_cost β π) 0 := by
  constructor
  · rw [stationary_cost_eq_stage_div hβ hβ' d (freeRule d)]
    change (Distribution.dirac false).mean ((model d).cost ()) / (1 - β) = 0
    rw [Distribution.mean_dirac]
    exact zero_div _
  · exact (stationary_optimality (model d) hβ hβ' (hardBellman_zero hd β)).2.1 ()

end

end MathLibrary.StochasticControl.Discounted.EntropyRegularized.OneState
