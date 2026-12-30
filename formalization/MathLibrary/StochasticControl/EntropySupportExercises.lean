import MathLibrary.StochasticControl.EntropyTemperatureExercises
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A singular reference law and a temperature-dependent tie in a three-state model. -/

open Filter
open scoped BigOperators ENNReal Topology
open MathLibrary.StochasticControl.AverageCost (distribution_eq_of_weights)

namespace MathLibrary.StochasticControl.Discounted.EntropyRegularized

noncomputable section

namespace OneState.ZeroReference

/-- The free action is outside the baseline support. -/
def singularReference : Distribution Bool := Distribution.dirac true

theorem singularReference_weights :
    singularReference.weight false = 0 ∧ singularReference.weight true = 1 := by
  classical
  simp [singularReference, Distribution.dirac]

theorem singularReference_minimum : min (singularReference.weight false) (singularReference.weight true) = 0 := by
  rw [singularReference_weights.1, singularReference_weights.2, min_eq_left zero_le_one]

theorem singularReference_not_full_support : ¬ ∀ a, 0 < singularReference.weight a := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (singularReference_weights.1 ▸ h false)

private theorem eq_singularReference_of_free_zero (p : Distribution Bool) (hp : p.weight false = 0) :
    p = singularReference := by
  have hcostly : p.weight true = 1 := by simpa [Fintype.sum_bool, hp] using p.sum_eq_one
  exact distribution_eq_of_weights fun a => by
    cases a
    · rw [hp, singularReference_weights.1]
    · rw [hcostly, singularReference_weights.2]

/-- Finite-action KL with the infinite cost convention outside the reference support. -/
def relativeEntropyWithZeros (p q : Distribution Bool) : ℝ≥0∞ := by
  classical
  exact if ∀ a, 0 < p.weight a → 0 < q.weight a then
    ENNReal.ofReal (∑ a, p.weight a * Real.log (p.weight a / q.weight a)) else ⊤

theorem relativeEntropy_singular_self : relativeEntropyWithZeros singularReference singularReference = 0 := by
  rw [relativeEntropyWithZeros, if_pos (fun _ h => h), Fintype.sum_bool]
  simp [singularReference_weights.1, singularReference_weights.2]

theorem relativeEntropy_singular_is_top (p : Distribution Bool) (hp : p ≠ singularReference) :
    relativeEntropyWithZeros p singularReference = ⊤ := by
  have hpos : 0 < p.weight false := lt_of_le_of_ne (p.nonneg false)
    (fun hz => hp (eq_singularReference_of_free_zero p hz.symm))
  rw [relativeEntropyWithZeros, if_neg]
  intro h
  exact (lt_irrefl (0 : ℝ)) (singularReference_weights.1 ▸ h false hpos)

def conditionalCost (τ : ℝ) (p : Distribution Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (p.mean ((model 1).cost ())) + ENNReal.ofReal τ * relativeEntropyWithZeros p singularReference

theorem conditionalCost_reference (τ : ℝ) : conditionalCost τ singularReference = 1 := by
  rw [conditionalCost, relativeEntropy_singular_self, mul_zero, add_zero, singularReference, Distribution.mean_dirac]
  change ENNReal.ofReal 1 = 1
  exact ENNReal.ofReal_one

theorem conditionalCost_is_top {τ : ℝ} (hτ : 0 < τ) (p : Distribution Bool) (hp : p ≠ singularReference) :
    conditionalCost τ p = ⊤ := by
  rw [conditionalCost, relativeEntropy_singular_is_top p hp, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hτ).ne',
    add_top]

abbrev Record := Σ n : ℕ, History (model 1) () n ()

private def appendAction (h : Record) (a : Bool) : Record :=
  ⟨h.1 + 1, h.2.step a ()⟩

def initialRecord : Record := ⟨0, History.start⟩

def costlyPath (h : Record) (n : ℕ) : Record := (fun h' => appendAction h' true)^[n] h

/-- The conditional mean at time `n`, using the action probabilities of the actual full history. -/
def expectedCostAt (τ : ℝ) (π : Strategy (model 1) ()) : ℕ → Record → ℝ≥0∞
  | 0, h => conditionalCost τ (π h.2)
  | n + 1, h => ∑ a : Bool, ENNReal.ofReal ((π h.2).weight a) * expectedCostAt τ π n (appendAction h a)

/-- The sum of the actual expected nonnegative discounted costs with support penalties. -/
def discountedCost (β τ : ℝ) (π : Strategy (model 1) ()) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (β ^ n) * expectedCostAt τ π n initialRecord

/-- A policy chooses the supported action at every history along the supported path. -/
def supportedPolicy (π : Strategy (model 1) ()) : Prop :=
  ∀ n, π (costlyPath initialRecord n).2 = singularReference

private theorem expectedCostAt_of_supported_prefix (τ : ℝ) (π : Strategy (model 1) ())
    (n : ℕ) (h : Record) (hp : ∀ j < n, π (costlyPath h j).2 = singularReference) :
    expectedCostAt τ π n h = conditionalCost τ (π (costlyPath h n).2) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      have hroot : π h.2 = singularReference := hp 0 (Nat.zero_lt_succ n)
      have htail (j) (hj : j < n) :
          π (costlyPath (appendAction h true) j).2 = singularReference := by
        simpa only [costlyPath, Function.iterate_succ_apply] using hp (j + 1) (Nat.succ_lt_succ hj)
      rw [expectedCostAt, Fintype.sum_bool, hroot, singularReference_weights.1, singularReference_weights.2]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul, zero_mul, add_zero]
      simpa only [costlyPath, Function.iterate_succ_apply] using ih (appendAction h true) htail

theorem discountedCost_of_supported {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (τ : ℝ)
    (π : Strategy (model 1) ()) (hp : supportedPolicy π) :
    discountedCost β τ π = ENNReal.ofReal (1 / (1 - β)) := by
  have he (n) : expectedCostAt τ π n initialRecord = 1 := by
    rw [expectedCostAt_of_supported_prefix τ π n initialRecord (fun j _ => hp j)]
    exact (congrArg (conditionalCost τ) (hp n)).trans (conditionalCost_reference τ)
  simp only [discountedCost, he, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (pow_nonneg hβ) (summable_geometric_of_lt_one hβ hβ'),
    tsum_geometric_of_lt_one hβ hβ', one_div]

theorem discountedCost_of_unsupported {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (π : Strategy (model 1) ()) (hp : ¬ supportedPolicy π) :
    discountedCost β τ π = ⊤ := by
  classical
  obtain hex : ∃ n, π (costlyPath initialRecord n).2 ≠ singularReference := not_forall.mp hp
  let n := Nat.find hex
  have hn : π (costlyPath initialRecord n).2 ≠ singularReference := Nat.find_spec hex
  have hprefix (j) (hj : j < n) : π (costlyPath initialRecord j).2 = singularReference := by
    by_contra hne
    exact (not_le_of_gt hj) (Nat.find_min' hex hne)
  have he : expectedCostAt τ π n initialRecord = ⊤ := by
    rw [expectedCostAt_of_supported_prefix τ π n initialRecord hprefix, conditionalCost_is_top hτ _ hn]
  apply top_unique
  rw [discountedCost]
  have hterm := ENNReal.le_tsum
    (f := fun j : ℕ => ENNReal.ofReal (β ^ j) * expectedCostAt τ π j initialRecord) n
  rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hβ n)).ne'] at hterm
  exact hterm

theorem discountedCost_finite_iff {β τ : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hτ : 0 < τ)
    (π : Strategy (model 1) ()) : discountedCost β τ π ≠ ⊤ ↔ supportedPolicy π := by
  constructor
  · intro hc
    by_contra hp
    exact hc (discountedCost_of_unsupported hβ hτ π hp)
  · intro hp
    rw [discountedCost_of_supported hβ.le hβ' τ π hp]
    exact ENNReal.ofReal_ne_top

/-- Math Workspace anchor: h-12b4a35f7ef11d9b

With zero reference weight on the free action, the regularized and hard optima differ. -/
theorem singular_and_hard_optimal_values {β τ : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hτ : 0 < τ) :
    IsLeast (Set.range fun π : Strategy (model 1) () => discountedCost β τ π)
      (ENNReal.ofReal (1 / (1 - β))) ∧
    IsLeast (Set.range fun π : Strategy (model 1) () => infinite_cost β π) 0 := by
  classical
  let high : Strategy (model 1) () := fun _ => singularReference
  refine ⟨⟨⟨high, discountedCost_of_supported hβ.le hβ' τ high (fun _ => rfl)⟩, ?_⟩,
    (freeRule_hard_optimal hβ.le hβ' zero_le_one).2⟩
  rintro _ ⟨π, rfl⟩
  change ENNReal.ofReal (1 / (1 - β)) ≤ discountedCost β τ π
  by_cases hp : supportedPolicy π
  · rw [discountedCost_of_supported hβ.le hβ' τ π hp]
  · rw [discountedCost_of_unsupported hβ hτ π hp]
    exact le_top

end OneState.ZeroReference

namespace FutureTie

/-- `none` is the initial state, `some false` is A, and `some true` is B. -/
abbrev State := Option Bool

abbrev Action : State → Type
  | none => Bool
  | some false => Unit
  | some true => Bool

def model : Stage State where
  Action := Action
  actionFintype x := by
    cases x with
    | none => infer_instance
    | some b => cases b <;> infer_instance
  actionNonempty x := by
    cases x with
    | none => infer_instance
    | some b => cases b <;> infer_instance
  transition
    | none, a => Distribution.dirac (some a)
    | some false, _ => Distribution.dirac (some false)
    | some true, _ => Distribution.dirac (some true)
  cost
    | none, _ => 0
    | some false, _ => 0
    | some true, a => if a then 1 else 0

private def singletonLaw : PositiveLaw Unit where
  toDistribution := Distribution.dirac ()
  pos a := by
    classical
    cases a
    simp [Distribution.dirac]

def baseline : Baseline model
  | none => OneState.reference (1 / 2) (by norm_num) (by norm_num)
  | some false => singletonLaw
  | some true => OneState.reference (1 / 2) (by norm_num) (by norm_num)

theorem future_free_baseline_weights :
    (baseline (some false)).weight () = 1 ∧ (baseline (some true)).weight false = 1 / 2 := by
  classical
  constructor
  · change (Distribution.dirac ()).weight () = 1
    simp [Distribution.dirac]
  · exact OneState.reference_low (1 / 2) (by norm_num) (by norm_num)

def branchPartition (τ : ℝ) : ℝ := OneState.partitionZ (1 / 2) 1 τ

theorem branchPartition_eq (τ : ℝ) :
    branchPartition τ = (1 + Real.exp (-1 / τ)) / 2 := by
  unfold branchPartition OneState.partitionZ
  ring

private theorem branchPartition_pos (τ : ℝ) : 0 < branchPartition τ :=
  OneState.partitionZ_pos (by norm_num) (by norm_num) 1 τ

def candidate (τ : ℝ) : State → ℝ
  | none => -τ * Real.log ((1 + branchPartition τ) / 2)
  | some false => 0
  | some true => OneState.value (1 / 2) 1 (1 / 2) τ

theorem candidate_A (τ : ℝ) : candidate τ (some false) = 0 := rfl

theorem candidate_B (τ : ℝ) :
    candidate τ (some true) = -2 * τ * Real.log (branchPartition τ) := by
  change OneState.value (1 / 2) 1 (1 / 2) τ = _
  unfold OneState.value branchPartition
  ring

theorem initial_action_values (τ : ℝ) (a : Bool) :
    action_value model (1 / 2) (candidate τ) none a =
      if a then -τ * Real.log (branchPartition τ) else 0 := by
  rw [action_value_eq]
  change 0 + (1 / 2) * (Distribution.dirac (some a : State)).mean (candidate τ) = _
  rw [Distribution.mean_dirac, zero_add]
  cases a
  · simp only [candidate_A, mul_zero, Bool.false_eq_true, if_false]
  · rw [candidate_B]
    simp only [if_true]
    ring

private theorem initial_exp_costly {τ : ℝ} (hτ : 0 < τ) :
    Real.exp (-action_value model (1 / 2) (candidate τ) none true / τ) = branchPartition τ := by
  rw [initial_action_values]
  change Real.exp (-(-τ * Real.log (branchPartition τ)) / τ) = _
  have he : -(-τ * Real.log (branchPartition τ)) / τ = Real.log (branchPartition τ) := by
    field_simp
  rw [he, Real.exp_log (branchPartition_pos τ)]

private theorem initial_exp_free (τ : ℝ) :
    Real.exp (-action_value model (1 / 2) (candidate τ) none false / τ) = 1 := by
  rw [initial_action_values]
  change Real.exp (-(0 : ℝ) / τ) = 1
  simp

theorem initial_partition {τ : ℝ} (hτ : 0 < τ) :
    partition (baseline none) τ (action_value model (1 / 2) (candidate τ) none) =
      (1 + branchPartition τ) / 2 := by
  change (∑ a : Bool, (baseline none).weight a *
    Real.exp (-action_value model (1 / 2) (candidate τ) none a / τ)) = _
  have hlow : (baseline none).weight false = 1 / 2 :=
    OneState.reference_low (1 / 2) (by norm_num) (by norm_num)
  have hhigh : (baseline none).weight true = 1 / 2 := by
    change 1 - (1 / 2 : ℝ) = 1 / 2
    norm_num
  rw [Fintype.sum_bool, hlow, hhigh, initial_exp_costly hτ, initial_exp_free]
  ring

private theorem left_soft_zero (τ : ℝ) :
    softBellman model baseline (1 / 2) τ (candidate τ) (some false) = 0 := by
  have ha (a : Unit) : action_value model (1 / 2) (candidate τ) (some false) a = 0 := by
    rw [action_value_eq]
    change 0 + (1 / 2) * (Distribution.dirac (some false : State)).mean (candidate τ) = 0
    rw [Distribution.mean_dirac, candidate_A, mul_zero, add_zero]
  change -τ * Real.log (∑ a : Unit, (baseline (some false)).weight a *
    Real.exp (-action_value model (1 / 2) (candidate τ) (some false) a / τ)) = 0
  rw [Fintype.sum_unique]
  change -τ * Real.log ((baseline (some false)).weight () *
    Real.exp (-action_value model (1 / 2) (candidate τ) (some false) () / τ)) = 0
  rw [future_free_baseline_weights.1, ha ()]
  simp

private theorem right_soft_eq_oneState (τ : ℝ) (v : State → ℝ) :
    softBellman model baseline (1 / 2) τ v (some true) =
      softBellman (OneState.model 1) (OneState.uniformBaseline 1) (1 / 2) τ
        (fun _ => v (some true)) () := by
  change softValue (OneState.reference (1 / 2) (by norm_num) (by norm_num)) τ
      (action_value model (1 / 2) v (some true)) =
    softValue (OneState.reference (1 / 2) (by norm_num) (by norm_num)) τ
      (action_value (OneState.model 1) (1 / 2) (fun _ => v (some true)) ())
  congr 1
  funext a
  change Bool at a
  rw [action_value_eq, action_value_eq]
  change (if a then 1 else 0) + (1 / 2) * (Distribution.dirac (some true : State)).mean v =
    (if a then 1 else 0) + (1 / 2) * (Distribution.dirac ()).mean (fun _ => v (some true))
  rw [Distribution.mean_dirac, Distribution.mean_dirac]

theorem candidate_fixed {τ : ℝ} (hτ : 0 < τ) :
    softBellman model baseline (1 / 2) τ (candidate τ) = candidate τ := by
  funext x
  cases x with
  | none =>
      change -τ * Real.log (partition (baseline none) τ
        (action_value model (1 / 2) (candidate τ) none)) = _
      rw [initial_partition hτ]
      rfl
  | some b =>
      cases b
      · exact left_soft_zero τ
      · rw [right_soft_eq_oneState]
        exact congrFun (OneState.value_fixed (q := 1 / 2) (β := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num) hτ 1) ()

theorem candidate_optimal {τ : ℝ} (hτ : 0 < τ) (x : State) :
    IsLeast (Set.range fun π : Strategy model x => regularizedCost baseline (1 / 2) τ π) (candidate τ x) :=
  soft_regularized_optimality baseline (by norm_num) (by norm_num) hτ (candidate_fixed hτ) x

private theorem zero_action_value (x : State) (a : model.Action x) :
    action_value model (1 / 2) 0 x a = model.cost x a := by
  rw [action_value_eq]
  have h : (model.transition x a).mean (0 : State → ℝ) = 0 :=
    (model.transition x a).mean_const 0
  rw [h, mul_zero, add_zero]

private theorem hard_action_nonneg (x : State) (a : model.Action x) :
    0 ≤ action_value model (1 / 2) 0 x a := by
  rw [zero_action_value]
  cases x with
  | none => exact le_rfl
  | some b =>
      cases b
      · exact le_rfl
      · change Bool at a
        cases a
        · exact le_rfl
        · exact zero_le_one

theorem hard_fixed_zero : bellman model (1 / 2) 0 = 0 := by
  funext x
  apply le_antisymm
  · have hfree (a : model.Action x) (h : model.cost x a = 0) :
        bellman model (1 / 2) 0 x ≤ 0 := by
      have he := bellman_le model (1 / 2) 0 x a
      simpa only [zero_action_value, h] using he
    cases x with
    | none => exact hfree false rfl
    | some b =>
        cases b
        · exact hfree () rfl
        · exact hfree false rfl
  · obtain ⟨a, ha⟩ := exists_minimizing_action model (1 / 2) 0 x
    rw [← ha]
    exact hard_action_nonneg x a

theorem hard_initial_tie :
    action_value model (1 / 2) 0 none false = bellman model (1 / 2) 0 none ∧
    action_value model (1 / 2) 0 none true = bellman model (1 / 2) 0 none := by
  simp only [hard_fixed_zero, zero_action_value]
  exact ⟨rfl, rfl⟩

def goBProbability (τ : ℝ) : ℝ :=
  (softRule model baseline (1 / 2) τ (candidate τ) none).weight true

theorem goBProbability_eq {τ : ℝ} (hτ : 0 < τ) :
    goBProbability τ = branchPartition τ / (1 + branchPartition τ) := by
  change (gibbs (baseline none) τ (action_value model (1 / 2) (candidate τ) none)).weight true = _
  rw [gibbs_weight, initial_partition hτ, initial_exp_costly hτ]
  have hden : 1 + branchPartition τ ≠ 0 :=
    (add_pos zero_lt_one (branchPartition_pos τ)).ne'
  change (1 - 1 / 2 : ℝ) * branchPartition τ / ((1 + branchPartition τ) / 2) = _
  field_simp
  ring

theorem branchPartition_tendsto :
    Tendsto branchPartition (𝓝[>] 0) (𝓝 (1 / 2)) :=
  OneState.partitionZ_tendsto_cold (1 / 2) (by norm_num : (0 : ℝ) < 1)

/-- Math Workspace anchor: h-29f6fb4ce58903a1

Within the hard tie, the low-temperature probability of entering B tends to one third. -/
theorem goBProbability_tendsto : Tendsto goBProbability (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h := branchPartition_tendsto.div
    ((tendsto_const_nhds (x := (1 : ℝ))).add branchPartition_tendsto) (by norm_num)
  have hh : Tendsto (fun τ : ℝ => branchPartition τ / (1 + branchPartition τ))
      (𝓝[>] 0) (𝓝 (1 / 3)) := by
    convert h using 1
    norm_num
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (goBProbability_eq hτ).symm

theorem scaled_continuation_gap_eq {τ : ℝ} (hτ : 0 < τ) :
    ((1 / 2) * (candidate τ (some true) - candidate τ (some false))) / τ =
      -Real.log (branchPartition τ) := by
  rw [candidate_B, candidate_A, sub_zero]
  field_simp

theorem scaled_continuation_gap_tendsto :
    Tendsto (fun τ : ℝ => ((1 / 2) * (candidate τ (some true) - candidate τ (some false))) / τ)
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have h := (branchPartition_tendsto.log (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg
  have he : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (scaled_continuation_gap_eq hτ).symm

theorem continuation_gap_tends_zero :
    Tendsto (fun τ : ℝ => (1 / 2) * (candidate τ (some true) - candidate τ (some false)))
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ht.mul (branchPartition_tendsto.log (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg
  rw [zero_mul] at h
  refine h.congr fun τ => ?_
  rw [candidate_B, candidate_A, sub_zero]
  ring

end FutureTie

end

end MathLibrary.StochasticControl.Discounted.EntropyRegularized
