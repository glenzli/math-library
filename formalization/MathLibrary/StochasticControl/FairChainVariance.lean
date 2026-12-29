import MathLibrary.StochasticControl.MarkovPathAverage
import MathLibrary.StochasticControl.PoissonExamples
import Mathlib.Probability.Moments.Variance

/-! The mean and variance of the average cost when both transition rows are fair. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory ProbabilityTheory Topology

namespace MathLibrary.StochasticControl.AverageCost.FairChain

open MarkovPath

noncomputable section

def fair_kernel : AverageCost.Kernel Bool := fun _ => uniform_bool

def fair_cost (b : Bool) : ℝ := if b then 5 else 1

def fair_bias (b : Bool) : ℝ := if b then 4 else 0

def fair_path_law : Measure (ℕ → Bool) := path_law fair_kernel false

instance : IsProbabilityMeasure fair_path_law :=
  inferInstanceAs (IsProbabilityMeasure (path_law fair_kernel false))

theorem fair_expect (f : Bool → ℝ) (b : Bool) :
    fair_kernel.expect f b = (f false + f true) / 2 := by
  change uniform_bool.mean f = _
  rw [uniform_bool, Distribution.mean_bernoulli]
  ring

theorem fair_stationary : fair_kernel.Stationary uniform_bool := by
  intro f
  rw [show fair_kernel.expect f = fun _ => uniform_bool.mean f from rfl, Distribution.mean_const]

theorem fair_gain : uniform_bool.mean fair_cost = 3 := by
  rw [uniform_bool, Distribution.mean_bernoulli]
  norm_num [fair_cost]

theorem fair_poisson : Poisson fair_kernel fair_cost 3 fair_bias := by
  intro b
  rw [fair_expect]
  cases b <;> norm_num [fair_bias, fair_cost]

theorem fair_bias_reference : fair_bias false = 0 := rfl

theorem fair_power_succ (f : Bool → ℝ) (n : ℕ) (b : Bool) :
    (fair_kernel.power (n + 1)).expect f b = uniform_bool.mean f := by
  induction n generalizing b with
  | zero => rw [Kernel.power_succ_expect, Kernel.power_zero_expect]; rfl
  | succ n ih =>
      rw [Kernel.power_succ_expect, show (fair_kernel.power (n + 1)).expect f =
        (fun _ => uniform_bool.mean f) from funext ih, Kernel.expect_const]

theorem fair_poisson_ledger (n : ℕ) :
    fair_kernel.ledger fair_cost (n + 1) false = (n + 1 : ℝ) * 3 - 2 := by
  rw [poisson_ledger fair_poisson, fair_power_succ, fair_bias_reference, Nat.cast_succ]
  rw [uniform_bool, Distribution.mean_bernoulli]
  norm_num [fair_bias]

private theorem fair_atom_expect (a b : Bool) : fair_kernel.expect (atom b) a = 1 / 2 := by
  change uniform_bool.mean (atom b) = _
  rw [mean_atom]
  cases b
  · exact uniform_bool_weights.1
  · exact uniform_bool_weights.2

theorem conditional_fair_state (n : ℕ) (b : Bool) :
    fair_path_law[(fun ω => atom b (ω (n + 1))) | Filtration.piLE n] =ᵐ[fair_path_law]
      fun _ => 1 / 2 :=
  (conditional_next fair_kernel false (atom b) n).mono fun ω hω =>
    hω.trans (fair_atom_expect (ω n) b)

private theorem fair_intersect_next (n : ℕ) (b : Bool) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet[Filtration.piLE n] A) :
    fair_path_law.real (A ∩ {ω | ω (n + 1) = b}) = (1 / 2) * fair_path_law.real A := by
  let B := {ω : ℕ → Bool | ω (n + 1) = b}
  have hB : MeasurableSet B := by
    have hm : Measurable (fun ω : ℕ → Bool => ω (n + 1)) := measurable_pi_apply (n + 1)
    exact hm (measurableSet_singleton b)
  have hi : (fun ω : ℕ → Bool => atom b (ω (n + 1))) = B.indicator (fun _ => 1) := by
    classical
    funext ω
    by_cases h : ω (n + 1) = b <;> simp [atom, B, h]
  calc
    _ = ∫ ω in A, atom b (ω (n + 1)) ∂fair_path_law := by
      rw [hi, setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ ω in A, (1 / 2 : ℝ) ∂fair_path_law := by
      rw [← setIntegral_condExp (Filtration.piLE.le n)
        (integrable_coordinate fair_path_law (atom b) (n + 1)) hA]
      exact setIntegral_congr_ae (Filtration.piLE.le n _ hA)
        ((conditional_fair_state n b).mono fun _ hω _ => hω)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private def pattern_event (I : Finset ℕ) (w : ℕ → Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i ∈ I, ω (i + 1) = w i}

private theorem pattern_measurable (I : Finset ℕ) (w : ℕ → Bool) {n : ℕ}
    (hI : ∀ i ∈ I, i < n) : MeasurableSet[Filtration.piLE n] (pattern_event I w) := by
  have h : pattern_event I w = ⋂ i ∈ I, {ω : ℕ → Bool | ω (i + 1) = w i} := by
    ext ω
    simp [pattern_event]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurable_coordinate_of_le (Nat.succ_le_of_lt (hI i hi)) (measurableSet_singleton (w i))

/-- Math Workspace anchor: h-7363af3e45e21cd0

Every assignment at finitely many positive times has the product of the fair probabilities. -/
theorem fair_state_joint_law (I : Finset ℕ) (w : ℕ → Bool) :
    fair_path_law.real {ω | ∀ i ∈ I, ω (i + 1) = w i} = (1 / 2) ^ I.card := by
  change fair_path_law.real (pattern_event I w) = _
  induction I using Finset.induction_on_max with
  | empty => simp [pattern_event, Set.setOf_true]
  | @insert i I hI ih =>
      have hi : i ∉ I := fun him => (lt_irrefl i) (hI i him)
      have heq : pattern_event (insert i I) w = pattern_event I w ∩ {ω | ω (i + 1) = w i} := by
        ext ω
        simp [pattern_event, and_comm]
      rw [heq, fair_intersect_next i (w i) (pattern_measurable I w hI), ih, Finset.card_insert_of_notMem hi,
        pow_succ, mul_comm]

theorem fair_increment_eq (t : ℕ) (ω : ℕ → Bool) :
    poisson_increment fair_kernel fair_bias t ω = fair_cost (ω (t + 1)) - 3 := by
  rw [poisson_increment, fair_expect]
  cases (ω (t + 1)) <;> norm_num [fair_bias, fair_cost]

theorem fair_increment_sq (t : ℕ) (ω : ℕ → Bool) : poisson_increment fair_kernel fair_bias t ω ^ 2 = 4 := by
  rw [fair_increment_eq]
  cases (ω (t + 1)) <;> norm_num [fair_cost]

theorem fair_one_step_moments (t : ℕ) :
    (∫ ω, fair_cost (ω (t + 1)) ∂fair_path_law) = 3 ∧
    variance (fun ω => fair_cost (ω (t + 1))) fair_path_law = 4 := by
  have hm : Measurable (fun ω : ℕ → Bool => fair_cost (ω (t + 1))) :=
    (measurable_of_countable fair_cost).comp (measurable_pi_apply (t + 1))
  have he : (∫ ω, fair_cost (ω (t + 1)) ∂fair_path_law) = 3 := by
    rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ => Bool)).le t)]
    have hcond : fair_path_law[(fun ω => fair_cost (ω (t + 1))) | Filtration.piLE t]
        =ᵐ[fair_path_law] fun ω => fair_kernel.expect fair_cost (ω t) :=
      conditional_next fair_kernel false fair_cost t
    rw [integral_congr_ae hcond]
    norm_num [fair_expect, fair_cost]
  refine ⟨he, ?_⟩
  rw [variance_eq_integral hm.aemeasurable]
  simp_rw [he, ← fair_increment_eq, fair_increment_sq, integral_const]
  simp

theorem fair_total_ae (n : ℕ) :
    path_total fair_cost (n + 1) =ᵐ[fair_path_law]
      fun ω => (n + 1 : ℝ) * 3 - 2 + poisson_sum fair_kernel fair_bias n ω := by
  filter_upwards [path_law_initial fair_kernel false] with ω hω
  change (∑ t ∈ Finset.range (n + 1), fair_cost (ω t)) = _
  rw [Finset.sum_range_succ', hω]
  simp_rw [poisson_sum, running_sum, fair_increment_eq, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num [fair_cost]
  ring

private theorem fair_average_ae (n : ℕ) :
    path_average fair_cost (n + 1) =ᵐ[fair_path_law]
      fun ω => 3 - 2 / (n + 1 : ℝ) + poisson_sum fair_kernel fair_bias n ω / (n + 1 : ℝ) := by
  filter_upwards [fair_total_ae n] with ω hω
  rw [path_average, hω, Nat.cast_succ]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

/-- Math Workspace anchor: h-7363af3e45e21cd0

The first deterministic cost shifts the expected average by `-2 / (n + 1)`. -/
theorem fair_average_mean (n : ℕ) :
    (∫ ω, path_average fair_cost (n + 1) ω ∂fair_path_law) = 3 - 2 / (n + 1 : ℝ) := by
  have hi : Integrable (poisson_sum fair_kernel fair_bias n) fair_path_law :=
    integrable_poisson_sum fair_kernel fair_bias false n
  have hz : ∫ ω, poisson_sum fair_kernel fair_bias n ω ∂fair_path_law = 0 :=
    poisson_sum_mean_zero fair_kernel fair_bias false n
  rw [integral_congr_ae (fair_average_ae n), integral_add (integrable_const _) (hi.div_const _),
    integral_div, hz]
  simp

theorem fair_expected_average_via_poisson (n : ℕ) :
    (∫ ω, path_average fair_cost (n + 1) ω ∂fair_path_law) =
      fair_kernel.ledger fair_cost (n + 1) false / (n + 1 : ℝ) := by
  rw [fair_average_mean, fair_poisson_ledger]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

theorem fair_sum_second_moment (n : ℕ) :
    (∫ ω, poisson_sum fair_kernel fair_bias n ω ^ 2 ∂fair_path_law) = 4 * n := by
  rw [show fair_path_law = path_law fair_kernel false from rfl, poisson_sum_second_moment]
  simp_rw [fair_increment_sq, integral_const]
  simp [mul_comm]

/-- Math Workspace anchor: h-7363af3e45e21cd0

Only the `n` random costs after the first round contribute to the variance. -/
theorem fair_average_variance (n : ℕ) :
    variance (path_average fair_cost (n + 1)) fair_path_law = 4 * (n : ℝ) / (n + 1 : ℝ) ^ 2 := by
  have hm : Measurable (path_average fair_cost (n + 1)) := by
    have hf (t : ℕ) : Measurable (fun ω : ℕ → Bool => fair_cost (ω t)) :=
      (measurable_of_countable fair_cost).comp (measurable_pi_apply t)
    exact (Finset.measurable_fun_sum (Finset.range (n + 1)) (fun t _ => hf t)).div_const _
  rw [variance_eq_integral hm.aemeasurable]
  change (∫ ω, (path_average fair_cost (n + 1) ω -
    ∫ z, path_average fair_cost (n + 1) z ∂fair_path_law) ^ 2 ∂fair_path_law) = _
  rw [fair_average_mean]
  have heq : (fun ω => (path_average fair_cost (n + 1) ω - (3 - 2 / (n + 1 : ℝ))) ^ 2)
      =ᵐ[fair_path_law] fun ω => poisson_sum fair_kernel fair_bias n ω ^ 2 / (n + 1 : ℝ) ^ 2 := by
    filter_upwards [fair_average_ae n] with ω hω
    rw [hω, add_sub_cancel_left, div_pow]
  rw [integral_congr_ae heq, integral_div, fair_sum_second_moment]

theorem fair_average_bias_abs (n : ℕ) :
    |(∫ ω, path_average fair_cost (n + 1) ω ∂fair_path_law) - 3| = 2 / (n + 1 : ℝ) := by
  rw [fair_average_mean, show 3 - 2 / (n + 1 : ℝ) - 3 = -(2 / (n + 1 : ℝ)) by ring,
    abs_neg, abs_of_nonneg (by positivity)]

theorem fair_average_standard_deviation (n : ℕ) :
    Real.sqrt (variance (path_average fair_cost (n + 1)) fair_path_law) =
      2 * Real.sqrt (n : ℝ) / (n + 1 : ℝ) := by
  rw [fair_average_variance, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_sq (by positivity)]
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]

/-- Math Workspace anchor: h-7363af3e45e21cd0

The ratio of the standard deviation to the absolute bias is exactly `sqrt n`. -/
theorem fair_fluctuation_to_bias (n : ℕ) :
    Real.sqrt (variance (path_average fair_cost (n + 1)) fair_path_law) /
      |(∫ ω, path_average fair_cost (n + 1) ω ∂fair_path_law) - 3| = Real.sqrt (n : ℝ) := by
  rw [fair_average_standard_deviation, fair_average_bias_abs]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

theorem fair_fluctuation_to_bias_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (variance (path_average fair_cost (n + 1)) fair_path_law) /
      |(∫ ω, path_average fair_cost (n + 1) ω ∂fair_path_law) - 3|) atTop atTop := by
  simp only [fair_fluctuation_to_bias]
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem fair_normalized_standard_deviation_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (n + 1 : ℝ) *
      Real.sqrt (variance (path_average fair_cost (n + 1)) fair_path_law)) atTop (𝓝 2) := by
  have hr (n : ℕ) : Real.sqrt (n + 1 : ℝ) *
      Real.sqrt (variance (path_average fair_cost (n + 1)) fair_path_law) =
      2 * Real.sqrt ((n : ℝ) / (n + 1 : ℝ)) := by
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hs := congrArg (fun y : ℝ => 2 * Real.sqrt (n : ℝ) * y) (Real.sq_sqrt hp.le)
    rw [fair_average_standard_deviation, Real.sqrt_div (Nat.cast_nonneg n)]
    field_simp [hp.ne', (Real.sqrt_pos.2 hp).ne']
    nlinarith only [hs]
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 1) := by
    have he : (fun n : ℕ => (n : ℝ) / (n + 1 : ℝ)) =
        (fun n : ℕ => (1 : ℝ) - 1 / (n + 1 : ℝ)) := by
      funext n
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [he]
    simpa only [sub_zero] using tendsto_const_nhds.sub hv
  have ht := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hratio
  simp only [hr]
  simpa only [Function.comp_apply, Real.sqrt_one, mul_one] using ht.const_mul 2

end

end MathLibrary.StochasticControl.AverageCost.FairChain
