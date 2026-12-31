import MathLibrary.StochasticControl.ExponentialRiskSmallParameter
import MathLibrary.StochasticControl.ExponentialRiskWorstCase
import MathLibrary.StochasticControl.MarkovPath
import MathLibrary.StochasticControl.DiscountedPolicies

/-! Policy-uniform small-risk limit and the two-point cost example. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

noncomputable section

open AverageCost.MarkovPath (row_measure integral_row_measure)

theorem finite_certaintyEquivalent_expansion {A : Type*} [Fintype A] (p : Distribution A)
    (f : A → ℝ) {B θ : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (hθ : 0 < θ) (ht : θ * B ≤ 1 / 4) :
    (let v := p.mean (fun x => f x ^ 2) - p.mean f ^ 2
     |certaintyEquivalent p θ f - p.mean f - θ / 2 * v| ≤ 24 * B ^ 3 * θ ^ 2 ∧
       0 ≤ v ∧ v ≤ B ^ 2) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let μ := row_measure p
  have hm : AEMeasurable f μ := measurable_from_top.aemeasurable
  have hb : ∀ᵐ x ∂μ, |f x| ≤ B := ae_of_all μ hf
  have hLp : MemLp f 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs] using hb)
  have hvar : variance f μ = p.mean (fun x => f x ^ 2) - p.mean f ^ 2 := by
    rw [variance_eq_sub hLp]
    change (∫ x, f x ^ 2 ∂row_measure p) - (∫ x, f x ∂row_measure p) ^ 2 = _
    rw [integral_row_measure, integral_row_measure]
  have hexp := bounded_certaintyEquivalent_expansion (μ := μ) f hm hB hb hθ ht
  have hv₀ : 0 ≤ variance f μ := variance_nonneg _ _
  have hv := variance_le_bound_sq (μ := μ) f hm hb
  change |Real.log (∫ x, Real.exp (θ * f x) ∂row_measure p) / θ -
    (∫ x, f x ∂row_measure p) - θ / 2 * variance f μ| ≤ _ at hexp
  rw [integral_row_measure, integral_row_measure, hvar] at hexp
  rw [hvar] at hv₀ hv
  exact ⟨hexp, hv₀, hv⟩

universe u v
variable {S : Type u} [Fintype S]

@[implicit_reducible]
private def trajectoryFintype : (ms : List (Stage.{u, v} S)) → (x : S) → Fintype (Trajectory ms x)
  | [], _ => inferInstanceAs (Fintype PUnit)
  | m :: ms, x =>
    letI (y : S) : Fintype (Trajectory ms y) := trajectoryFintype ms y
    inferInstanceAs (Fintype (Σ _ : m.Action x, Σ y : S, Trajectory ms y))

attribute [local instance] trajectoryFintype

private theorem trajectory_sum_eq_fintype (ms : List (Stage.{u, v} S)) (x : S)
    (f : Trajectory ms x → ℝ) : Trajectory.sum ms x f = ∑ h, f h := by
  induction ms generalizing x with
  | nil =>
    change f PUnit.unit = ∑ h : PUnit, f h
    simp
  | cons m ms ih =>
    letI (y : S) : Fintype (Trajectory ms y) := trajectoryFintype ms y
    change (∑ a : m.Action x, ∑ y, Trajectory.sum ms y (fun h => f ⟨a, y, h⟩)) =
      ∑ h : (Σ _ : m.Action x, Σ y : S, Trajectory ms y), f h
    simp only [Fintype.sum_sigma, ih]

private def historyLaw {ms : List (Stage.{u, v} S)} {x : S} (p : PolicyTree ms x) :
    Distribution (Trajectory ms x) where
  weight := p.weight
  nonneg := p.weight_nonneg
  sum_eq_one := by rw [← trajectory_sum_eq_fintype, p.weight_sum]

private theorem historyLaw_mean {ms : List (Stage.{u, v} S)} {x : S} (p : PolicyTree ms x)
    (f : Trajectory ms x → ℝ) : (historyLaw p).mean f = p.expect f := by
  rw [p.expect_eq_weighted_sum, trajectory_sum_eq_fintype]
  rfl

variable [Nonempty S]

private def totalCostBound (g : S → ℝ) (ms : List (Stage.{u, v} S)) : ℝ :=
  Discounted.sup_norm g + (ms.map Discounted.max_cost).sum

private theorem totalCostBound_nonneg (g : S → ℝ) (ms : List (Stage.{u, v} S)) :
    0 ≤ totalCostBound g ms := by
  induction ms with
  | nil => simpa [totalCostBound] using Discounted.sup_norm_nonneg g
  | cons m ms ih =>
    simpa only [totalCostBound, List.map_cons, List.sum_cons, add_left_comm] using
      add_nonneg (Discounted.max_cost_nonneg m) ih

private theorem totalCostBound_drop_le (g : S → ℝ) (ms : List (Stage.{u, v} S)) (n : ℕ) :
    totalCostBound g (ms.drop n) ≤ totalCostBound g ms := by
  induction n generalizing ms with
  | zero => rfl
  | succ n ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      rw [List.drop_succ_cons]
      refine (ih ms).trans ?_
      simp only [totalCostBound, List.map_cons, List.sum_cons]
      linarith only [Discounted.max_cost_nonneg m]

private theorem abs_totalCost_le_bound (g : S → ℝ) (ms : List (Stage.{u, v} S)) (x : S)
    (h : Trajectory ms x) : |Trajectory.total_cost g ms x h| ≤ totalCostBound g ms := by
  induction ms generalizing x with
  | nil => simpa [totalCostBound, Trajectory.total_cost] using Discounted.abs_le_sup_norm g x
  | cons m ms ih =>
    have hb := add_le_add (Discounted.abs_cost_le_max m x h.1) (ih h.2.1 h.2.2)
    simpa only [Trajectory.total_cost, totalCostBound, List.map_cons, List.sum_cons, add_left_comm] using
      (abs_add_le _ _).trans hb

private theorem pathCertaintyEquivalent_bound (g : S → ℝ) {ms : List (Stage.{u, v} S)} {x : S}
    (p : PolicyTree ms x) {B θ : ℝ} (hB : totalCostBound g ms ≤ B)
    (hθ : 0 < θ) (ht : θ * B ≤ 1 / 4) :
    |pathCertaintyEquivalent θ g p - p.expected_cost g| ≤
      θ / 2 * B ^ 2 + 24 * B ^ 3 * θ ^ 2 := by
  let f := Trajectory.total_cost g ms x
  have hs := finite_certaintyEquivalent_expansion (historyLaw p) f
    ((totalCostBound_nonneg g ms).trans hB) (fun h => (abs_totalCost_le_bound g ms x h).trans hB) hθ ht
  let v := (historyLaw p).mean (fun h => f h ^ 2) - (historyLaw p).mean f ^ 2
  change |certaintyEquivalent (historyLaw p) θ f - (historyLaw p).mean f - θ / 2 * v| ≤
    24 * B ^ 3 * θ ^ 2 ∧ 0 ≤ v ∧ v ≤ B ^ 2 at hs
  have hmean : (historyLaw p).mean f = p.expected_cost g := historyLaw_mean p f
  have hce : certaintyEquivalent (historyLaw p) θ f = pathCertaintyEquivalent θ g p := by
    rw [certaintyEquivalent, exponentialMoment, historyLaw_mean, pathCertaintyEquivalent, pathMoment]
  rw [hce, hmean] at hs
  have he : |θ / 2 * v| ≤ θ / 2 * B ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hs.2.1)]
    exact mul_le_mul_of_nonneg_left hs.2.2 (by positivity)
  rw [show pathCertaintyEquivalent θ g p - p.expected_cost g =
    (pathCertaintyEquivalent θ g p - p.expected_cost g - θ / 2 * v) + θ / 2 * v by ring]
  exact (abs_add_le _ _).trans ((add_le_add hs.1 he).trans_eq (add_comm _ _))

/-- Math Workspace anchor: h-1f86843b277c804f

The same small-risk error estimate applies to every stage and initial state of the finite horizon. -/
theorem riskValue_expectedValue_bound (g : S → ℝ) (ms : List (Stage.{u, v} S)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : ℝ, 0 < θ → θ * B ≤ 1 / 4 → ∀ (n : ℕ) (x : S),
      |riskValue θ g (ms.drop n) x - value g (ms.drop n) x| ≤
        θ / 2 * B ^ 2 + 24 * B ^ 3 * θ ^ 2 := by
  let B := totalCostBound g ms
  refine ⟨B, totalCostBound_nonneg g ms, fun θ hθ ht n x => ?_⟩
  have hordinary := (finite_horizon_bellman g ms).1 n x
  obtain ⟨p, _, hrisk⟩ := riskValue_optimal hθ g (ms.drop n)
  obtain ⟨q, hq⟩ := hordinary.1
  have hple := hordinary.2 (show (p.to_tree x).expected_cost g ∈ _ from ⟨p.to_tree x, rfl⟩)
  have hqle := (hrisk x).2.2 (show pathCertaintyEquivalent θ g q ∈ _ from ⟨q, rfl⟩)
  have htail := totalCostBound_drop_le g ms n
  have hp := pathCertaintyEquivalent_bound g (p.to_tree x) htail hθ ht
  have hq' := pathCertaintyEquivalent_bound g q htail hθ ht
  rw [(hrisk x).1] at hp
  change q.expected_cost g = _ at hq
  rw [hq] at hq'
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1, hple],
    by linarith only [(abs_le.mp hq').2, hqle]⟩

/-- Math Workspace anchor: h-1f86843b277c804f

The actual risk optimum tends to the actual expected-cost optimum as positive risk tends to zero. -/
theorem riskValue_tendsto_expectedValue (g : S → ℝ) (ms : List (Stage.{u, v} S)) (x : S) :
    Tendsto (fun θ => riskValue θ g ms x) (𝓝[Set.Ioi 0] 0) (𝓝 (value g ms x)) := by
  obtain ⟨B, _, hB⟩ := riskValue_expectedValue_bound g ms
  have hpol : Continuous (fun θ : ℝ => θ / 2 * B ^ 2 + 24 * B ^ 3 * θ ^ 2) := by fun_prop
  have hlim : Tendsto (fun θ : ℝ => θ / 2 * B ^ 2 + 24 * B ^ 3 * θ ^ 2)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hc := hpol.continuousAt (x := 0)
    change Tendsto _ (𝓝 0) (𝓝 ((0 : ℝ) / 2 * B ^ 2 + 24 * B ^ 3 * 0 ^ 2)) at hc
    norm_num at hc
    exact hc.mono_left nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlt := (Metric.tendsto_nhds.mp hlim ε hε)
  have hsmall : ∀ᶠ θ : ℝ in 𝓝[Set.Ioi 0] 0, θ * B < 1 / 4 := by
    have hc : Continuous (fun θ : ℝ => θ * B) := by fun_prop
    have h := hc.continuousAt (x := 0)
    exact (h.eventually_lt continuousAt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall, hlt] with θ hθ ht he
  rw [Real.dist_eq] at he ⊢
  have hb := (hB θ hθ ht.le 0 x).trans_lt ((le_abs_self _).trans_lt (by simpa only [sub_zero] using he))
  simpa only [List.drop_zero] using hb

def bernoulliTwoCost (b : Bool) : ℝ := if b then 2 else 0

/-- Math Workspace anchor: h-c9cd012f5835a8cc

The original Bernoulli law has the claimed log-exponential closed form. -/
theorem bernoulli_two_certaintyEquivalent {p θ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    certaintyEquivalent (Distribution.bernoulli p hp₀.le hp₁.le) θ bernoulliTwoCost =
      Real.log (1 - p + p * Real.exp (2 * θ)) / θ := by
  simp only [certaintyEquivalent, exponentialMoment, Distribution.mean_bernoulli, bernoulliTwoCost,
    Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
  rw [mul_comm θ 2]

/-- Math Workspace anchor: h-c9cd012f5835a8cc

The two-point law has mean twice the success probability and variance four times its Bernoulli variance. -/
theorem bernoulli_two_moments {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    let d := Distribution.bernoulli p hp₀.le hp₁.le
    d.mean bernoulliTwoCost = 2 * p ∧
      (d.mean fun b => bernoulliTwoCost b ^ 2) - d.mean bernoulliTwoCost ^ 2 = 4 * p * (1 - p) := by
  dsimp only
  have hm : (Distribution.bernoulli p hp₀.le hp₁.le).mean bernoulliTwoCost = 2 * p := by
    simp [Distribution.mean_bernoulli, bernoulliTwoCost, mul_comm]
  refine ⟨hm, ?_⟩
  rw [hm, Distribution.mean_bernoulli]
  norm_num [bernoulliTwoCost]
  ring

/-- Math Workspace anchor: h-c9cd012f5835a8cc

The first-order correction is the stated coefficient with a uniform quadratic remainder. -/
theorem bernoulli_two_smallParameter {p θ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hθ : 0 < θ) (ht : θ ≤ 1 / 8) :
    |Real.log (1 - p + p * Real.exp (2 * θ)) / θ - 2 * p - 2 * θ * p * (1 - p)| ≤
      192 * θ ^ 2 := by
  let d := Distribution.bernoulli p hp₀.le hp₁.le
  have hf (b : Bool) : |bernoulliTwoCost b| ≤ (2 : ℝ) := by cases b <;> norm_num [bernoulliTwoCost]
  have h := (finite_certaintyEquivalent_expansion d bernoulliTwoCost (B := 2) (by norm_num) hf hθ
    (by linarith only [ht])).1
  have hmv := bernoulli_two_moments hp₀ hp₁
  change d.mean bernoulliTwoCost = 2 * p ∧
    (d.mean fun b => bernoulliTwoCost b ^ 2) - d.mean bernoulliTwoCost ^ 2 = 4 * p * (1 - p) at hmv
  rw [bernoulli_two_certaintyEquivalent hp₀ hp₁, hmv.2, hmv.1] at h
  rw [show θ / 2 * (4 * p * (1 - p)) = 2 * θ * p * (1 - p) by ring] at h
  norm_num at h
  exact h

/-- Math Workspace anchor: h-c9cd012f5835a8cc

Positive mass at two makes two the large-risk limit. -/
theorem bernoulli_two_largeParameter {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Tendsto (fun θ : ℝ => Real.log (1 - p + p * Real.exp (2 * θ)) / θ) atTop (𝓝 2) := by
  let d := Distribution.bernoulli p hp₀.le hp₁.le
  let δ := min p (1 - p)
  have hδ : 0 < δ := lt_min hp₀ (sub_pos.mpr hp₁)
  have hbound (b : Bool) (_ : 0 < d.weight b) : δ ≤ d.weight b := by
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hmax : supportMaximum d bernoulliTwoCost = 2 := by
    apply le_antisymm
    · apply (supportMaximum_le_iff d bernoulliTwoCost 2).mpr
      intro b _
      cases b <;> norm_num [bernoulliTwoCost]
    · unfold supportMaximum
      exact Finset.le_sup' bernoulliTwoCost (Finset.mem_filter.mpr ⟨Finset.mem_univ true, hp₀⟩)
  have hlimit : Tendsto (fun θ : ℝ => 2 + Real.log δ / θ) atTop (𝓝 2) := by
    have h := tendsto_inv_atTop_zero.const_mul (Real.log δ)
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimit tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    have h := (certaintyEquivalent_support_gap d hθ hδ hbound bernoulliTwoCost).1
    rwa [hmax, bernoulli_two_certaintyEquivalent hp₀ hp₁] at h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    have h := (certaintyEquivalent_support_gap d hθ hδ hbound bernoulliTwoCost).2
    rwa [hmax, bernoulli_two_certaintyEquivalent hp₀ hp₁] at h

end

end MathLibrary.StochasticControl.ExponentialRisk
