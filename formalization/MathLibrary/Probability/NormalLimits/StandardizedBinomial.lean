import MathLibrary.Probability.NormalLimits.BernoulliPhase
import MathLibrary.Probability.NormalLimits.CdfWeakEquivalence
import MathLibrary.Probability.DiscreteDistributions.BernoulliBinomial
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.WeakConvergence
open MathLibrary.Probability.ContinuousDistributions
open MathLibrary.Probability.DiscreteDistributions

/-- Center the count at its mean and divide by its standard deviation. -/
noncomputable def standardizedCount (p : ℝ) (n : ℕ) (k : Fin (n+1)) : ℝ :=
  (((k : ℕ) : ℝ)-n*p) / Real.sqrt (n*p*(1-p))

/-- A standardization of the actual finite binomial probability law. -/
noncomputable def standardizedBinomial (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((PMF.binomial p hp n).toMeasure).map (standardizedCount p n),
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩

private theorem centered_bernoulli_charFun {p : ℝ≥0} (hp : p ≤ 1) (d t : ℝ) :
    charFun ((PMF.bernoulli p hp).toMeasure.map (fun b => ((cond b (1 : ℝ) 0)-p)/d)) t =
      centeredBernoulliPhase p (t/d) := by
  have hpE : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
  rw [charFun_apply_real,
    integral_map Measurable.of_discrete.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    PMF.integral_eq_sum, Fintype.sum_bool]
  have hF : (PMF.bernoulli p hp false).toReal = 1-(p : ℝ) := by
    simp [PMF.bernoulli_apply, ENNReal.toReal_sub_of_le hpE ENNReal.one_ne_top]
  have hT : (PMF.bernoulli p hp true).toReal = (p : ℝ) := by
    simp [PMF.bernoulli_apply]
  rw [hF,hT]
  simp only [Bool.cond_false, Bool.cond_true, zero_sub, centeredBernoulliPhase]
  change ((p : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ↑((1-(p : ℝ))/d) * Complex.I) +
      (↑(1-(p : ℝ)) : ℂ) * Complex.exp ((t : ℂ) * ↑(-(p : ℝ)/d) * Complex.I) = _
  have hPos : (t : ℂ) * ↑((1-(p : ℝ))/d) * Complex.I =
      (↑((1-(p : ℝ))*(t/d)) : ℂ) * Complex.I := by
    push_cast
    ring
  have hNeg : (t : ℂ) * ↑(-(p : ℝ)/d) * Complex.I =
      (↑(-(p : ℝ)*(t/d)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hPos, hNeg, add_comm]

/-- The actual finite binomial law is the image of the sum over an independent Bernoulli product.
The standardized product law therefore has the centered characteristic factor raised to n. -/
theorem standardizedBinomial_charFun {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) (t : ℝ) :
    charFun (standardizedBinomial p hp n : Measure ℝ) t =
      centeredBernoulliPhase p (t/Real.sqrt (n*(p : ℝ)*(1-(p : ℝ)))) ^ n := by
  let ν := (PMF.bernoulli p hp).toMeasure
  let μ := Measure.pi (fun _ : Fin n => ν)
  let d := Real.sqrt (n*(p : ℝ)*(1-(p : ℝ)))
  let B (b : Bool) : ℝ := ((cond b (1 : ℝ) 0)-(p : ℝ))/d
  let g (i : Fin n) (w : Fin n → Bool) := B (w i)
  have hCount : μ.map (successCount (n := n)) = (PMF.binomial p hp n).toMeasure :=
    bernoulli_product_map_successCount hp n
  have hSum : (standardizedCount (p : ℝ) n) ∘ (successCount (n := n)) =
      (fun w => ∑ i, g i w) := by
    funext w
    have hBits : (((successCount w : ℕ) : ℝ)) = ∑ i, cond (w i) (1 : ℝ) 0 := by
      change ((Finset.univ.filter fun i ↦ w i = true).card : ℝ) = _
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      cases w i <;> simp
    change (((successCount w : ℕ) : ℝ)-n*(p : ℝ))/d = ∑ i, g i w
    rw [hBits]
    simp only [g, B, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_univ, Fintype.card_fin]
  have hInd : iIndepFun g μ := iIndepFun_pi (fun _ => (Measurable.of_discrete (f := B)).aemeasurable)
  have hMeas (i : Fin n) : AEMeasurable (g i) μ :=
    (Measurable.of_discrete (f := g i)).aemeasurable
  have hMarg (i : Fin n) : μ.map (g i) = ν.map B := by
    let hEval := measurePreserving_eval (fun _ : Fin n => ν) i
    change μ.map (B ∘ Function.eval i) = ν.map B
    rw [← Measure.map_map Measurable.of_discrete hEval.measurable, hEval.map_eq]
  change charFun ((PMF.binomial p hp n).toMeasure.map (standardizedCount (p : ℝ) n)) t =
    centeredBernoulliPhase p (t/d)^n
  rw [← hCount, Measure.map_map Measurable.of_discrete Measurable.of_discrete, hSum,
    hInd.charFun_map_fun_sum_eq_prod hMeas]
  simp only [Finset.prod_apply, hMarg]
  have hb : charFun (ν.map B) t = centeredBernoulliPhase p (t/d) := centered_bernoulli_charFun hp d t
  rw [hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

local notation "standardNormalLaw" =>
  (Subtype.mk (gaussianReal 0 1) (inferInstance : IsProbabilityMeasure (gaussianReal 0 1)) : ProbabilityMeasure ℝ)

theorem standardNormal_cdf_continuous : Continuous (cdf (standardNormalLaw : Measure ℝ)) := by
  letI := noAtoms_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (by norm_num)
  rw [continuous_iff_continuousAt]
  intro x
  change ContinuousAt (cdf (gaussianReal 0 1)) x
  exact (cdf_continuousAt_iff_no_point_mass _ _).mpr (measure_singleton _)

/-- The exact finite binomial laws have a standard normal limit whenever the count variances
diverge. Different sample sizes need not share a probability space. -/
theorem standardizedBinomial_cdf_limit (p : ℕ → ℝ≥0)
    (hp : ∀ n, p n ≤ 1) (hVar : Tendsto
      (fun n : ℕ => (n : ℝ)*(p n : ℝ)*(1-(p n : ℝ))) atTop atTop) :
    CdfConverges (fun n => standardizedBinomial (p n) (hp n) n)
      atTop standardNormalLaw := by
  apply cdfConverges_of_weak
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have hInterior : ∀ᶠ n in atTop, (p n : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hVar.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hLower : 0 ≤ (p n : ℝ) := NNReal.coe_nonneg _
    have hUpper : (p n : ℝ) ≤ 1 := by exact_mod_cast hp n
    change 0 < (n : ℝ)*(p n : ℝ)*(1-(p n : ℝ)) at hn
    constructor
    · by_contra! hx
      have he := le_antisymm hx hLower
      simp [he] at hn
    · by_contra! hx
      have he := le_antisymm hUpper hx
      simp [he] at hn
  have h := centeredBernoulliPhase_tendsto_pow hInterior hVar t
  simp only [standardizedBinomial_charFun]
  have hN : charFun (gaussianReal 0 1) t = Complex.exp (↑(-(t^2/2) : ℝ)) := by
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    ring
  change Tendsto (fun n => centeredBernoulliPhase (p n) (t/Real.sqrt ((n : ℝ)*(p n : ℝ)*(1-(p n : ℝ)))) ^ n)
    atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rw [hN]
  exact h

/-- For a fixed interior parameter the standardized CDF converges at every real threshold. -/
theorem standardizedBinomial_fixed_limit {p : ℝ≥0} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    let laws := fun n : ℕ => standardizedBinomial p (by exact_mod_cast hp.2.le) n
    CdfConverges laws atTop standardNormalLaw ∧
      ∀ t : ℝ, Tendsto (fun n => cdf (laws n : Measure ℝ) t) atTop
        (𝓝 (cdf (standardNormalLaw : Measure ℝ) t)) := by
  have hCoeff : 0 < (p : ℝ)*(1-(p : ℝ)) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hVar : Tendsto (fun n : ℕ => (n : ℝ)*(p : ℝ)*(1-(p : ℝ))) atTop atTop := by
    have he (n : ℕ) : (p : ℝ)*(1-(p : ℝ))*(n : ℝ) = (n : ℝ)*(p : ℝ)*(1-(p : ℝ)) := by ring
    simpa only [he] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hCoeff
  have h := standardizedBinomial_cdf_limit (fun _ => p) (fun _ => by exact_mod_cast hp.2.le) hVar
  exact ⟨h, fun t => h t standardNormal_cdf_continuous.continuousAt⟩

end MathLibrary.Probability.NormalLimits
