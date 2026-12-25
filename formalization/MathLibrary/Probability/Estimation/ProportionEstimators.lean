import MathLibrary.Probability.Estimation.SampleMoments
import MathLibrary.Probability.DiscreteDistributions.BernoulliBinomial

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.Estimation

open MathLibrary.Probability.DiscreteDistributions

noncomputable section

/-- The count law obtained by pushing forward independent Bernoulli observations. -/
def bernoulliCountLaw {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) : Measure (Fin (n + 1)) :=
  (PMF.binomial p hp n).toMeasure

instance {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) : IsProbabilityMeasure (bernoulliCountLaw hp n) :=
  PMF.toMeasure.isProbabilityMeasure _

def rawProportion (n : ℕ) (k : Fin (n + 1)) : ℝ := (k.val : ℝ) / (n : ℝ)

def smoothedProportion (n : ℕ) (k : Fin (n + 1)) : ℝ := ((k.val : ℝ) + 1) / ((n : ℝ) + 2)

/-- Smoothing mixes the empirical fraction with one half using the stated sample-size weights. -/
theorem smoothedProportion_eq_mixture {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    smoothedProportion n k = (n : ℝ) / ((n : ℝ) + 2) * rawProportion n k +
      2 / ((n : ℝ) + 2) * (1/2 : ℝ) := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold smoothedProportion rawProportion
  field_simp

/-- The affine mean and variance of a binomial count are computed under the actual sampling law. -/
theorem binomial_affine_moments {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) (a b : ℝ) :
    let law := bernoulliCountLaw hp n
    let T := fun k : Fin (n + 1) => a * (k.val : ℝ) + b
    (∫ k, T k ∂law) = a * ((n : ℝ) * (p : ℝ)) + b ∧
      Var[T; law] = a ^ 2 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  dsimp only
  obtain ⟨hm, hv⟩ := binomial_count_moments hp n
  dsimp only at hm hv
  let C : Fin (n + 1) → ℝ := fun k => (k.val : ℝ)
  let law := bernoulliCountLaw hp n
  have hMeas : Measurable (fun k => a * C k) := Measurable.of_discrete
  constructor
  · change (∫ k, a * C k + b ∂law) = _
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    exact congrArg (fun q : ℝ => a * q + b) hm
  · change Var[fun k => a * C k + b; law] = _
    rw [variance_add_const hMeas.aestronglyMeasurable, variance_const_mul]
    exact congrArg (fun q : ℝ => a ^ 2 * q) hv

/-- Bias, variance and MSE of the empirical proportion, for positive sample size. -/
theorem rawProportion_risk {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    let law := bernoulliCountLaw hp n
    let T := rawProportion n
    estimatorBias law T (p : ℝ) = 0 ∧
      Var[T; law] = (p : ℝ) * (1 - (p : ℝ)) / (n : ℝ) ∧
      estimatorMSE law T (p : ℝ) = (p : ℝ) * (1 - (p : ℝ)) / (n : ℝ) := by
  dsimp only
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hT : rawProportion n = fun k => (n : ℝ)⁻¹ * (k.val : ℝ) + 0 := by
    funext k
    simp [rawProportion, div_eq_inv_mul]
  obtain ⟨hm, hv⟩ := binomial_affine_moments hp n (n : ℝ)⁻¹ 0
  dsimp only at hm hv
  rw [← hT] at hm hv
  have hb : estimatorBias (bernoulliCountLaw hp n) (rawProportion n) (p : ℝ) = 0 := by
    unfold estimatorBias
    rw [hm]
    field_simp
    ring
  have hv' : Var[rawProportion n; bernoulliCountLaw hp n] = (p : ℝ) * (1 - (p : ℝ)) / (n : ℝ) := by
    rw [hv]
    field_simp
  refine ⟨hb,hv',?_⟩
  rw [estimatorMSE_eq_variance_add_bias_sq _ _ _ MemLp.of_discrete, hv', hb]
  ring

/-- Bias, variance and MSE after recording one artificial zero and one artificial success. -/
theorem smoothedProportion_risk {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    let law := bernoulliCountLaw hp n
    let T := smoothedProportion n
    estimatorBias law T (p : ℝ) = (1 - 2 * (p : ℝ)) / ((n : ℝ) + 2) ∧
      Var[T; law] = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / ((n : ℝ) + 2) ^ 2 ∧
      estimatorMSE law T (p : ℝ) =
        ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + (1 - 2 * (p : ℝ)) ^ 2) / ((n : ℝ) + 2) ^ 2 := by
  dsimp only
  have hN : (n : ℝ) + 2 ≠ 0 := by positivity
  have hT : smoothedProportion n = fun k => ((n : ℝ) + 2)⁻¹ * (k.val : ℝ) + ((n : ℝ) + 2)⁻¹ := by
    funext k
    rw [smoothedProportion, div_eq_inv_mul]
    ring
  obtain ⟨hm, hv⟩ := binomial_affine_moments hp n (((n : ℝ) + 2)⁻¹) (((n : ℝ) + 2)⁻¹)
  dsimp only at hm hv
  rw [← hT] at hm hv
  have hb : estimatorBias (bernoulliCountLaw hp n) (smoothedProportion n) (p : ℝ) =
      (1 - 2 * (p : ℝ)) / ((n : ℝ) + 2) := by
    unfold estimatorBias
    rw [hm]
    field_simp
    ring
  have hv' : Var[smoothedProportion n; bernoulliCountLaw hp n] =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / ((n : ℝ) + 2) ^ 2 := by
    rw [hv]
    field_simp
  refine ⟨hb,hv',?_⟩
  rw [estimatorMSE_eq_variance_add_bias_sq _ _ _ MemLp.of_discrete, hv', hb]
  field_simp

private theorem quarter_le_one : (1/4 : ℝ≥0) ≤ 1 := by
  change (1/4 : ℝ) ≤ 1
  norm_num

/-- The text's numerical example and the constant smoothed risk at sample size four. -/
theorem fourProportion_risks :
    rawProportion 4 0 = 0 ∧ smoothedProportion 4 0 = 1/6 ∧
      let p : ℝ≥0 := 1/4
      let law := bernoulliCountLaw (p := p) quarter_le_one 4
      estimatorMSE law (rawProportion 4) (p : ℝ) = 3/64 ∧
      Var[smoothedProportion 4; law] = 1/48 ∧
      estimatorBias law (smoothedProportion 4) (p : ℝ) = 1/12 ∧
      estimatorMSE law (smoothedProportion 4) (p : ℝ) = 1/36 ∧ (1/36 : ℝ) < 3/64 := by
  dsimp only
  have hRaw := (rawProportion_risk (p := 1/4) quarter_le_one (n := 4) (by decide)).2.2
  obtain ⟨hBias, hVar, hMse⟩ := smoothedProportion_risk (p := 1/4) quarter_le_one 4
  exact ⟨by norm_num [rawProportion], by norm_num [smoothedProportion], hRaw.trans (by norm_num),
    hVar.trans (by norm_num), hBias.trans (by norm_num), hMse.trans (by norm_num), by norm_num⟩

theorem fourSmoothedProportion_risk_constant {p : ℝ≥0} (hp : p ≤ 1) :
    estimatorMSE (bernoulliCountLaw hp 4) (smoothedProportion 4) (p : ℝ) = 1 / 36 := by
  rw [(smoothedProportion_risk hp 4).2.2]
  norm_num
  ring

theorem smoothedProportion_endpoint_values (n : ℕ) :
    smoothedProportion n 0 = 1 / ((n : ℝ) + 2) ∧
      smoothedProportion n (Fin.last n) = 1 - 1 / ((n : ℝ) + 2) := by
  constructor
  · simp [smoothedProportion]
  · simp only [smoothedProportion, Fin.val_last]
    field_simp
    ring

/-- For the zero and one success parameters, the raw estimator is exact and smoothing has
positive squared error. -/
theorem endpointProportion_risks {n : ℕ} (hn : 0 < n) :
    let μ₀ := bernoulliCountLaw (p := 0) (by norm_num) n
    let μ₁ := bernoulliCountLaw (p := 1) le_rfl n
    μ₀ {0} = 1 ∧ μ₁ {Fin.last n} = 1 ∧
      rawProportion n 0 = 0 ∧ rawProportion n (Fin.last n) = 1 ∧
      estimatorMSE μ₀ (rawProportion n) 0 = 0 ∧ estimatorMSE μ₁ (rawProportion n) 1 = 0 ∧
      estimatorMSE μ₀ (smoothedProportion n) 0 = 1 / ((n : ℝ) + 2) ^ 2 ∧
      estimatorMSE μ₁ (smoothedProportion n) 1 = 1 / ((n : ℝ) + 2) ^ 2 := by
  dsimp only
  obtain ⟨h0, h1, _⟩ := binomial_degenerate_counts n
  refine ⟨h0,h1,?_,?_,?_,?_,?_,?_⟩
  · simp [rawProportion]
  · simp [rawProportion, Nat.cast_ne_zero.mpr hn.ne']
  · simpa using (rawProportion_risk (p := 0) (by norm_num) hn).2.2
  · simpa using (rawProportion_risk (p := 1) le_rfl hn).2.2
  · simpa using (smoothedProportion_risk (p := 0) (by norm_num) n).2.2
  · simpa [show (1 : ℝ) - 2 = -1 by norm_num] using (smoothedProportion_risk (p := 1) le_rfl n).2.2

end

end MathLibrary.Probability.Estimation
