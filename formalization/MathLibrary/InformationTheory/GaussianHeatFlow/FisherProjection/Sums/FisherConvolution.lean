import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.Sums.ScaledMixture

/-!
# The convolution mixture and the reciprocal scalar Fisher inequality
-/

open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Filter Set

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

namespace RealGaussianMixture

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ)

def convolve (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ) : RealGaussianMixture (ι × κ) where
  weight k := P.weight k.1 * Q.weight k.2
  mean k := P.mean k.1 + Q.mean k.2
  variance k := P.variance k.1 + Q.variance k.2
  weight_pos k := mul_pos (P.weight_pos _) (Q.weight_pos _)
  weight_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Q.weight_sum, mul_one, P.weight_sum]
  variance_pos k := add_pos (P.variance_pos _) (Q.variance_pos _)

omit [Fintype ι] in
private theorem finset_sum_conv_left (A : ι → Measure ℝ) (B : Measure ℝ)
    [∀ i, IsFiniteMeasure (A i)] [IsFiniteMeasure B] (s : Finset ι) :
    (∑ i ∈ s, A i) ∗ B = ∑ i ∈ s, A i ∗ B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_conv, ih]

omit [Fintype κ] in
private theorem conv_finset_sum_right (A : Measure ℝ) (B : κ → Measure ℝ)
    [IsFiniteMeasure A] [∀ j, IsFiniteMeasure (B j)] (s : Finset κ) :
    A ∗ (∑ j ∈ s, B j) = ∑ j ∈ s, A ∗ B j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Measure.conv_add, ih]

theorem convolve_law : (P.convolve Q).law 0 = P.law 0 ∗ Q.law 0 := by
  let A (i : ι) := (P.weight i : ℝ≥0∞) • gaussianReal (P.mean i) (P.variance i+0).toNNReal
  let B (j : κ) := (Q.weight j : ℝ≥0∞) • gaussianReal (Q.mean j) (Q.variance j+0).toNNReal
  letI (i : ι) : IsFiniteMeasure (A i) := by
    constructor
    change ((P.weight i : ℝ≥0∞) • gaussianReal (P.mean i) (P.variance i+0).toNNReal) univ < ⊤
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.coe_lt_top]
  letI (j : κ) : IsFiniteMeasure (B j) := by
    constructor
    change ((Q.weight j : ℝ≥0∞) • gaussianReal (Q.mean j) (Q.variance j+0).toNNReal) univ < ⊤
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.coe_lt_top]
  change _ = (∑ i,A i) ∗ (∑ j,B j)
  rw [law, Fintype.sum_prod_type, finset_sum_conv_left, Finset.sum_congr rfl (fun i _ => conv_finset_sum_right _ _ _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold A B
  rw [Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, gaussianReal_conv_gaussianReal]
  simp only [convolve, add_zero, ENNReal.coe_mul]
  rw [Real.toNNReal_add (P.variance_pos i).le (Q.variance_pos j).le]

/-- A continuous, nonnegative Lebesgue density is determined pointwise
by its probability measure. -/
theorem eq_continuous_densities {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h : (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) =
      volume.withDensity (fun x => ENNReal.ofReal (g x))) : f = g := by
  have hmF : Measurable (fun x => ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf.measurable
  have hmG : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg.measurable
  have hF := Measure.rnDeriv_withDensity (volume : Measure ℝ) hmF
  have hG := Measure.rnDeriv_withDensity (volume : Measure ℝ) hmG
  rw [h] at hF
  have hAE : f =ᵐ[(volume : Measure ℝ)] g := by
    filter_upwards [hF.symm.trans hG] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hf0 x) (hg0 x)).mp hx
  funext x
  by_contra hn
  have hOpen : IsOpen {z | f z ≠ g z} := (isClosed_eq hf hg).isOpen_compl
  exact hOpen.measure_ne_zero (volume : Measure ℝ) ⟨x,hn⟩ (ae_iff.mp hAE)

theorem sumDensity_eq_convolve : P.sumDensity Q = (P.convolve Q).density 0 := by
  let R := P.convolve Q
  apply eq_continuous_densities (P.continuous_sumDensity Q) (R.continuous_density 0)
    (fun x => (P.sumDensity_pos Q x).le) (fun x => (R.density_pos (R.validAt_of_nonneg le_rfl) x).le)
  exact (P.sumLaw_withDensity Q).symm.trans
    ((P.convolve_law Q).symm.trans (R.law_withDensity (R.validAt_of_nonneg le_rfl)))

theorem sum_fisher_pos : 0 < scalarFisher (P.sumDensity Q) := by
  rw [P.sumDensity_eq_convolve Q]
  let R := P.convolve Q
  have h0 := R.validAt_of_nonneg (t := 0) le_rfl
  exact (div_pos zero_lt_one (R.law_centered_second_pos h0 0)).trans_le
    (R.scalar_fisher_lower_bound h0 0)

theorem fisher_pos : 0 < scalarFisher (P.density 0) := by
  have h0 := P.validAt_of_nonneg (t := 0) le_rfl
  exact (div_pos zero_lt_one (P.law_centered_second_pos h0 0)).trans_le (P.scalar_fisher_lower_bound h0 0)

theorem reciprocal_weighted_fisher_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a^2/scalarFisher (P.density 0) + b^2/scalarFisher (Q.density 0) ≤
      1/scalarFisher (P.weightedSumDensity Q a b ha hb) := by
  let p := scalarFisher (P.density 0)
  let q := scalarFisher (Q.density 0)
  let j := scalarFisher (P.weightedSumDensity Q a b ha hb)
  let k := a^2/p + b^2/q
  have hp : 0 < p := P.fisher_pos
  have hq : 0 < q := Q.fisher_pos
  have hj : 0 < j := (P.scaled a ha).sum_fisher_pos (Q.scaled b hb)
  have hk : 0 < k := by unfold k; positivity
  have he : (a/p/k)*a + (b/q/k)*b = 1 := by
    calc
      _ = (a^2/p+b^2/q)/k := by ring
      _ = 1 := div_self hk.ne'
  have hOpt : (a/p/k)^2*p + (b/q/k)^2*q = 1/k := by
    calc
      _ = k/k^2 := by unfold k; field_simp [hp.ne',hq.ne',hk.ne']
      _ = 1/k := by field_simp [hk.ne']
  have hBound : j ≤ (a/p/k)^2*p + (b/q/k)^2*q :=
    P.weighted_fisher_upper Q a b ha hb _ _ he
  rw [hOpt] at hBound
  exact (le_div_iff₀ hj).mpr (by
    have h := (le_div_iff₀ hk).mp hBound
    linarith only [h, mul_comm j k])

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
