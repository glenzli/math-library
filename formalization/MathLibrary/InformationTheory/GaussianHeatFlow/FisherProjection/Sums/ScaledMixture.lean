import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.Sums.FisherSumBound

/-!
# Positive gains on scalar Gaussian mixtures
-/

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory
open Classical MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

theorem normalDensity_dilate (m v x a : ℝ) (hv : 0 < v) (ha : 0 < a) :
    normalDensity (a*m) (a^2*v) (a*x) = normalDensity m v x / a := by
  have hV : 2 * Real.pi * (a^2*v) = a^2 * (2 * Real.pi * v) := by ring
  have he : -(a*x-a*m)^2/(2*(a^2*v)) = -(x-m)^2/(2*v) := by
    field_simp [ha.ne', hv.ne']
  unfold normalDensity
  rw [hV, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha, he, mul_inv_rev]
  ring

namespace RealGaussianMixture

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ)

def scaled (a : ℝ) (ha : 0 < a) : RealGaussianMixture ι where
  weight := P.weight
  mean i := a * P.mean i
  variance i := a^2 * P.variance i
  weight_pos := P.weight_pos
  weight_sum := P.weight_sum
  variance_pos i := mul_pos (sq_pos_of_pos ha) (P.variance_pos i)

theorem scaled_law (a : ℝ) (ha : 0 < a) :
    (P.scaled a ha).law 0 = (P.law 0).map (fun x => a*x) := by
  let A (i : ι) := (P.weight i : ℝ≥0∞) • gaussianReal (P.mean i) (P.variance i+0).toNNReal
  have hm : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  have hMap (S : Finset ι) :
      (∑ i ∈ S, A i).map (fun x => a*x) = ∑ i ∈ S, (A i).map (fun x => a*x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hIS ih =>
      rw [Finset.sum_insert hIS, Finset.sum_insert hIS, Measure.map_add _ _ hm, ih]
  change _ = (∑ i, A i).map (fun x => a*x)
  rw [hMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (P.weight i : ℝ≥0∞) • gaussianReal (a*P.mean i) (a^2*P.variance i+0).toNNReal =
    ((P.weight i : ℝ≥0∞) • gaussianReal (P.mean i) (P.variance i+0).toNNReal).map (fun x => a*x)
  rw [Measure.map_smul, gaussianReal_map_const_mul, add_zero, add_zero]
  congr 2
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (P.variance_pos i).le,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg a) (P.variance_pos i).le)]
  rfl

theorem scaled_density (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (P.scaled a ha).density 0 (a*x) = P.density 0 x/a := by
  unfold density
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [component, scaled, add_zero, normalDensity_dilate _ _ _ _ (P.variance_pos i) ha]
  ring

private theorem scaled_componentScore (a : ℝ) (ha : 0 < a) (i : ι) (x : ℝ) :
    (P.scaled a ha).componentScore 0 i (a*x) = P.componentScore 0 i x / a := by
  simp only [componentScore, scaled, add_zero]
  field_simp [ha.ne', (P.variance_pos i).ne']

theorem scaled_score (a : ℝ) (ha : 0 < a) (x : ℝ) :
    scalarScore ((P.scaled a ha).density 0) (a*x) = scalarScore (P.density 0) x / a := by
  rw [(P.scaled a ha).score_eq_weighted_components ((P.scaled a ha).validAt_of_nonneg le_rfl),
    P.score_eq_weighted_components (P.validAt_of_nonneg le_rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.scaled_density a ha x, P.scaled_componentScore a ha i x]
  have hC : (P.scaled a ha).component 0 i (a*x) = P.component 0 i x / a := by
    simp only [component, scaled, add_zero, normalDensity_dilate _ _ _ _ (P.variance_pos i) ha]
    ring
  rw [hC]
  field_simp [ha.ne', (P.density_pos (P.validAt_of_nonneg le_rfl) x).ne']

theorem scaled_fisher (a : ℝ) (ha : 0 < a) :
    scalarFisher ((P.scaled a ha).density 0) = scalarFisher (P.density 0) / a^2 := by
  let f := scalarScore ((P.scaled a ha).density 0)
  have hf : Measurable f := (P.scaled a ha).measurable_score ((P.scaled a ha).validAt_of_nonneg le_rfl)
  have hm : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  rw [(P.scaled a ha).fisher_eq_score_expectation ((P.scaled a ha).validAt_of_nonneg le_rfl),
    P.scaled_law a ha, integral_map hm.aemeasurable (hf.pow_const 2).aestronglyMeasurable]
  change (∫ x, (scalarScore ((P.scaled a ha).density 0) (a*x))^2 ∂P.law 0) = _
  simp_rw [P.scaled_score a ha, div_pow]
  rw [integral_div, P.fisher_eq_score_expectation (P.validAt_of_nonneg le_rfl)]

def weightedSumDensity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ℝ → ℝ :=
  (P.scaled a ha).sumDensity (Q.scaled b hb)

theorem weightedSumLaw_withDensity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (P.independentPairLaw Q).map (fun w => a*w.1+b*w.2) =
      (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (P.weightedSumDensity Q a b ha hb z)) := by
  have haM : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  have hbM : Measurable (fun x : ℝ => b*x) := measurable_const.mul measurable_id
  have h := (P.scaled a ha).observedSumLaw_withDensity (Q.scaled b hb)
  rw [independentPairLaw, P.scaled_law a ha, Q.scaled_law b hb,
    Measure.map_prod_map _ _ haM hbM, Measure.map_map measurable_observedSum (haM.prodMap hbM)] at h
  exact h

theorem weighted_fisher_upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u v : ℝ) (h : u*a+v*b = 1) :
    scalarFisher (P.weightedSumDensity Q a b ha hb) ≤
      u^2 * scalarFisher (P.density 0) + v^2 * scalarFisher (Q.density 0) := by
  have hF := (P.scaled a ha).fisher_sum_upper (Q.scaled b hb) (u*a) (v*b) h
  rw [P.scaled_fisher a ha, Q.scaled_fisher b hb] at hF
  have he : (u*a)^2 * (scalarFisher (P.density 0)/a^2) + (v*b)^2 * (scalarFisher (Q.density 0)/b^2) =
      u^2 * scalarFisher (P.density 0) + v^2 * scalarFisher (Q.density 0) := by
    field_simp [ha.ne',hb.ne']
  rwa [he] at hF

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
