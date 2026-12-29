import MathLibrary.InformationTheory.GaussianHeatFlow.ScalarMixture.ScalarDeBruijn

/-!
# Actual score moments and the scalar Fisher lower bound
-/

open scoped BigOperators ENNReal NNReal MeasureTheory
open Classical MeasureTheory ProbabilityTheory Set Filter
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

namespace RealGaussianMixture

variable {ι : Type*} [Fintype ι] (P : RealGaussianMixture ι)

theorem integrable_law_iff_density {t : ℝ} (ht : P.ValidAt t) (g : ℝ → ℝ) :
    Integrable g (P.law t) ↔ Integrable (fun x => P.density t x * g x) := by
  have hf : Measurable (fun x => ENNReal.ofReal (P.density t x)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_density t).measurable
  rw [P.law_withDensity ht, integrable_withDensity_iff_integrable_smul' hf
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.density_pos ht _).le, smul_eq_mul]

theorem integrable_law_of_components (t : ℝ) {g : ℝ → ℝ}
    (h : ∀ i, Integrable g (gaussianReal (P.mean i) (P.variance i+t).toNNReal)) :
    Integrable g (P.law t) := by
  unfold law
  exact integrable_finset_sum_measure.mpr fun i _ => (h i).smul_measure ENNReal.coe_ne_top

theorem integral_law_components (t : ℝ) {g : ℝ → ℝ}
    (h : ∀ i, Integrable g (gaussianReal (P.mean i) (P.variance i+t).toNNReal)) :
    (∫ x, g x ∂P.law t) =
      ∑ i, (P.weight i : ℝ) * ∫ x, g x ∂gaussianReal (P.mean i) (P.variance i+t).toNNReal := by
  rw [law, integral_finset_sum_measure (fun i _ => (h i).smul_measure ENNReal.coe_ne_top)]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

theorem law_centered_second (m t : ℝ) :
    (∫ x, (x-m)^2 ∂P.law t) =
      ∑ i, (P.weight i : ℝ) * (((P.variance i+t).toNNReal : ℝ) + (P.mean i-m)^2) := by
  rw [P.integral_law_components t (fun i => gaussian_integrable_sq_sub _ _ _)]
  simp only [gaussian_square_about_constant]

theorem law_centered_second_pos {t : ℝ} (ht : P.ValidAt t) (m : ℝ) :
    0 < ∫ x, (x-m)^2 ∂P.law t := by
  have hNonempty : Nonempty ι := by
    by_contra! hh
    letI := hh
    simpa using P.weight_sum
  letI := hNonempty
  rw [P.law_centered_second m t]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [Real.coe_toNNReal _ (ht i).le]
  exact mul_pos (NNReal.coe_pos.mpr (P.weight_pos i)) (add_pos_of_pos_of_nonneg (ht i) (sq_nonneg _))

theorem score_integrable_square {t : ℝ} (ht : P.ValidAt t) :
    Integrable (fun x => (scalarScore (P.density t) x)^2) (P.law t) :=
  (P.integrable_law_iff_density ht _).mpr (P.fisher_integrand_integrable ht)

theorem score_memLp {t : ℝ} (ht : P.ValidAt t) :
    MemLp (scalarScore (P.density t)) 2 (P.law t) :=
  (memLp_two_iff_integrable_sq (P.measurable_score ht).aestronglyMeasurable).mpr (P.score_integrable_square ht)

theorem fisher_eq_score_expectation {t : ℝ} (ht : P.ValidAt t) :
    scalarFisher (P.density t) = ∫ x, (scalarScore (P.density t) x)^2 ∂P.law t :=
  (P.integral_law_eq_density ht _).symm

theorem score_integral_zero {t : ℝ} (ht : P.ValidAt t) :
    (∫ x, scalarScore (P.density t) x ∂P.law t) = 0 := by
  obtain ⟨hi,hd,_⟩ := P.density_and_derivatives_integrable ht
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun _ => (1 : ℝ)) (u' := fun _ => (0 : ℝ)) (v := P.density t) (v' := P.derivative t)
    (fun x _ => hasDerivAt_const x (1 : ℝ))
    (fun x _ => P.density_hasDerivAt ht x)
    (by change Integrable (fun x => 1 * P.derivative t x); simpa only [one_mul] using hd)
    (by change Integrable (fun x => 0 * P.density t x); simpa only [zero_mul] using integrable_zero ℝ ℝ volume)
    (by change Integrable (fun x => 1 * P.density t x); simpa only [one_mul] using hi)
  rw [P.integral_law_eq_density ht]
  have hPoint (x : ℝ) : P.density t x * scalarScore (P.density t) x = P.derivative t x := by
    rw [P.score_eq_derivative_div_density ht, mul_div_cancel₀ _ (P.density_pos ht x).ne']
  simpa only [hPoint, one_mul, zero_mul, integral_zero, neg_zero] using h

private theorem centered_mul_integrable (g : ℝ → ℝ) (hg : Measurable g) (m C c : ℝ) (k : ℕ)
    (hc : 0 < c) (h : ∀ x, |g x| ≤ C * gaussianEnvelope k c x) :
    Integrable (fun x => (x-m) * g x) := by
  have hC : 0 ≤ C := by
    have h0 := h 0
    simp [gaussianEnvelope] at h0
    exact (abs_nonneg _).trans h0
  refine ((gaussianEnvelope_integrable (1+k) hc).const_mul ((1+|m|)*C)).mono'
    ((measurable_id.sub_const m).mul hg).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hcenter : |x-m| ≤ (1+|m|)*(1+|x|) := by
    have hpos := mul_nonneg (abs_nonneg m) (abs_nonneg x)
    exact (abs_sub x m).trans (by nlinarith only [hpos])
  calc
    _ ≤ ((1+|m|)*(1+|x|)) * (C*gaussianEnvelope k c x) :=
      mul_le_mul hcenter (h x) (abs_nonneg _) (by positivity)
    _ = _ := by unfold gaussianEnvelope; rw [pow_add, pow_one]; ring

theorem centered_score_moment {t : ℝ} (ht : P.ValidAt t) (m : ℝ) :
    Integrable (fun x => (x-m) * scalarScore (P.density t) x) (P.law t) ∧
    (∫ x, (x-m) * scalarScore (P.density t) x ∂P.law t) = -1 := by
  obtain ⟨_,_,C,c,_,_,_,hc,h⟩ := P.compact_time_bounds t t ht le_rfl
  have hf' := centered_mul_integrable (P.derivative t) (P.continuous_derivative t).measurable m C c 1 hc
    (fun x => (h t ⟨le_rfl,le_rfl⟩ x).2.2.2.2.1)
  have hf := centered_mul_integrable (P.density t) (P.continuous_density t).measurable m C c 0 hc
    (fun x => by rw [abs_of_pos (P.density_pos ht x)]; exact (h t ⟨le_rfl,le_rfl⟩ x).2.1)
  have hID (x : ℝ) : P.density t x * ((x-m)*scalarScore (P.density t) x) = (x-m)*P.derivative t x := by
    rw [P.score_eq_derivative_div_density ht]
    field_simp [(P.density_pos ht x).ne']
  refine ⟨(P.integrable_law_iff_density ht _).mpr (hf'.congr (.of_forall fun x => (hID x).symm)),?_⟩
  rw [P.integral_law_eq_density ht, integral_congr_ae (.of_forall hID)]
  have hParts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => x-m) (u' := fun _ => (1 : ℝ)) (v := P.density t) (v' := P.derivative t)
    (fun x _ => (hasDerivAt_id x).sub_const m) (fun x _ => P.density_hasDerivAt ht x)
    hf' (by
      change Integrable (fun x => 1 * P.density t x)
      simpa only [one_mul] using (P.density_and_derivatives_integrable ht).1) hf
  simpa only [one_mul, P.integral_density ht] using hParts

/-- Math Workspace anchor: #h-0ee7fba338935b9a

The two integration-by-parts identities and the strictly positive
one-dimensional Fisher lower bound, for the actual Gaussian mixture law. -/
theorem scalar_fisher_lower_bound {t : ℝ} (ht : P.ValidAt t) (m : ℝ) :
    1/(∫ x, (x-m)^2 ∂P.law t) ≤ scalarFisher (P.density t) := by
  let V := ∫ x, (x-m)^2 ∂P.law t
  let S := scalarScore (P.density t)
  have hV : 0 < V := P.law_centered_second_pos ht m
  have hS : Integrable (fun x => (S x)^2) (P.law t) := P.score_integrable_square ht
  have hCross := P.centered_score_moment ht m
  change Integrable (fun x => (x-m)*S x) (P.law t) ∧ (∫ x, (x-m)*S x ∂P.law t) = -1 at hCross
  have hVar := P.integrable_law_of_components t
    (fun i => gaussian_integrable_sq_sub (P.mean i) (P.variance i+t).toNNReal m)
  have hx : 0 ≤ ∫ x, (S x)^2 + (2/V)*((x-m)*S x) + (1/V^2)*(x-m)^2 ∂P.law t := by
    apply integral_nonneg
    intro x
    have he : (S x)^2 + (2/V)*((x-m)*S x) + (1/V^2)*(x-m)^2 =
        (S x + (x-m)/V)^2 := by ring
    change 0 ≤ (S x)^2 + (2/V)*((x-m)*S x) + (1/V^2)*(x-m)^2
    rw [he]
    exact sq_nonneg _
  have hSC : Integrable (fun x => (S x)^2 + (2/V)*((x-m)*S x)) (P.law t) :=
    hS.add (hCross.1.const_mul _)
  rw [integral_add hSC (hVar.const_mul (1/V^2)),
    integral_add hS (hCross.1.const_mul (2/V)), integral_const_mul, integral_const_mul,
    hCross.2] at hx
  change 0 ≤ (∫ x, S x^2 ∂P.law t) + (2/V)*(-1) + (1/V^2)*V at hx
  rw [← P.fisher_eq_score_expectation ht] at hx
  have he : (scalarFisher (P.density t)) + (2/V)*(-1) + (1/V^2)*V =
      scalarFisher (P.density t)-1/V := by field_simp [hV.ne']; ring
  rw [he] at hx
  exact sub_nonneg.mp hx

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
