import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalPolynomial

/-! # The polynomial formula for the actual iterated normal measure integral -/

open Filter MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

private theorem intervalIntegral_power_sum (s : Finset ℕ) (c : ℕ → ℝ) (l r : ℝ) :
    (∫ t in l..r, ∑ j ∈ s, c j * t ^ j) =
      ∑ j ∈ s, ((r ^ (j + 1) - l ^ (j + 1)) / ((j : ℝ) + 1)) * c j := by
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul, integral_pow, mul_comm]
  · exact fun j _ => (continuous_const.mul (continuous_id.pow j)).intervalIntegrable l r

private theorem double_lintegral_polynomial_interval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ℕ) (a : X → ℕ → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hInt : ∀ j ∈ s, Integrable (fun x => a x j) μ)
    (hNonneg : ∀ᵐ x ∂μ, ∀ t ∈ Ioo l r, 0 ≤ ∑ j ∈ s, a x j * t ^ j) :
    (∫⁻ x, (∫⁻ t in Ioo l r, ENNReal.ofReal (∑ j ∈ s, a x j * t ^ j)) ∂μ).toReal =
      ∑ j ∈ s, ((r ^ (j + 1) - l ^ (j + 1)) / ((j : ℝ) + 1)) * (∫ x, a x j ∂μ) := by
  let weight (j : ℕ) : ℝ := (r ^ (j + 1) - l ^ (j + 1)) / ((j : ℝ) + 1)
  let G (x : X) : ℝ := ∑ j ∈ s, weight j * a x j
  have hG : Integrable G μ :=
    integrable_finset_sum s fun j hj => (hInt j hj).const_mul (weight j)
  have hRestrict : (volume : Measure ℝ).restrict (Ioo l r) = volume.restrict (Ioc l r) :=
    restrict_Ioo_eq_restrict_Ioc
  have hInner (x : X) (hx : ∀ t ∈ Ioo l r, 0 ≤ ∑ j ∈ s, a x j * t ^ j) :
      (∫⁻ t in Ioo l r, ENNReal.ofReal (∑ j ∈ s, a x j * t ^ j)) = ENNReal.ofReal (G x) ∧
        0 ≤ G x := by
    let f (t : ℝ) : ℝ := ∑ j ∈ s, a x j * t ^ j
    have hContinuous : Continuous f :=
      continuous_finset_sum s fun j _ => continuous_const.mul (continuous_id.pow j)
    have hIntIoc : Integrable f ((volume : Measure ℝ).restrict (Ioc l r)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp (hContinuous.intervalIntegrable l r)
    have hNN : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc l r)] f := by
      rw [← hRestrict]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hx t ht
    have hEval : (∫ t in Ioc l r, f t) = G x :=
      (intervalIntegral.integral_of_le hlr).symm.trans (intervalIntegral_power_sum s (a x) l r)
    constructor
    · change (∫⁻ t in Ioo l r, ENNReal.ofReal (f t)) = _
      rw [hRestrict, ← ofReal_integral_eq_lintegral_ofReal hIntIoc hNN, hEval]
    · rw [← hEval]
      exact integral_nonneg_of_ae hNN
  have hEq : (fun x => ∫⁻ t in Ioo l r, ENNReal.ofReal (∑ j ∈ s, a x j * t ^ j))
      =ᵐ[μ] fun x => ENNReal.ofReal (G x) := hNonneg.mono fun x hx => (hInner x hx).1
  have hGnonneg : 0 ≤ᵐ[μ] G := hNonneg.mono fun x hx => (hInner x hx).2
  rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal hG hGnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hGnonneg)]
  exact short_normal_integral_curvature_sum s weight (fun j x => a x j) hInt

/-- The actual iterated normal integral over the positive side, with finite
integrable curvature coefficients. -/
theorem short_normal_double_lintegral_positive {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {m : ℕ} (a : X → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hInt : ∀ j ∈ Finset.range (m + 1), Integrable (fun x => a x j) μ)
    (hNonneg : ∀ᵐ x ∂μ, ∀ t ∈ Ioo 0 ε, 0 ≤ ∑ j ∈ Finset.range (m + 1), a x j * t ^ j) :
    (∫⁻ x, (∫⁻ t in Ioo 0 ε, ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), a x j * t ^ j)) ∂μ).toReal =
      ∑ j ∈ Finset.range (m + 1), (ε ^ (j + 1) / ((j : ℝ) + 1)) * (∫ x, a x j ∂μ) := by
  rw [double_lintegral_polynomial_interval μ _ a hε.le hInt hNonneg]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]

/-- Integration over the negative side includes the sign `(-1)^j`. -/
theorem short_normal_double_lintegral_negative {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {m : ℕ} (a : X → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hInt : ∀ j ∈ Finset.range (m + 1), Integrable (fun x => a x j) μ)
    (hNonneg : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-ε) 0, 0 ≤ ∑ j ∈ Finset.range (m + 1), a x j * t ^ j) :
    (∫⁻ x, (∫⁻ t in Ioo (-ε) 0, ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), a x j * t ^ j)) ∂μ).toReal =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j * ε ^ (j + 1) / ((j : ℝ) + 1)) * (∫ x, a x j ∂μ) := by
  rw [double_lintegral_polynomial_interval μ _ a (neg_nonpos.mpr hε.le) hInt hNonneg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zero_pow (Nat.succ_ne_zero j), zero_sub, show -ε = (-1 : ℝ) * ε by ring,
    mul_pow, pow_succ (-1 : ℝ) j]
  ring

/-- The true two-sided iterated integral keeps only the even curvature
degrees. The inner variable uses Lebesgue measure on the open interval. -/
theorem short_normal_double_lintegral_symmetric {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {m : ℕ} (a : X → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hInt : ∀ j ∈ Finset.range (m + 1), Integrable (fun x => a x j) μ)
    (hNonneg : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-ε) ε, 0 ≤ ∑ j ∈ Finset.range (m + 1), a x j * t ^ j) :
    (∫⁻ x, (∫⁻ t in Ioo (-ε) ε, ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), a x j * t ^ j)) ∂μ).toReal =
      ∑ j ∈ (Finset.range (m + 1)).filter Even,
        (2 * ε ^ (j + 1) / ((j : ℝ) + 1)) * (∫ x, a x j ∂μ) := by
  rw [double_lintegral_polynomial_interval μ _ a (by linarith) hInt hNonneg, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : Even j
  · have hj' : Odd (j + 1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hj)
    rw [if_pos hj, hj'.neg_pow]
    ring
  · have hj' : Even (j + 1) := Nat.even_add_one.mpr hj
    rw [if_neg hj, hj'.neg_pow]
    simp

end MathLibrary.GeometricMeasureTheory
