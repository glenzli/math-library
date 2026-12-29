import MathLibrary.InformationTheory.BlockCoding.Covering.Likelihood
import Mathlib.Probability.Moments.Variance

/-!
# Chebyshev bounds for the means of finite independent samples
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding

noncomputable section

variable {α : Type*} [Fintype α] {n : ℕ}

/-- Finite mean under the letter law. -/
def letterMean (p : PMF α) (f : α → ℝ) : ℝ := ∑ x, (p x).toReal * f x

/-- Empirical mean of a real-valued letter observable. -/
def sampleMean (f : α → ℝ) (w : Fin n → α) : ℝ := (∑ i, f (w i)) / n

omit [Fintype α] in
theorem sampleMean_eq_scale (f : α → ℝ) :
    @sampleMean α n f = fun w => (n : ℝ)⁻¹ * (∑ i, f (w i)) := by
  funext w
  rw [sampleMean, div_eq_inv_mul]

section ProductMeasure

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem iidLaw_toMeasure (p : PMF α) (n : ℕ) :
    (iidLaw p n).toMeasure = Measure.pi (fun _ : Fin n => p.toMeasure) := by
  apply Measure.ext_of_singleton
  intro w
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem finiteMemLp {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsFiniteMeasure μ] (f : γ → ℝ) :
    MemLp f 2 μ := by
  classical
  refine MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x, ‖f x‖) (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.single_le_sum (f := fun y => ‖f y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)

theorem sampleMean_integral (p : PMF α) (f : α → ℝ) (hn : 0 < n) :
    (∫ w, sampleMean f w ∂(iidLaw p n).toMeasure) = letterMean p f := by
  rw [iidLaw_toMeasure, sampleMean_eq_scale, integral_const_mul]
  let μ := Measure.pi (fun _ : Fin n => p.toMeasure)
  change (n : ℝ)⁻¹ * (∫ w, ∑ i, f (w i) ∂μ) = _
  have hInt (i : Fin n) : Integrable (fun w : Fin n → α => f (w i)) μ := Integrable.of_finite
  have heval (i : Fin n) : (∫ w, f (w i) ∂μ) = letterMean p f := by
    have hmean : (∫ x, f x ∂p.toMeasure) = letterMean p f := by
      simpa only [smul_eq_mul, letterMean] using PMF.integral_eq_sum p f
    rw [← hmean]
    change (∫ w, (f ∘ Function.eval i) w ∂μ) = _
    have hEval := measurePreserving_eval (fun _ : Fin n => p.toMeasure) i
    rw [← hEval.map_eq]
    exact (integral_map hEval.measurable.aemeasurable
      (measurable_of_countable f).aestronglyMeasurable).symm
  rw [integral_finset_sum _ (fun i _ => hInt i)]
  simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _

theorem sampleMean_variance (p : PMF α) (f : α → ℝ) (hn : 0 < n) :
    variance (@sampleMean α n f) (iidLaw p n).toMeasure = variance f p.toMeasure / n := by
  rw [iidLaw_toMeasure, sampleMean_eq_scale, variance_const_mul]
  rw [show (fun w : Fin n → α => ∑ i, f (w i)) = ∑ i : Fin n, (fun w : Fin n → α => f (w i)) by
    funext w
    simp only [Finset.sum_apply]]
  rw [variance_sum_pi (X := fun _ : Fin n => f) (fun _ => finiteMemLp p.toMeasure f)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem iid_sample_deviation_le (p : PMF α) (f : α → ℝ) (hn : 0 < n) (η : ℝ)
    (hη : 0 < η) :
    eventProb (iidLaw p n) {w | η ≤ |sampleMean f w - letterMean p f|} ≤
      variance f p.toMeasure / (n : ℝ) / η ^ 2 := by
  have hCheb := meas_ge_le_variance_div_sq
    (finiteMemLp (iidLaw p n).toMeasure (sampleMean f)) hη
  rw [sampleMean_integral p f hn, sampleMean_variance p f hn] at hCheb
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb
  rw [ENNReal.toReal_ofReal
    (div_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)) (sq_nonneg _))] at hR
  rw [eventProb, ← PMF.toMeasure_apply_eq_toOuterMeasure]
  exact hR

theorem iid_sample_mean_converges (p : PMF α) (f : α → ℝ) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => eventProb (iidLaw p n) {w | η ≤ |sampleMean f w - letterMean p f|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => eventProb_nonneg _ _)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (variance f p.toMeasure / η ^ 2))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hbound := iid_sample_deviation_le p f hn η hη
  rwa [div_right_comm] at hbound

end ProductMeasure

end

end MathLibrary.InformationTheory.BlockCoding
