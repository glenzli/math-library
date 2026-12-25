import MathLibrary.Probability.JointDistributions.Exercises.FinitePrediction
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.Estimation

noncomputable section

variable {α ι : Type*} [Fintype α] [Fintype ι] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A weighted statistic on the actual product law has the corresponding first moment and
sum of weighted variances. The weights are fixed before observing the coordinates. -/
theorem iid_weighted_moments (q : PMF α) (f : α → ℝ) (w : ι → ℝ) :
    let law := Measure.pi (fun _ : ι => q.toMeasure)
    let statistic := fun x : ι → α => ∑ i, w i * f (x i)
    (∫ x, statistic x ∂law) = (∑ i, w i) * (∫ a, f a ∂q.toMeasure) ∧
      Var[statistic; law] = (∑ i, w i ^ 2) * Var[f; q.toMeasure] := by
  dsimp only
  let μ := Measure.pi (fun _ : ι => q.toMeasure)
  let X : ι → α → ℝ := fun i a => w i * f a
  constructor
  · change (∫ x, ∑ i, X i (x i) ∂μ) = _
    rw [integral_finset_sum Finset.univ (fun _ _ => Integrable.of_finite), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let hEval := measurePreserving_eval (fun _ : ι => q.toMeasure) i
    change (∫ x, X i (Function.eval i x) ∂μ) = _
    rw [← integral_map hEval.measurable.aemeasurable
      (Measurable.of_discrete (f := X i)).aestronglyMeasurable, hEval.map_eq]
    exact integral_const_mul _ _
  · change Var[fun x => ∑ i, X i (x i); μ] = _
    have hSum : (fun x : ι → α => ∑ i, X i (x i)) = ∑ i, (fun x => X i (x i)) := by
      funext x
      simp [Finset.sum_apply]
    rw [hSum, variance_sum_pi (μ := fun _ : ι => q.toMeasure) (X := X) (fun _ => MemLp.of_discrete),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => variance_const_mul _ f q.toMeasure

/-- The sample mean is unbiased and divides the single-observation variance by the sample size. -/
theorem sample_mean_moments (q : PMF α) (f : α → ℝ) {n : ℕ} (hn : 0 < n) :
    let law := Measure.pi (fun _ : Fin n => q.toMeasure)
    let average := fun x : Fin n → α => (∑ i, f (x i)) / (n : ℝ)
    (∫ x, average x ∂law) = (∫ a, f a ∂q.toMeasure) ∧
      Var[average; law] = Var[f; q.toMeasure] / (n : ℝ) := by
  dsimp only
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hFn : (fun x : Fin n → α => (∑ i, f (x i)) / (n : ℝ)) =
      fun x => ∑ i, (n : ℝ)⁻¹ * f (x i) := by
    funext x
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hFn]
  obtain ⟨hm, hv⟩ := iid_weighted_moments q f (fun _ : Fin n => (n : ℝ)⁻¹)
  constructor
  · rw [hm]
    simp [hN]
  · rw [hv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- A value of positive mass agrees with the mean when the single-observation variance is zero. -/
theorem readout_eq_mean_on_support_of_zero_variance (q : PMF α) (f : α → ℝ)
    (hv : Var[f; q.toMeasure] = 0) {a : α} (ha : q a ≠ 0) : f a = ∫ x, f x ∂q.toMeasure := by
  have he := ae_eq_integral_of_variance_eq_zero (MemLp.of_discrete (f := f)) hv
  rw [ae_iff, q.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete, Set.disjoint_left] at he
  by_contra hne
  exact he ((q.mem_support_iff a).mpr ha) hne

/-- With zero single-observation variance the entire sample mean is almost surely equal to the
common mean. -/
theorem sample_mean_ae_eq_of_zero_variance (q : PMF α) (f : α → ℝ) {n : ℕ} (hn : 0 < n)
    (hv : Var[f; q.toMeasure] = 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => q.toMeasure),
      (∑ i, f (x i)) / (n : ℝ) = ∫ a, f a ∂q.toMeasure := by
  obtain ⟨hm, hvar⟩ := sample_mean_moments q f hn
  dsimp only at hm hvar
  rw [hv, zero_div] at hvar
  simpa only [hm] using ae_eq_integral_of_variance_eq_zero
    (MemLp.of_discrete (f := fun x : Fin n → α => (∑ i, f (x i)) / (n : ℝ))) hvar

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- Bias compares the mean of a fixed statistic to its target under the given law. -/
def estimatorBias (μ : Measure Ω) (T : Ω → ℝ) (target : ℝ) : ℝ := (∫ x, T x ∂μ) - target

/-- One fixed statistic is used at every parameter, and unbiasedness holds at every parameter. -/
def UnbiasedFor (laws : Θ → Measure Ω) (T : Ω → ℝ) (target : Θ → ℝ) : Prop :=
  ∀ θ, estimatorBias (laws θ) T (target θ) = 0

/-- The sample average uses one statistic for the entire family of sampling laws. -/
theorem sample_mean_unbiased_family (q : Θ → PMF α) (f : α → ℝ) {n : ℕ} (hn : 0 < n) :
    UnbiasedFor (fun θ => Measure.pi (fun _ : Fin n => (q θ).toMeasure))
      (fun x : Fin n → α => (∑ i, f (x i)) / (n : ℝ))
      (fun θ => ∫ a, f a ∂(q θ).toMeasure) := by
  intro θ
  exact sub_eq_zero.mpr (sample_mean_moments (q θ) f hn).1

/-- Mean squared error averages squared deviations under one sampling law. -/
def estimatorMSE (μ : Measure Ω) (T : Ω → ℝ) (target : ℝ) : ℝ := ∫ x, (T x - target) ^ 2 ∂μ

/-- Squared error decomposes under any common law with a square-integrable statistic. -/
theorem estimatorMSE_eq_variance_add_bias_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (target : ℝ) (hT : MemLp T 2 μ) :
    estimatorMSE μ T target = Var[T; μ] + estimatorBias μ T target ^ 2 :=
  MathLibrary.Probability.JointDistributions.Exercises.finitePrediction_constant_risk hT target

end

end MathLibrary.Probability.Estimation
