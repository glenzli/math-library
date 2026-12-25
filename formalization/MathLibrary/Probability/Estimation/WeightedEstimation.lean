import MathLibrary.Probability.Estimation.SampleMoments

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory

namespace MathLibrary.Probability.Estimation

noncomputable section

private theorem normalized_weight_square_gap {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∑ i, w i = 1) :
    (∑ i, w i ^ 2) - (n : ℝ)⁻¹ = ∑ i, (w i - (n : ℝ)⁻¹) ^ 2 := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Fixed normalized weights give an unbiased estimator. Its risk is minimized precisely by
uniform weighting when the observation variance is positive, or by all weights when it is zero. -/
theorem normalized_weight_estimator_risk (q : PMF α) (f : α → ℝ) {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hw : ∑ i, w i = 1) :
    let law := Measure.pi (fun _ : Fin n => q.toMeasure)
    let T := fun x : Fin n → α => ∑ i, w i * f (x i)
    let mean := ∫ a, f a ∂q.toMeasure
    let variance := Var[f; q.toMeasure]
    estimatorBias law T mean = 0 ∧
      estimatorMSE law T mean = variance * (∑ i, w i ^ 2) ∧
      variance / (n : ℝ) ≤ estimatorMSE law T mean ∧
      (estimatorMSE law T mean = variance / (n : ℝ) ↔ variance = 0 ∨ ∀ i, w i = (n : ℝ)⁻¹) := by
  dsimp only
  let law := Measure.pi (fun _ : Fin n => q.toMeasure)
  let T := fun x : Fin n → α => ∑ i, w i * f (x i)
  let σ := Var[f; q.toMeasure]
  let mean := ∫ a, f a ∂q.toMeasure
  obtain ⟨hm, hv⟩ := iid_weighted_moments q f w
  have hb : estimatorBias law T mean = 0 := by
    unfold estimatorBias
    rw [hm, hw, one_mul, sub_self]
  have hr : estimatorMSE law T mean = σ * ∑ i, w i ^ 2 := by
    rw [estimatorMSE_eq_variance_add_bias_sq _ _ _ MemLp.of_discrete, hb, hv]
    simp [σ, mul_comm]
  have hGap : estimatorMSE law T mean - σ / (n : ℝ) = σ * ∑ i, (w i - (n : ℝ)⁻¹) ^ 2 := by
    rw [hr, div_eq_mul_inv, ← mul_sub, normalized_weight_square_gap hn w hw]
  have hσ : 0 ≤ σ := variance_nonneg _ _
  have hSum : 0 ≤ ∑ i, (w i - (n : ℝ)⁻¹) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hb,hr,sub_nonneg.mp (hGap ▸ mul_nonneg hσ hSum),?_⟩
  change estimatorMSE law T mean = σ / (n : ℝ) ↔ _
  have hEq : (∑ i, (w i - (n : ℝ)⁻¹) ^ 2) = 0 ↔ ∀ i, w i = (n : ℝ)⁻¹ := by
    constructor
    · intro h i
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i - (n : ℝ)⁻¹))).mp h i (Finset.mem_univ i)
      exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
    · intro h
      simp [h]
  rw [← sub_eq_zero, hGap, mul_eq_zero, hEq]

/-- The uniform weights attain the bound among all real normalized weights. -/
theorem normalized_weight_estimator_minimum (q : PMF α) (f : α → ℝ) {n : ℕ} (hn : 0 < n) :
    let law := Measure.pi (fun _ : Fin n => q.toMeasure)
    let mean := ∫ a, f a ∂q.toMeasure
    IsLeast (Set.range fun w : {w : Fin n → ℝ // (∑ i, w i) = 1} =>
      estimatorMSE law (fun x => ∑ i, w.val i * f (x i)) mean) (Var[f; q.toMeasure] / (n : ℝ)) := by
  dsimp only
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hW : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hN]
  refine ⟨⟨⟨fun _ => (n : ℝ)⁻¹,hW⟩,?_⟩,?_⟩
  · exact (normalized_weight_estimator_risk q f hn _ hW).2.2.2.mpr (Or.inr fun _ => rfl)
  · rintro _ ⟨w,rfl⟩
    exact (normalized_weight_estimator_risk q f hn w.val w.property).2.2.1

end

end MathLibrary.Probability.Estimation
