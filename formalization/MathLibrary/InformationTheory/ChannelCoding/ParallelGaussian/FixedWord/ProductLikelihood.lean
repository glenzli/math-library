import MathLibrary.InformationTheory.ChannelCoding.AWGN.Converse.LikelihoodMoments
import Mathlib.Probability.Independence.Integration

/-!
# A fixed row of the parallel Gaussian channel

The coordinate means and variances may vary. The auxiliary law has independent
centered coordinates whose variances are the sums of the corresponding noise
and reference input powers.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Classical MeasureTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.ChannelCoding

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

def gaussianRow (noise : ι → ℝ≥0) (x : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal (x i) (noise i)

def gaussianReference (noise power : ι → ℝ≥0) : Measure (ι → ℝ) :=
  gaussianRow (fun i => power i + noise i) 0

instance gaussianRow_probability (noise : ι → ℝ≥0) (x : ι → ℝ) :
    IsProbabilityMeasure (gaussianRow noise x) := by
  unfold gaussianRow
  infer_instance

instance gaussianReference_probability (noise power : ι → ℝ≥0) :
    IsProbabilityMeasure (gaussianReference noise power) := by
  unfold gaussianReference
  infer_instance

def parallelLogLikelihood (noise power : ι → ℝ≥0) (x y : ι → ℝ) : ℝ :=
  ∑ i, AWGN.letterLogLikelihood (power i) (noise i) (x i) (y i)

theorem measurable_parallelLogLikelihood (noise power : ι → ℝ≥0) :
    Measurable (fun xy : (ι → ℝ) × (ι → ℝ) => parallelLogLikelihood noise power xy.1 xy.2) := by
  unfold parallelLogLikelihood
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hp : Measurable (fun w : (ι → ℝ) × (ι → ℝ) => (w.1 i, w.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact (AWGN.measurable_letterLogLikelihood (power i) (noise i)).comp hp

theorem measurable_parallelLogLikelihood_fixed (noise power : ι → ℝ≥0) (x : ι → ℝ) :
    Measurable (parallelLogLikelihood noise power x) := by
  have hp : Measurable (fun y : ι → ℝ => (x, y)) := measurable_const.prodMk measurable_id
  change Measurable ((fun w : (ι → ℝ) × (ι → ℝ) => parallelLogLikelihood noise power w.1 w.2) ∘
    (fun y => (x, y)))
  exact (measurable_parallelLogLikelihood noise power).comp hp

private theorem product_of_coordinate_densities {α : Type*} [MeasurableSpace α]
    (Q : ι → Measure α) [∀ i, IsProbabilityMeasure (Q i)] {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, IsProbabilityMeasure ((Q i).withDensity (f i))] :
    Measure.pi (fun i => (Q i).withDensity (f i)) =
      (Measure.pi Q).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  let g (i : ι) := (s i).indicator (f i)
  have hg (i : ι) : Measurable (g i) := (hf i).indicator (hs i)
  have hfun : (univ.pi s).indicator (fun x : ι → α => ∏ i, f i (x i)) =
      fun x => ∏ i, g i (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      change f i (x i) = (s i).indicator (f i) (x i)
      rw [Set.indicator_of_mem (Set.mem_univ_pi.mp hx i)]
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa only [Set.mem_univ_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hInd := iIndepFun_pi (μ := Q) (X := g) (fun i => (hg i).aemeasurable)
  have hm (i : ι) : Measurable (fun x : ι → α => g i (x i)) := (hg i).comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    hfun, lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hInd hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    _ = ∫⁻ x, g i x ∂(Measure.pi Q).map (Function.eval i) :=
      (lintegral_map (hg i) (measurable_pi_apply i)).symm
    _ = _ := by
      rw [(measurePreserving_eval Q i).map_eq, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

set_option maxHeartbeats 900000 in
theorem gaussianRow_withDensity (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i) (x : ι → ℝ) :
    gaussianRow noise x = (gaussianReference noise power).withDensity
      (fun y => ENNReal.ofReal (Real.exp (parallelLogLikelihood noise power x y))) := by
  let Q (i : ι) := gaussianReal 0 (power i + noise i)
  let f (i : ι) (y : ℝ) :=
    ENNReal.ofReal (Real.exp (AWGN.letterLogLikelihood (power i) (noise i) (x i) y))
  have hf (i : ι) : Measurable (f i) := ENNReal.measurable_ofReal.comp
    (AWGN.measurable_letterLogLikelihood_fixed (power i) (noise i) (x i)).exp
  have h (i : ι) : gaussianReal (x i) (noise i) = (Q i).withDensity (f i) :=
    AWGN.letterRow_withDensity (power i) (noise i) (hN i) (x i)
  letI (i : ι) : IsProbabilityMeasure (Q i) := by
    dsimp [Q]
    infer_instance
  letI (i : ι) : IsProbabilityMeasure ((Q i).withDensity (f i)) := (h i) ▸ inferInstance
  have hRow : gaussianRow noise x = Measure.pi (fun i => (Q i).withDensity (f i)) := by
    unfold gaussianRow
    congr 1
    exact funext h
  rw [hRow, product_of_coordinate_densities Q hf]
  congr 1
  funext y
  unfold parallelLogLikelihood
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]

theorem gaussianRow_likelihood_memLp (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i) (x : ι → ℝ) :
    MemLp (parallelLogLikelihood noise power x) 2 (gaussianRow noise x) := by
  unfold parallelLogLikelihood gaussianRow
  apply memLp_finset_sum
  intro i _
  have hi := AWGN.letterLikelihood_memLp (power i) (noise i) (hN i) (x i)
  rw [← (measurePreserving_eval (fun j => gaussianReal (x j) (noise j)) i).map_eq] at hi
  exact hi.comp_of_map (measurable_pi_apply i).aemeasurable

theorem gaussianRow_likelihood_mean (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i) (x : ι → ℝ) :
    (∫ y, parallelLogLikelihood noise power x y ∂gaussianRow noise x) =
      ∑ i, (AWGN.capacityValue (power i) (noise i) + (x i ^ 2 - power i) / (2 * (↑(power i) + noise i))) := by
  unfold parallelLogLikelihood gaussianRow
  let μ (i : ι) := gaussianReal (x i) (noise i)
  have hEval (i : ι) := measurePreserving_eval μ i
  have hm (i : ι) : Integrable (fun y : ι → ℝ => AWGN.letterLogLikelihood (power i) (noise i) (x i) (y i))
      (Measure.pi μ) := by
    have h := (AWGN.letterLikelihood_memLp (power i) (noise i) (hN i) (x i)).integrable (by norm_num)
    change Integrable _ (μ i) at h
    rw [← (hEval i).map_eq] at h
    exact h.comp_measurable (measurable_pi_apply i)
  rw [integral_finset_sum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := integral_map (μ := Measure.pi μ) (measurable_pi_apply i).aemeasurable
    (AWGN.measurable_letterLogLikelihood_fixed (power i) (noise i) (x i)).aestronglyMeasurable
  rw [(hEval i).map_eq] at h
  exact h.symm.trans (AWGN.letterLikelihood_mean (power i) (noise i) (hN i) (x i))

theorem gaussianRow_likelihood_variance (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i) (x : ι → ℝ) :
    Var[parallelLogLikelihood noise power x; gaussianRow noise x] =
      ∑ i, ((noise i : ℝ) * x i ^ 2 / ((power i : ℝ) + noise i)^2 +
        (power i : ℝ)^2 / (2 * ((power i : ℝ) + noise i)^2)) := by
  have hSum : parallelLogLikelihood noise power x =
      ∑ i, (fun y : ι → ℝ => AWGN.letterLogLikelihood (power i) (noise i) (x i) (y i)) := by
    funext y
    rw [parallelLogLikelihood, Finset.sum_apply]
  rw [hSum, gaussianRow, variance_sum_pi (fun i => AWGN.letterLikelihood_memLp (power i) (noise i) (hN i) (x i))]
  exact Finset.sum_congr rfl fun i _ => AWGN.letterLikelihood_variance (power i) (noise i) (hN i) (x i)

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
