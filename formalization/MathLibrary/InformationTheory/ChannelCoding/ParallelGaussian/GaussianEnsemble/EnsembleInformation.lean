import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.GaussianEnsemble.JointLaw
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.JointInformation.DataProcessing

/-!
# Mutual information of the independent Gaussian coding ensemble
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Classical MeasureTheory ProbabilityTheory InformationTheory Set
open MathLibrary.InformationTheory.ChannelCoding
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

def ensembleNoiseLikelihood (noise power : ι → ℝ≥0) (w : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  parallelLogLikelihood noise power w.1 (w.1 + w.2)

theorem gaussianEnsemble_likelihood_moments (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i) :
    let A := (gaussianRow power 0).prod (gaussianRow noise 0)
    let L := ensembleNoiseLikelihood noise power
    MemLp L 2 A ∧ (∫ w, L w ∂A) = (∑ i, AWGN.capacityValue (power i) (noise i)) ∧
      Var[L; A] = ∑ i, (power i : ℝ) / ((power i : ℝ) + noise i) := by
  let A := (gaussianRow power 0).prod (gaussianRow noise 0)
  let Q (i : ι) := AWGN.gaussianInputNoisePair (power i) (noise i)
  let f (i : ι) (w : ℝ × ℝ) :=
    AWGN.letterLogLikelihood (power i) (noise i) w.1 (w.1 + w.2)
  let zip (w : (ι → ℝ) × (ι → ℝ)) i := (w.1 i, w.2 i)
  let F (w : ι → ℝ × ℝ) := ∑ i, f i (w i)
  have hz : Measurable zip := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm.measurable
  have hmap : A.map zip = Measure.pi Q := gaussianInput_noise_coordinates noise power
  have hfm (i : ι) : Measurable (f i) :=
    (AWGN.measurable_letterLogLikelihood (power i) (noise i)).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hF : Measurable F :=
    Finset.measurable_fun_sum _ fun i _ => (hfm i).comp (measurable_pi_apply i)
  have hfl (i : ι) := AWGN.gaussianInputLikelihood_moments (power i) (noise i) (hN i)
  have hMem (i : ι) : MemLp (f i) 2 (Q i) := (hfl i).1
  have hi (i : ι) : Integrable (fun w : ι → ℝ × ℝ => f i (w i)) (Measure.pi Q) := by
    have h := (hMem i).integrable (by norm_num)
    rw [← (measurePreserving_eval Q i).map_eq] at h
    exact h.comp_measurable (measurable_pi_apply i)
  have hFL : MemLp F 2 (Measure.pi Q) := by
    refine memLp_finset_sum _ fun i _ => ?_
    have h := hMem i
    rw [← (measurePreserving_eval Q i).map_eq] at h
    exact h.comp_of_map (measurable_pi_apply i).aemeasurable
  have hE : (∫ w, F w ∂Measure.pi Q) = ∑ i, AWGN.capacityValue (power i) (noise i) := by
    unfold F
    rw [integral_finset_sum _ (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := integral_map (μ := Measure.pi Q)
      (measurable_pi_apply i).aemeasurable (hfm i).aestronglyMeasurable
    rw [(measurePreserving_eval Q i).map_eq] at h
    exact h.symm.trans (hfl i).2.1
  have hV : Var[F; Measure.pi Q] = ∑ i, (power i : ℝ) / ((power i : ℝ) + noise i) := by
    have h : F = ∑ i, (fun w : ι → ℝ × ℝ => f i (w i)) := by
      funext w
      change (∑ i, f i (w i)) = _
      rw [Finset.sum_apply]
    rw [h, variance_sum_pi hMem]
    exact Finset.sum_congr rfl fun i _ => (hfl i).2.2
  have hLL : ensembleNoiseLikelihood noise power = F ∘ zip := rfl
  rw [← hmap] at hFL hE hV
  dsimp only
  rw [hLL]
  refine ⟨hFL.comp_of_map hz.aemeasurable, ?_, ?_⟩
  · exact (integral_map hz.aemeasurable hF.aestronglyMeasurable).symm.trans hE
  · exact (variance_map hF.aemeasurable hz.aemeasurable).symm.trans hV

theorem gaussianEnsemble_likelihood_mean_one (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i) :
    (∫⁻ w : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal (Real.exp (parallelLogLikelihood noise power w.1 w.2))
      ∂(gaussianRow power 0).prod (gaussianReference noise power)) = 1 := by
  have h := congrArg (fun μ : Measure ((ι → ℝ) × (ι → ℝ)) => μ univ)
    (gaussianChannelJoint_withDensity noise power hN (gaussianRow power 0))
  change gaussianChannelJoint noise (gaussianRow power 0) univ =
    ((gaussianRow power 0).prod (gaussianReference noise power)).withDensity _ univ at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
  exact h.symm

/-- Math Workspace anchor: #h-88eb0c6abaad6c55

With independent Gaussian inputs and noise, the actual mutual information
of one vector is the sum of the scalar Gaussian information values. -/
theorem parallel_gaussian_ensemble_information (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i) :
    jointInformation (gaussianChannelJoint noise (gaussianRow power 0)) =
      ENNReal.ofReal (∑ i, AWGN.capacityValue (power i) (noise i)) := by
  let input := gaussianRow power 0
  let Q := input.prod (gaussianReference noise power)
  let J := gaussianChannelJoint noise input
  let L (w : (ι → ℝ) × (ι → ℝ)) := parallelLogLikelihood noise power w.1 w.2
  let density (w : (ι → ℝ) × (ι → ℝ)) := ENNReal.ofReal (Real.exp (L w))
  have hL : Measurable L := measurable_parallelLogLikelihood noise power
  have hd : Measurable density := ENNReal.measurable_ofReal.comp hL.exp
  have hJ : J = Q.withDensity density := gaussianChannelJoint_withDensity noise power hN input
  have hAC : J ≪ Q := hJ.symm ▸ withDensity_absolutelyContinuous Q density
  have hRN : J.rnDeriv Q =ᵐ[Q] density := by
    rw [hJ]
    exact Measure.rnDeriv_withDensity Q hd
  have hLog : llr J Q =ᵐ[J] L := by
    filter_upwards [hAC.ae_le hRN] with w hw
    rw [llr, hw]
    exact (congrArg Real.log (ENNReal.toReal_ofReal (Real.exp_nonneg (L w)))).trans (Real.log_exp _)
  let A := input.prod (gaussianRow noise 0)
  let T (w : (ι → ℝ) × (ι → ℝ)) := (w.1, w.1 + w.2)
  have hT : Measurable T := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hMap : A.map T = J := rfl
  obtain ⟨hMem, hMean, _⟩ := gaussianEnsemble_likelihood_moments noise power hN
  have hi : Integrable L J := by
    rw [← hMap]
    exact (integrable_map_measure hL.aestronglyMeasurable hT.aemeasurable).mpr
      (hMem.integrable (by norm_num))
  have hExp : (∫ w, L w ∂J) = ∑ i, AWGN.capacityValue (power i) (noise i) := by
    rw [← hMap, integral_map hT.aemeasurable hL.aestronglyMeasurable]
    exact hMean
  have hI : Integrable (llr J Q) J := hi.congr hLog.symm
  have hfin : klDiv J Q ≠ ⊤ := klDiv_ne_top hAC hI
  change jointInformation J = _
  rw [jointInformation, gaussianChannelJoint_fst, gaussianChannelJoint_gaussian_snd]
  change klDiv J Q = _
  rw [← ENNReal.ofReal_toReal hfin, toReal_klDiv_of_measure_eq hAC
    (show J univ = Q univ by rw [measure_univ, measure_univ]), integral_congr_ae hLog, hExp]

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
