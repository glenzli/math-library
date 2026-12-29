import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.FixedWord.ProductLikelihood

/-!
# The additive Gaussian joint law used by the Gaussian coding ensemble
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Classical MeasureTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.ChannelCoding

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

private def addNoiseCoordinates (w : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (w.1, w.1 + w.2)

omit [Fintype ι] in
private theorem measurable_addNoiseCoordinates :
    Measurable (addNoiseCoordinates : ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ)) :=
  measurable_fst.prodMk (measurable_fst.add measurable_snd)

def gaussianChannelJoint (noise : ι → ℝ≥0) (input : Measure (ι → ℝ)) :
    Measure ((ι → ℝ) × (ι → ℝ)) :=
  (input.prod (gaussianRow noise 0)).map addNoiseCoordinates

instance gaussianChannelJoint_probability (noise : ι → ℝ≥0) (input : Measure (ι → ℝ))
    [IsProbabilityMeasure input] : IsProbabilityMeasure (gaussianChannelJoint noise input) :=
  (input.prod (gaussianRow noise 0)).isProbabilityMeasure_map measurable_addNoiseCoordinates.aemeasurable

theorem gaussianChannelJoint_fst (noise : ι → ℝ≥0) (input : Measure (ι → ℝ))
    [IsProbabilityMeasure input] : (gaussianChannelJoint noise input).fst = input := by
  change ((input.prod (gaussianRow noise 0)).map addNoiseCoordinates).map Prod.fst = _
  rw [Measure.map_map measurable_fst measurable_addNoiseCoordinates]
  change (input.prod (gaussianRow noise 0)).map Prod.fst = input
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem gaussianRow_from_centered (noise : ι → ℝ≥0) (x : ι → ℝ) :
    (gaussianRow noise 0).map (fun z => x + z) = gaussianRow noise x := by
  let f (i : ι) (z : ℝ) := x i + z
  change (Measure.pi (fun i => gaussianReal 0 (noise i))).map (fun z i => f i (z i)) = gaussianRow noise x
  have hf (i : ι) : Measurable (f i) := measurable_const.add measurable_id
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  unfold gaussianRow
  congr 1
  funext i
  change (gaussianReal 0 (noise i)).map (fun z : ℝ => x i + z) = _
  rw [gaussianReal_map_const_add, zero_add]

theorem gaussianChannelJoint_apply (noise : ι → ℝ≥0) (input : Measure (ι → ℝ))
    [IsProbabilityMeasure input] {s : Set ((ι → ℝ) × (ι → ℝ))} (hs : MeasurableSet s) :
    gaussianChannelJoint noise input s = ∫⁻ x, gaussianRow noise x (Prod.mk x ⁻¹' s) ∂input := by
  rw [gaussianChannelJoint, Measure.map_apply measurable_addNoiseCoordinates hs,
    Measure.prod_apply (measurable_addNoiseCoordinates hs)]
  apply lintegral_congr
  intro x
  have ha : Measurable (fun z : ι → ℝ => x + z) := measurable_const.add measurable_id
  rw [← gaussianRow_from_centered noise x, Measure.map_apply ha (measurable_prodMk_left hs)]
  rfl

theorem gaussianChannelJoint_withDensity (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    (input : Measure (ι → ℝ)) [IsProbabilityMeasure input] :
    gaussianChannelJoint noise input =
      (input.prod (gaussianReference noise power)).withDensity
        (fun w => ENNReal.ofReal (Real.exp (parallelLogLikelihood noise power w.1 w.2))) := by
  let f (w : (ι → ℝ) × (ι → ℝ)) := ENNReal.ofReal (Real.exp (parallelLogLikelihood noise power w.1 w.2))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_parallelLogLikelihood noise power).exp
  refine Measure.ext fun s hs => ?_
  change gaussianChannelJoint noise input s = ((input.prod (gaussianReference noise power)).withDensity f) s
  rw [gaussianChannelJoint_apply noise input hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ ((hf.indicator hs).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [gaussianRow_withDensity noise power hN x, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  apply lintegral_congr
  intro y
  by_cases h : (x, y) ∈ s <;> simp [f, h, Set.indicator]

theorem gaussianInput_noise_coordinates (noise power : ι → ℝ≥0) :
    ((gaussianRow power 0).prod (gaussianRow noise 0)).map
      (fun w i => (w.1 i, w.2 i)) =
      Measure.pi (fun i => AWGN.gaussianInputNoisePair (power i) (noise i)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun i => gaussianReal 0 (power i)) (fun i => gaussianReal 0 (noise i))).map_eq
  change (Measure.pi (fun i => AWGN.gaussianInputNoisePair (power i) (noise i))).map e =
    (gaussianRow power 0).prod (gaussianRow noise 0) at h
  change ((gaussianRow power 0).prod (gaussianRow noise 0)).map e.symm = _
  rw [← h, e.map_symm_map]

theorem gaussianChannelJoint_gaussian_snd (noise power : ι → ℝ≥0) :
    (gaussianChannelJoint noise (gaussianRow power 0)).snd = gaussianReference noise power := by
  let zip (w : (ι → ℝ) × (ι → ℝ)) i := (w.1 i, w.2 i)
  let addCoords (w : ι → ℝ × ℝ) i := (w i).1 + (w i).2
  have hz : Measurable zip := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm.measurable
  have ha : Measurable (fun w : ℝ × ℝ => w.1 + w.2) := measurable_fst.add measurable_snd
  have hadd : Measurable addCoords := measurable_pi_lambda _ fun i => ha.comp (measurable_pi_apply i)
  change (((gaussianRow power 0).prod (gaussianRow noise 0)).map addNoiseCoordinates).map Prod.snd = _
  rw [Measure.map_map measurable_snd measurable_addNoiseCoordinates]
  change ((gaussianRow power 0).prod (gaussianRow noise 0)).map (addCoords ∘ zip) = _
  rw [← Measure.map_map hadd hz, gaussianInput_noise_coordinates]
  change (Measure.pi (fun i => AWGN.gaussianInputNoisePair (power i) (noise i))).map
    (fun w i => (w i).1 + (w i).2) = gaussianReference noise power
  rw [Measure.pi_map_pi (fun _ => ha.aemeasurable)]
  unfold gaussianReference gaussianRow
  congr 1
  funext i
  change ((gaussianReal 0 (power i)).prod (gaussianReal 0 (noise i))).map (fun z => z.1 + z.2) = _
  rw [← MeasureTheory.Measure.conv, gaussianReal_conv_gaussianReal, zero_add]
  rfl

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
