import MathLibrary.InformationTheory.ChannelCoding.AWGN.Achievability.RandomSampling
import MathLibrary.InformationTheory.ChannelCoding.AWGN.LikelihoodExpurgation.Expurgation

/-!
# A Gaussian random codebook with simultaneous error and energy control
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

def thresholdCode {n M : ℕ} (T : Codebook n M) (S N : ℝ≥0) (γ : ℝ) (fallback : Fin M) :
    Code n M where
  encode := T
  decode := thresholdDecoder (fun j => wordLogLikelihood S N (T j)) γ fallback
  measurable_decode := measurable_thresholdDecoder
    (fun j => measurable_wordLogLikelihood_fixed S N (T j)) γ fallback

private def randomScores {n M : ℕ} (S N : ℝ≥0) (m j : Fin M)
    (w : Codebook n M × Word n) : ℝ :=
  wordLogLikelihood S N (w.1 j) (w.1 m+w.2)

private theorem measurable_randomScores {n M : ℕ} (S N : ℝ≥0) (m j : Fin M) :
    Measurable (randomScores (n := n) S N m j) := by
  let f : Codebook n M × Word n → Word n × Word n :=
    fun w => (w.1 j,w.1 m+w.2)
  have h₁ : Measurable (fun w : Codebook n M × Word n => w.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have h₂ : Measurable (fun w : Codebook n M × Word n => w.1 m+w.2) :=
    ((measurable_pi_apply m).comp measurable_fst).add measurable_snd
  change Measurable ((fun w : Word n × Word n => wordLogLikelihood S N w.1 w.2) ∘ f)
  exact (measurable_wordLogLikelihood (n := n) S N).comp (show Measurable f from h₁.prodMk h₂)

private def randomErrorEvent {n M : ℕ} (S N : ℝ≥0) (γ : ℝ) (fallback m : Fin M) :
    Set (Codebook n M × Word n) :=
  {w | thresholdDecoder (randomScores S N m) γ fallback w ≠ m}

private theorem measurableSet_randomErrorEvent {n M : ℕ} (S N : ℝ≥0) (γ : ℝ) (fallback m : Fin M) :
    MeasurableSet (randomErrorEvent (n := n) S N γ fallback m) := by
  let f := thresholdDecoder (randomScores (n := n) S N m) γ fallback
  have hf : Measurable f := measurable_thresholdDecoder (measurable_randomScores S N m) γ fallback
  exact (measurableSet_eq_fun hf measurable_const).compl

private theorem messageError_as_noise_section {n M : ℕ} (T : Codebook n M) (S N : ℝ≥0)
    (γ : ℝ) (fallback m : Fin M) :
    (thresholdCode T S N γ fallback).messageError N m =
      (gaussianWord n N).real (Prod.mk T ⁻¹' randomErrorEvent S N γ fallback m) := by
  let C := thresholdCode T S N γ fallback
  let event := {y : Word n | C.decode y ≠ m}
  have hE : MeasurableSet event := (measurableSet_eq_fun C.measurable_decode measurable_const).compl
  have hadd : Measurable (fun z : Word n => T m+z) := measurable_const.add measurable_id
  change (wordRow N (T m) event).toReal = _
  rw [← gaussianWord_add N (T m),Measure.map_apply hadd hE]
  rfl

private theorem messageError_integrable_on_randomCodebook {n M : ℕ} (S N : ℝ≥0) (γ : ℝ)
    (fallback m : Fin M) :
    Integrable (fun T => (thresholdCode T S N γ fallback).messageError N m) (randomCodebook n M S) := by
  simp_rw [messageError_as_noise_section]
  have h := measurable_measure_prodMk_left (ν := gaussianWord n N)
    (measurableSet_randomErrorEvent (n := n) S N γ fallback m)
  refine Integrable.of_bound h.ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun T => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  calc
    _ ≤ (gaussianWord n N).real univ := measureReal_mono (subset_univ _)
    _ = 1 := probReal_univ

private theorem average_messageError_eq_random_event {n M : ℕ} (S N : ℝ≥0) (γ : ℝ)
    (fallback m : Fin M) :
    (∫ T, (thresholdCode T S N γ fallback).messageError N m ∂randomCodebook n M S) =
      ((randomCodebook n M S).prod (gaussianWord n N)).real (randomErrorEvent S N γ fallback m) := by
  let Z := gaussianWord n N
  let E := randomErrorEvent (n := n) S N γ fallback m
  have hE := measurableSet_randomErrorEvent (n := n) S N γ fallback m
  simp_rw [messageError_as_noise_section]
  change (∫ T, (Z (Prod.mk T ⁻¹' E)).toReal ∂randomCodebook n M S) =
    ((randomCodebook n M S).prod Z E).toReal
  rw [Measure.prod_apply hE]
  exact integral_toReal
    (measurable_measure_prodMk_left (ν := Z) hE).aemeasurable
    (.of_forall fun _ => measure_lt_top _ _)

set_option maxHeartbeats 1100000 in
private theorem random_error_event_le {n M : ℕ} (S N : ℝ≥0) (hN : 0 < N) (hn : 0 < n)
    {r τ : ℝ} (hτ : 0 < τ) (hgap : r+τ ≤ capacityValue S N-τ)
    (hM : (M:ℝ) ≤ Real.exp ((n:ℝ)*r)) (fallback m : Fin M) :
    ((randomCodebook n M S).prod (gaussianWord n N)).real (randomErrorEvent S N ((n:ℝ)*(r+τ)) fallback m) ≤
      ((S:ℝ)/((S:ℝ)+N))/((n:ℝ)*τ^2)+Real.exp (-(n:ℝ)*τ) := by
  let J := (Finset.univ : Finset (Fin M)).erase m
  let γ := (n:ℝ)*(r+τ)
  let Q := (randomCodebook n M S).prod (gaussianWord n N)
  let A := {w | randomScores (n := n) S N m m w ≤ γ}
  let B (j : Fin M) := {w | γ < randomScores (n := n) S N m j w}
  have hinc : randomErrorEvent (n := n) S N γ fallback m ⊆ A ∪ ⋃ j ∈ J, B j := by
    intro w hw
    have hc := thresholdError_subset (scores := randomScores S N m) (γ := γ)
      (fallback := fallback) (m := m) hw
    rcases hc with ha | hb
    · exact Or.inl ha
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hb
      obtain ⟨hj',hpass⟩ := mem_iUnion.mp hj
      exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hj',Finset.mem_univ j⟩,hpass⟩⟩)
  have hA : Q.real A ≤ ((S:ℝ)/((S:ℝ)+N))/((n:ℝ)*τ^2) := by
    let E := {w : Word n × Word n | wordLogLikelihood S N w.1 (w.1+w.2) ≤ γ}
    have hmap : Measurable (fun w : Codebook n M × Word n => (w.1 m,w.2)) :=
      ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
    let t : Word n × Word n → Word n × Word n := fun w => (w.1,w.1+w.2)
    have hTransform : Measurable t := measurable_fst.prodMk (measurable_fst.add measurable_snd)
    let f := (fun w : Word n × Word n => wordLogLikelihood S N w.1 w.2) ∘ t
    have ht : Measurable f := (measurable_wordLogLikelihood (n := n) S N).comp hTransform
    have hE : MeasurableSet E := by
      change MeasurableSet (f ⁻¹' Iic γ)
      exact ht measurableSet_Iic
    change (Q ((fun w => (w.1 m,w.2)) ⁻¹' E)).toReal ≤ _
    rw [← Measure.map_apply hmap hE,randomCodebook_true_word_and_noise]
    refine (measureReal_mono (s₁ := E)
      (s₂ := {w | wordLogLikelihood S N w.1 (w.1+w.2) ≤ (n:ℝ)*(capacityValue S N-τ)})
      (fun w hw => ?_)).trans (gaussianWord_inputLikelihood_lower_tail S N hN hn hτ)
    exact hw.trans (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _))
  have hB (j : Fin M) (hj : j ∈ J) : Q.real (B j) ≤ Real.exp (-γ) := by
    let E := {w : Word n × Word n | γ < wordLogLikelihood S N w.1 w.2}
    have hmap : Measurable (fun w : Codebook n M × Word n => (w.1 j,w.1 m+w.2)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        (((measurable_pi_apply m).comp measurable_fst).add measurable_snd)
    have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_wordLogLikelihood S N)
    change (Q ((fun w => (w.1 j,w.1 m+w.2)) ⁻¹' E)).toReal ≤ _
    rw [← Measure.map_apply hmap hE,randomCodebook_wrong_word_and_output S N (Finset.mem_erase.mp hj).1]
    exact independent_candidate_hit S N hN _ γ
  have hcard : (J.card:ℝ) ≤ M := by
    exact_mod_cast (J.card_le_univ.trans_eq (Fintype.card_fin M))
  change Q.real (randomErrorEvent S N γ fallback m) ≤ _
  calc
    _ ≤ Q.real A+Q.real (⋃ j ∈ J, B j) := (measureReal_mono hinc).trans (measureReal_union_le _ _)
    _ ≤ ((S:ℝ)/((S:ℝ)+N))/((n:ℝ)*τ^2) + (J.card:ℝ)*Real.exp (-γ) := by
      gcongr
      exact (measureReal_biUnion_finset_le J B).trans
        (by simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hB)
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ Real.exp ((n:ℝ)*r)*Real.exp (-γ) :=
          mul_le_mul_of_nonneg_right (hcard.trans hM) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [γ]; ring

private theorem excess_indicator_integral {n M : ℕ} (S P : ℝ≥0) (m : Fin M) :
    (∫ T : Codebook n M, (if (n:ℝ)*P < wordEnergy (T m) then (1:ℝ) else 0) ∂randomCodebook n M S) =
      (gaussianWord n S).real {x | (n:ℝ)*P < wordEnergy x} := by
  let s : Set (Word n) := {x | (n:ℝ)*P < wordEnergy x}
  let E : Set (Codebook n M) := Function.eval m ⁻¹' s
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_wordEnergy
  have hE : MeasurableSet E := (measurable_pi_apply m) hs
  have hf : (fun T : Codebook n M => if (n:ℝ)*P < wordEnergy (T m) then (1:ℝ) else 0) =
      E.indicator (fun _ => 1) := by funext T; rfl
  rw [hf,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  change ((randomCodebook n M S) (Function.eval m ⁻¹' s)).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply m) hs,randomCodebook_eval]
  rfl

private theorem energyPenalty_integrable_on_randomCodebook {n M : ℕ} (S P N : ℝ≥0)
    (γ : ℝ) (fallback m : Fin M) :
    Integrable (fun T => (thresholdCode T S N γ fallback).energyPenalty P N m) (randomCodebook n M S) := by
  have he : MeasurableSet {T : Codebook n M | (n:ℝ)*P < wordEnergy (T m)} :=
    measurableSet_lt measurable_const (measurable_wordEnergy.comp (measurable_pi_apply m))
  have h := (integrable_const (μ := randomCodebook n M S) (1:ℝ)).indicator he
  exact (messageError_integrable_on_randomCodebook S N γ fallback m).add h

def randomPenaltyBound (n : ℕ) (S P N : ℝ≥0) (τ : ℝ) : ℝ :=
  ((S:ℝ)/((S:ℝ)+N))/((n:ℝ)*τ^2)+Real.exp (-(n:ℝ)*τ)+(2*(S:ℝ)^2)/((n:ℝ)*((P:ℝ)-S)^2)

theorem randomCode_exists_below_penalty {n M : ℕ} {S P N : ℝ≥0} (hN : 0 < N)
    (hP : S < P) (hn : 0 < n) (hM₀ : 0 < M) {r τ η : ℝ} (hτ : 0 < τ)
    (hgap : r+τ ≤ capacityValue S N-τ) (hM : (M:ℝ) ≤ Real.exp ((n:ℝ)*r))
    (hη : randomPenaltyBound n S P N τ < η) :
    ∃ C : Code n M, C.averagePenalty P N ≤ η := by
  let fallback : Fin M := ⟨0,hM₀⟩
  let γ := (n:ℝ)*(r+τ)
  let U := randomCodebook n M S
  let C (T : Codebook n M) := thresholdCode T S N γ fallback
  let F (T : Codebook n M) := (C T).averagePenalty P N
  have hMR : 0 < (M:ℝ) := Nat.cast_pos.mpr hM₀
  have hi (m : Fin M) : Integrable (fun T => (C T).energyPenalty P N m) U :=
    energyPenalty_integrable_on_randomCodebook S P N γ fallback m
  have hF : Integrable F U := by
    change Integrable (fun T => (∑ m, (C T).energyPenalty P N m)/(M:ℝ)) U
    exact (integrable_finset_sum _ fun m _ => hi m).div_const _
  have hm (m : Fin M) : (∫ T, (C T).energyPenalty P N m ∂U) ≤ randomPenaltyBound n S P N τ := by
    have hI : Integrable (fun T : Codebook n M => if (n:ℝ)*P < wordEnergy (T m) then (1:ℝ) else 0) U := by
      have hE : MeasurableSet {T : Codebook n M | (n:ℝ)*P < wordEnergy (T m)} :=
        measurableSet_lt measurable_const (measurable_wordEnergy.comp (measurable_pi_apply m))
      exact (integrable_const (μ := U) (1:ℝ)).indicator hE
    change (∫ T, (C T).messageError N m +
      (if (n:ℝ)*P < wordEnergy (T m) then 1 else 0) ∂U) ≤ _
    rw [integral_add (messageError_integrable_on_randomCodebook S N γ fallback m) hI,
      average_messageError_eq_random_event,excess_indicator_integral]
    exact add_le_add (random_error_event_le S N hN hn hτ hgap hM fallback m) (gaussianWord_energy_tail hn hP)
  have hFmean : (∫ T, F T ∂U) ≤ randomPenaltyBound n S P N τ := by
    change (∫ T, (∑ m, (C T).energyPenalty P N m)/(M:ℝ) ∂U) ≤ _
    rw [integral_div,integral_finset_sum _ fun m _ => hi m]
    apply (div_le_iff₀ hMR).mpr
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ => hm m
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using h
  by_contra! hno
  have hlow : η ≤ (∫ T, F T ∂U) := by
    have h := integral_mono (integrable_const (μ := U) η) hF (fun T => (hno (C T)).le)
    simpa only [integral_const,probReal_univ,one_smul] using h
  exact (hlow.trans hFmean).not_gt hη

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN
