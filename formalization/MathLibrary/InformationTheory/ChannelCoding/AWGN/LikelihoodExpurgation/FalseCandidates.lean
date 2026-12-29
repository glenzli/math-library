import MathLibrary.InformationTheory.ChannelCoding.AWGN.LikelihoodExpurgation.GaussianLikelihood

/-!
# Independent candidate words and threshold decoding
-/

open scoped BigOperators ENNReal NNReal MeasureTheory
open Classical MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

theorem independentWords_pairCoordinates {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Fin n → Measure α) (Q : Fin n → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ((Measure.pi P).prod (Measure.pi Q)).map (fun w i => (w.1 i,w.2 i)) =
      Measure.pi (fun i => (P i).prod (Q i)) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  let zip (w : (Fin n → α) × (Fin n → β)) i := (w.1 i,w.2 i)
  have hz : Measurable zip := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  change ((Measure.pi P).prod (Measure.pi Q)).map zip (univ.pi s) = _
  rw [Measure.map_apply hz (MeasurableSet.univ_pi hs),Measure.prod_apply (hz (MeasurableSet.univ_pi hs))]
  have hpre (x : Fin n → α) :
      Prod.mk x ⁻¹' (zip ⁻¹' univ.pi s) = univ.pi (fun i => Prod.mk (x i) ⁻¹' s i) := by
    ext y
    simp [zip]
  simp_rw [hpre,Measure.pi_pi]
  let g (i : Fin n) (x : α) := Q i (Prod.mk x ⁻¹' s i)
  have hg (i : Fin n) : Measurable (g i) := measurable_measure_prodMk_left (hs i)
  have hInd := iIndepFun_pi (μ := P) (X := g) fun i => (hg i).aemeasurable
  have hM (i : Fin n) : Measurable (fun x : Fin n → α => g i (x i)) :=
    (hg i).comp (measurable_pi_apply i)
  change (∫⁻ x, ∏ i, g i (x i) ∂Measure.pi P) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hInd hM]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    _ = ∫⁻ x, g i x ∂(Measure.pi P).map (Function.eval i) :=
      (lintegral_map (hg i) (measurable_pi_apply i)).symm
    _ = _ := by
      rw [(measurePreserving_eval P i).map_eq,Measure.prod_apply (hs i)]

theorem gaussianWord_inputPlusNoise {n : ℕ} (P N : ℝ≥0) :
    ((gaussianWord n P).prod (gaussianWord n N)).map (fun w => w.1+w.2) = gaussianWord n (P+N) := by
  let zip (w : Word n × Word n) i := (w.1 i,w.2 i)
  let addWords (w : Fin n → ℝ × ℝ) i := (w i).1+(w i).2
  have hz : Measurable zip := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hadd : Measurable addWords := measurable_pi_lambda _ fun i =>
    (measurable_fst.add measurable_snd).comp (measurable_pi_apply i)
  change ((gaussianWord n P).prod (gaussianWord n N)).map (addWords ∘ zip) = _
  rw [← Measure.map_map hadd hz]
  change ((((Measure.pi fun _ : Fin n => gaussianReal 0 P).prod
    (Measure.pi fun _ : Fin n => gaussianReal 0 N)).map zip)).map addWords = _
  rw [independentWords_pairCoordinates]
  change (Measure.pi (fun _ : Fin n => (gaussianReal 0 P).prod (gaussianReal 0 N))).map
    (fun w i => (w i).1+(w i).2) = _
  have hf : Measurable (fun w : ℝ × ℝ => w.1+w.2) := measurable_fst.add measurable_snd
  rw [Measure.pi_map_pi fun _ => hf.aemeasurable]
  unfold gaussianWord
  congr 1
  funext i
  change (gaussianReal 0 P) ∗ (gaussianReal 0 N) = _
  rw [gaussianReal_conv_gaussianReal,zero_add]

def competitors {n M : ℕ} (P N : ℝ≥0) (γ : ℝ) (J : Finset (Fin M)) :
    Set ((Fin M → Word n) × Word n) :=
  ⋃ j ∈ J, {w | γ < wordLogLikelihood P N (w.1 j) w.2}

theorem measurableSet_competitors {n M : ℕ} (P N : ℝ≥0) (γ : ℝ) (J : Finset (Fin M)) :
    MeasurableSet (competitors (n := n) P N γ J) := by
  let A (j : Fin M) : Set ((Fin M → Word n) × Word n) :=
    {w | γ < wordLogLikelihood P N (w.1 j) w.2}
  have hA (j : Fin M) : MeasurableSet (A j) := by
    let f := fun w : (Fin M → Word n) × Word n => (w.1 j,w.2)
    have hm : Measurable f := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    have hS : MeasurableSet {w : Word n × Word n | γ < wordLogLikelihood P N w.1 w.2} :=
      measurableSet_lt measurable_const (measurable_wordLogLikelihood P N)
    change MeasurableSet (f ⁻¹' {w | γ < wordLogLikelihood P N w.1 w.2})
    exact hm hS
  exact Finset.measurableSet_biUnion J (fun j _ => hA j)

theorem independent_candidate_hit {n : ℕ} (P N : ℝ≥0) (hN : 0 < N)
    (R : Measure (Word n)) [IsProbabilityMeasure R] (γ : ℝ) :
    (R.prod (gaussianWord n (P+N))).real {w | γ < wordLogLikelihood P N w.1 w.2} ≤ Real.exp (-γ) := by
  let Q := gaussianWord n (P+N)
  let s := {w : Word n × Word n | γ < wordLogLikelihood P N w.1 w.2}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (measurable_wordLogLikelihood P N)
  change (R.prod Q).real s ≤ _
  have hb (x : Word n) : Q (Prod.mk x ⁻¹' s) ≤ ENNReal.ofReal (Real.exp (-γ)) := by
    have h := reference_word_high_likelihood_le P N hN x γ
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact h
  have h : R.prod Q s ≤ ENNReal.ofReal (Real.exp (-γ)) := by
    rw [Measure.prod_apply hs]
    exact (lintegral_mono hb).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  simpa only [Measure.real,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem competitors_union_bound {n M : ℕ} (P N : ℝ≥0) (hN : 0 < N) (γ : ℝ) (J : Finset (Fin M)) :
    ((Measure.pi fun _ : Fin M => gaussianWord n P).prod (gaussianWord n (P+N))).real
      (competitors P N γ J) ≤ (J.card:ℝ)*Real.exp (-γ) := by
  let A := Measure.pi (fun _ : Fin M => gaussianWord n P)
  let Q := gaussianWord n (P+N)
  let S : Set (Word n × Word n) := {w | γ < wordLogLikelihood P N w.1 w.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_wordLogLikelihood P N)
  have hOne (j : Fin M) : (A.prod Q).real {w | γ < wordLogLikelihood P N (w.1 j) w.2} ≤
      Real.exp (-γ) := by
    have hf : Measurable (fun w : (Fin M → Word n) × Word n => (w.1 j,w.2)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    have hp : (A.prod Q).map (fun w => (w.1 j,w.2)) = (gaussianWord n P).prod Q := by
      change (A.prod Q).map (Prod.map (Function.eval j) id) = _
      rw [← Measure.map_prod_map _ _ (measurable_pi_apply j) measurable_id,Measure.map_id,
        (measurePreserving_eval (fun _ : Fin M => gaussianWord n P) j).map_eq]
    change ((A.prod Q) ((fun w => (w.1 j,w.2)) ⁻¹' S)).toReal ≤ _
    rw [← Measure.map_apply hf hS,hp]
    exact independent_candidate_hit P N hN _ γ
  change (A.prod Q).real (competitors P N γ J) ≤ _
  unfold competitors
  refine (measureReal_biUnion_finset_le J _).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (fun j (_ : j ∈ J) => hOne j)

def uniquePass {Ω : Type*} {M : ℕ} (scores : Fin M → Ω → ℝ) (γ : ℝ) (m : Fin M) : Set Ω :=
  {w | γ < scores m w ∧ ∀ j, j ≠ m → scores j w ≤ γ}

def thresholdDecoder {Ω : Type*} {M : ℕ} (scores : Fin M → Ω → ℝ) (γ : ℝ)
    (fallback : Fin M) (w : Ω) : Fin M :=
  if h : ∃ m, w ∈ uniquePass scores γ m then Classical.choose h else fallback

theorem thresholdDecoder_eq_of_unique {Ω : Type*} {M : ℕ} {scores : Fin M → Ω → ℝ} {γ : ℝ}
    {m fallback : Fin M} {w : Ω} (h : w ∈ uniquePass scores γ m) :
    thresholdDecoder scores γ fallback w = m := by
  have hh : ∃ j, w ∈ uniquePass scores γ j := ⟨m,h⟩
  rw [thresholdDecoder,dif_pos hh]
  by_contra hn
  exact (not_lt_of_ge (h.2 _ hn)) (Classical.choose_spec hh).1

theorem measurableSet_uniquePass {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {scores : Fin M → Ω → ℝ}
    (hs : ∀ j, Measurable (scores j)) (γ : ℝ) (m : Fin M) : MeasurableSet (uniquePass scores γ m) := by
  have he : uniquePass scores γ m =
      {w | γ < scores m w} ∩ ⋂ j, ⋂ (_ : j ≠ m), {w | scores j w ≤ γ} := by
    ext w
    simp [uniquePass]
  rw [he]
  exact (measurableSet_lt measurable_const (hs m)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_le (hs j) measurable_const)

theorem measurable_thresholdDecoder {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {scores : Fin M → Ω → ℝ}
    (hs : ∀ j, Measurable (scores j)) (γ : ℝ) (fallback : Fin M) :
    Measurable (thresholdDecoder scores γ fallback) := by
  apply measurable_to_countable'
  intro j
  have he : {w | thresholdDecoder scores γ fallback w = j} =
      uniquePass scores γ j ∪ if j = fallback then (⋃ i, uniquePass scores γ i)ᶜ else ∅ := by
    ext w
    by_cases h : ∃ i, w ∈ uniquePass scores γ i
    · obtain ⟨i,hi⟩ := h
      have hh : w ∈ ⋃ k, uniquePass scores γ k := mem_iUnion.mpr ⟨i,hi⟩
      have hd := thresholdDecoder_eq_of_unique (fallback := fallback) hi
      constructor
      · intro hw
        exact Or.inl ((hd.symm.trans hw) ▸ hi)
      · rintro (hm | hm)
        · exact thresholdDecoder_eq_of_unique hm
        · split at hm
          · exact (hm hh).elim
          · exact hm.elim
    · have hdecode : thresholdDecoder scores γ fallback w = fallback := by simp [thresholdDecoder,h]
      have hnot : w ∈ (⋃ i, uniquePass scores γ i)ᶜ := fun hw => h (mem_iUnion.mp hw)
      by_cases hj : j = fallback
      · subst j
        exact ⟨fun _ => Or.inr (by simpa only [if_pos rfl] using hnot),fun _ => hdecode⟩
      · have hj' : fallback ≠ j := Ne.symm hj
        simp [hdecode,hj,hj',show w ∉ uniquePass scores γ j from fun hw => h ⟨j,hw⟩]
  change MeasurableSet {w | thresholdDecoder scores γ fallback w = j}
  rw [he]
  exact (measurableSet_uniquePass hs γ j).union (by
    split
    · exact (MeasurableSet.iUnion fun i => measurableSet_uniquePass hs γ i).compl
    · exact MeasurableSet.empty)

theorem thresholdError_subset {Ω : Type*} {M : ℕ} {scores : Fin M → Ω → ℝ} {γ : ℝ}
    {m fallback : Fin M} :
    {w | thresholdDecoder scores γ fallback w ≠ m} ⊆
      {w | scores m w ≤ γ} ∪ ⋃ j ≠ m, {w | γ < scores j w} := by
  intro w hw
  by_cases h : scores m w ≤ γ
  · exact Or.inl h
  · by_cases hc : ∃ j, j ≠ m ∧ γ < scores j w
    · obtain ⟨j,hj,hpass⟩ := hc
      exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hpass⟩⟩)
    · exact False.elim (hw (thresholdDecoder_eq_of_unique
        (show w ∈ uniquePass scores γ m from ⟨lt_of_not_ge h,fun j hj => le_of_not_gt
          (fun hpass => hc ⟨j,hj,hpass⟩)⟩)))

/-- Math Workspace anchor: #h-1f6079ccc4e3851b

With a Gaussian output drawn independently of each wrong candidate, an
individual threshold event has probability at most exp(-0.4n), and the
union probability is at most exp(-0.1n) at the stated message count.
Decoder errors are additionally covered by the true-word miss event. -/
theorem awgn_wrong_candidates_exercise_17_3 {n M : ℕ} (P N : ℝ≥0) (hN : 0 < N)
    (hM : (M:ℝ) ≤ Real.exp (0.3*(n:ℝ))) :
    (∀ j : Fin M,
      ((Measure.pi fun _ : Fin M => gaussianWord n P).prod (gaussianWord n (P+N))).real
        (competitors P N (0.4*(n:ℝ)) {j}) ≤ Real.exp (-(0.4*(n:ℝ)))) ∧
    (∀ J : Finset (Fin M),
      ((Measure.pi fun _ : Fin M => gaussianWord n P).prod (gaussianWord n (P+N))).real
        (competitors P N (0.4*(n:ℝ)) J) ≤ Real.exp (-(0.1*(n:ℝ)))) ∧
    (∀ (m fallback : Fin M) (T : Fin M → Word n),
      {y | thresholdDecoder (fun j => wordLogLikelihood P N (T j)) (0.4*(n:ℝ)) fallback y ≠ m} ⊆
        {y | wordLogLikelihood P N (T m) y ≤ 0.4*(n:ℝ)} ∪
          ⋃ j ≠ m, {y | 0.4*(n:ℝ) < wordLogLikelihood P N (T j) y}) := by
  refine ⟨?_,?_,fun _ _ _ => thresholdError_subset⟩
  · intro j
    simpa using competitors_union_bound P N hN (0.4*(n:ℝ)) {j}
  · intro J
    have hj : (J.card:ℝ) ≤ (M:ℝ) := by
      exact_mod_cast (J.card_le_univ.trans_eq (Fintype.card_fin M))
    calc
      _ ≤ (J.card:ℝ)*Real.exp (-(0.4*(n:ℝ))) := competitors_union_bound P N hN _ J
      _ ≤ Real.exp (0.3*(n:ℝ))*Real.exp (-(0.4*(n:ℝ))) :=
        mul_le_mul_of_nonneg_right (hj.trans hM) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN
