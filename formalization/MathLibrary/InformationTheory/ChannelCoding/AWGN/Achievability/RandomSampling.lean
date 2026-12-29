import MathLibrary.InformationTheory.ChannelCoding.AWGN.Converse.StrongConverse
import MathLibrary.InformationTheory.ChannelCoding.AWGN.LikelihoodExpurgation.FalseCandidates

/-!
# The distributions and deviation bounds for an independent Gaussian codebook
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

abbrev Codebook (n M : ℕ) := Fin M → Word n

def randomCodebook (n M : ℕ) (P : ℝ≥0) : Measure (Codebook n M) :=
  Measure.pi (fun _ => gaussianWord n P)

instance randomCodebook_probability (n M : ℕ) (P : ℝ≥0) :
    IsProbabilityMeasure (randomCodebook n M P) := by
  unfold randomCodebook
  infer_instance

theorem randomCodebook_eval {n M : ℕ} (P : ℝ≥0) (m : Fin M) :
    (randomCodebook n M P).map (Function.eval m) = gaussianWord n P :=
  (measurePreserving_eval (fun _ : Fin M => gaussianWord n P) m).map_eq

theorem randomCodebook_distinct_words {n M : ℕ} (P : ℝ≥0) {j m : Fin M} (hjm : j ≠ m) :
    (randomCodebook n M P).map (fun T => (T j,T m)) =
      (gaussianWord n P).prod (gaussianWord n P) := by
  have h := iIndepFun_pi (μ := fun _ : Fin M => gaussianWord n P)
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have hj : Measurable (fun T : Codebook n M => T j) := measurable_pi_apply j
  have hm : Measurable (fun T : Codebook n M => T m) := measurable_pi_apply m
  have hind : IndepFun (fun T : Codebook n M => T j) (fun T : Codebook n M => T m)
      (randomCodebook n M P) := h.indepFun hjm
  have he := (indepFun_iff_map_prod_eq_prod_map_map hj.aemeasurable hm.aemeasurable).mp hind
  rw [he]
  change ((randomCodebook n M P).map (Function.eval j)).prod
    ((randomCodebook n M P).map (Function.eval m)) = _
  rw [randomCodebook_eval,randomCodebook_eval]

theorem randomCodebook_true_word_and_noise {n M : ℕ} (P N : ℝ≥0) (m : Fin M) :
    ((randomCodebook n M P).prod (gaussianWord n N)).map (fun w => (w.1 m,w.2)) =
      (gaussianWord n P).prod (gaussianWord n N) := by
  change ((randomCodebook n M P).prod (gaussianWord n N)).map (Prod.map (Function.eval m) id) = _
  rw [← Measure.map_prod_map _ _ (measurable_pi_apply m) measurable_id,randomCodebook_eval,Measure.map_id]

theorem randomCodebook_wrong_word_and_output {n M : ℕ} (P N : ℝ≥0) {j m : Fin M} (hjm : j ≠ m) :
    ((randomCodebook n M P).prod (gaussianWord n N)).map (fun w => (w.1 j,w.1 m+w.2)) =
      (gaussianWord n P).prod (gaussianWord n (P+N)) := by
  let Q := gaussianWord n P
  let Z := gaussianWord n N
  let split : Codebook n M × Word n → (Word n × Word n) × Word n :=
    Prod.map (fun T => (T j,T m)) id
  let add : Word n × Word n → Word n := fun w => w.1+w.2
  let a : (Word n × Word n) × Word n ≃ᵐ Word n × (Word n × Word n) := MeasurableEquiv.prodAssoc
  have hsplit : Measurable split := ((measurable_pi_apply j).prodMk (measurable_pi_apply m)).prodMap measurable_id
  have hadd : Measurable add := measurable_fst.add measurable_snd
  change ((randomCodebook n M P).prod Z).map (Prod.map id add ∘ a ∘ split) = _
  rw [← Measure.map_map (measurable_id.prodMap hadd) (a.measurable.comp hsplit),
    ← Measure.map_map a.measurable hsplit]
  change ((((randomCodebook n M P).prod Z).map
    (Prod.map (fun T => (T j,T m)) id)).map a).map (Prod.map id add) = _
  have hpair : Measurable (fun T : Codebook n M => (T j,T m)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply m)
  rw [← Measure.map_prod_map _ _ hpair measurable_id,Measure.map_id,randomCodebook_distinct_words P hjm,
    (measurePreserving_prodAssoc Q Q Z).map_eq,
    ← Measure.map_prod_map _ _ measurable_id hadd,Measure.map_id,gaussianWord_inputPlusNoise]

private theorem gaussianWord_energy_moments (n : ℕ) (P : ℝ≥0) :
    MemLp (wordEnergy (n := n)) 2 (gaussianWord n P) ∧
      (∫ x, wordEnergy x ∂gaussianWord n P) = (n:ℝ)*P ∧
      Var[wordEnergy;gaussianWord n P] = (n:ℝ)*(2*(P:ℝ)^2) := by
  have hPos (i : Fin n) : MemLp (fun x : Word n => (x i)^2) 2 (gaussianWord n P) := by
    have h := gaussian_square_memLp P
    rw [← gaussianWord_eval P i] at h
    exact h.comp_of_map (measurable_pi_apply i).aemeasurable
  refine ⟨memLp_finset_sum _ fun i _ => hPos i,?_,?_⟩
  · unfold wordEnergy
    rw [integral_finset_sum _ fun i _ => (hPos i).integrable (by norm_num)]
    have hE (i : Fin n) : (∫ x : Word n, (x i)^2 ∂gaussianWord n P) = (P:ℝ) := by
      calc
        _ = ∫ z : ℝ, z^2 ∂(gaussianWord n P).map (Function.eval i) :=
          (integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)).symm
        _ = _ := by rw [gaussianWord_eval,gaussian_integral_square]
    simp only [hE,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · have hE : wordEnergy (n := n) = ∑ i, (fun x : Word n => (x i)^2) := by
      funext x
      rw [wordEnergy,Finset.sum_apply]
    rw [hE,gaussianWord,variance_sum_pi (fun _ => gaussian_square_memLp P)]
    simp only [gaussian_variance_square,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem gaussianWord_energy_tail {n : ℕ} {P T : ℝ≥0} (hn : 0 < n) (hP : T < P) :
    (gaussianWord n T).real {x | (n:ℝ)*P < wordEnergy x} ≤
      (2*(T:ℝ)^2)/((n:ℝ)*((P:ℝ)-T)^2) := by
  have hgap := sub_pos.mpr (NNReal.coe_lt_coe.mpr hP)
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hlp,hm,hv⟩ := gaussianWord_energy_moments n T
  have h := real_measure_upper_tail hlp (d := (n:ℝ)*((P:ℝ)-T)) (mul_pos hnR hgap)
    (u := (n:ℝ)*P) (by rw [hm]; linarith)
  rw [hv] at h
  refine h.trans_eq ?_
  field_simp [hnR.ne',hgap.ne']

theorem gaussianWord_inputLikelihood_moments {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) :
    let Q := (gaussianWord n P).prod (gaussianWord n N)
    let f := fun w : Word n × Word n => wordLogLikelihood P N w.1 (w.1+w.2)
    MemLp f 2 Q ∧ (∫ w, f w ∂Q) = (n:ℝ)*capacityValue P N ∧
      Var[f; Q] = (n:ℝ)*((P:ℝ)/((P:ℝ)+N)) := by
  dsimp only
  let Q := (gaussianWord n P).prod (gaussianWord n N)
  let U := gaussianInputNoisePair P N
  let zip (w : Word n × Word n) i := (w.1 i,w.2 i)
  let f (w : ℝ × ℝ) := letterLogLikelihood P N w.1 (w.1+w.2)
  let F (w : Fin n → ℝ × ℝ) := ∑ i, f (w i)
  have hz : Measurable zip := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hf : Measurable f := (measurable_letterLogLikelihood P N).comp
    (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hF : Measurable F :=
    Finset.measurable_fun_sum _ fun i _ => hf.comp (measurable_pi_apply i)
  have hmap : Q.map zip = Measure.pi (fun _ : Fin n => U) :=
    independentWords_pairCoordinates (fun _ : Fin n => gaussianReal 0 P) (fun _ => gaussianReal 0 N)
  have hE : (fun w : Word n × Word n => wordLogLikelihood P N w.1 (w.1+w.2)) = F ∘ zip := rfl
  obtain ⟨hm,hmean,hvar⟩ := gaussianInputLikelihood_moments P N hN
  have hh (i : Fin n) : MemLp (fun w : Fin n → ℝ × ℝ => f (w i)) 2
      (Measure.pi (fun _ : Fin n => U)) := by
    have h : MemLp f 2 ((Measure.pi (fun _ : Fin n => U)).map (Function.eval i)) := by
      rw [(measurePreserving_eval (fun _ : Fin n => U) i).map_eq]
      exact hm
    exact h.comp_of_map (measurable_pi_apply i).aemeasurable
  rw [hE]
  refine ⟨?_ ,?_ ,?_⟩
  · have hLp : MemLp F 2 (Q.map zip) := by
      rw [hmap]
      exact memLp_finset_sum _ fun i _ => hh i
    exact hLp.comp_of_map hz.aemeasurable
  · change (∫ w, F (zip w) ∂Q) = _
    rw [← integral_map hz.aemeasurable hF.aestronglyMeasurable,hmap]
    unfold F
    rw [integral_finset_sum _ fun i _ => (hh i).integrable (by norm_num)]
    have h₁ (i : Fin n) : (∫ w : Fin n → ℝ × ℝ, f (w i) ∂Measure.pi (fun _ : Fin n => U)) =
        capacityValue P N := by
      calc
        _ = ∫ x, f x ∂(Measure.pi (fun _ : Fin n => U)).map (Function.eval i) :=
          (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm
        _ = _ := by rw [(measurePreserving_eval (fun _ : Fin n => U) i).map_eq]; exact hmean
    simp only [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · rw [← variance_map hF.aemeasurable hz.aemeasurable,hmap]
    have hSum : F = ∑ i, (fun w : Fin n → ℝ × ℝ => f (w i)) := by
      funext w
      simp only [F,Finset.sum_apply]
    rw [hSum,variance_sum_pi (fun _ => hm)]
    simp only [hvar,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem gaussianWord_inputLikelihood_lower_tail {n : ℕ} (P N : ℝ≥0) (hN : 0 < N)
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ((gaussianWord n P).prod (gaussianWord n N)).real
      {w | wordLogLikelihood P N w.1 (w.1+w.2) ≤ (n:ℝ)*(capacityValue P N-δ)} ≤
      ((P:ℝ)/((P:ℝ)+N))/((n:ℝ)*δ^2) := by
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hlp,hm,hv⟩ := gaussianWord_inputLikelihood_moments (n := n) P N hN
  have h := real_measure_lower_tail hlp (d := (n:ℝ)*δ) (mul_pos hnR hδ)
    (u := (n:ℝ)*(capacityValue P N-δ)) (by rw [hm]; linarith)
  rw [hv] at h
  refine h.trans_eq ?_
  field_simp [hnR.ne',hδ.ne']

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN
