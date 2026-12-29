import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.OperationalConverse.FiniteReconstruction
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.SpectralOptimum.SpectralGaussian
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.WaterLevel.BudgetCalculus

/-!
# The finite-block converse for Gaussian vector compression
-/

open scoped BigOperators ENNReal NNReal
open Classical InformationTheory MeasureTheory ProbabilityTheory Set Matrix

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

abbrev VectorBlock (n m : ℕ) := Fin n → RealVector m

abbrev BlockJoint (n m : ℕ) := Measure (VectorBlock n m × VectorBlock n m)

def gaussianBlockSource (n : ℕ) {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    Measure (VectorBlock n m) :=
  Measure.pi (fun _ => gaussianVectorLaw K)

instance gaussianBlockSource_probability (n : ℕ) {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure (gaussianBlockSource n K) := by
  unfold gaussianBlockSource
  infer_instance

def blockPositionJoint {n m : ℕ} (μ : BlockJoint n m) (i : Fin n) : VectorJoint m :=
  μ.map (fun w => (w.1 i,w.2 i))

instance blockPositionJoint_probability {n m : ℕ} (μ : BlockJoint n m) [IsProbabilityMeasure μ]
    (i : Fin n) : IsProbabilityMeasure (blockPositionJoint μ i) :=
  μ.isProbabilityMeasure_map
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)).aemeasurable

theorem blockPositionJoint_fst {n m : ℕ} (μ : BlockJoint n m) (i : Fin n) :
    (blockPositionJoint μ i).fst = μ.fst.map (Function.eval i) := by
  change (blockPositionJoint μ i).map Prod.fst = (μ.map Prod.fst).map (Function.eval i)
  rw [blockPositionJoint,Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map (measurable_pi_apply i) measurable_fst]
  rfl

theorem blockPositionJoint_snd {n m : ℕ} (μ : BlockJoint n m) (i : Fin n) :
    (blockPositionJoint μ i).snd = μ.snd.map (Function.eval i) := by
  change (blockPositionJoint μ i).map Prod.snd = (μ.map Prod.snd).map (Function.eval i)
  rw [blockPositionJoint,Measure.map_map measurable_snd (by fun_prop),
    Measure.map_map (measurable_pi_apply i) measurable_snd]
  rfl

def blockMeanDistortion {n m : ℕ} (μ : BlockJoint n m) : ℝ≥0∞ :=
  (∑ i, vectorSquareDistortion (blockPositionJoint μ i)) / (n:ℝ≥0∞)

theorem blockMeanDistortion_eq_lintegral {n m : ℕ} [NeZero n] (μ : BlockJoint n m) :
    blockMeanDistortion μ =
      ∫⁻ w, ENNReal.ofReal ((∑ i, vectorSquareLoss (w.1 i,w.2 i))/(n:ℝ)) ∂μ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let g (i : Fin n) (w : VectorBlock n m × VectorBlock n m) :=
    ENNReal.ofReal (vectorSquareLoss (w.1 i,w.2 i))
  have hg (i : Fin n) : Measurable (g i) :=
    ENNReal.measurable_ofReal.comp (measurable_vectorSquareLoss.comp (by fun_prop))
  have hnonneg (z : RealVector m × RealVector m) : 0 ≤ vectorSquareLoss z :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (w : VectorBlock n m × VectorBlock n m) :
      ENNReal.ofReal ((∑ i, vectorSquareLoss (w.1 i,w.2 i))/(n:ℝ)) =
        (∑ i, g i w) / (n:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg (w.1 i,w.2 i))]
  simp_rw [he, div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ fun i _ => hg i),
    lintegral_finset_sum _ (fun i _ => hg i)]
  unfold blockMeanDistortion
  rw [div_eq_mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL : Measurable (fun w : RealVector m × RealVector m => ENNReal.ofReal (vectorSquareLoss w)) :=
    ENNReal.measurable_ofReal.comp measurable_vectorSquareLoss
  rw [blockPositionJoint,vectorSquareDistortion,lintegral_map hL (by fun_prop)]

theorem gaussianBlock_positionLaw {n m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {μ : BlockJoint n m} (hμ : μ.fst = gaussianBlockSource n K) (i : Fin n) :
    (blockPositionJoint μ i).fst = gaussianVectorLaw K := by
  rw [blockPositionJoint_fst,hμ,gaussianBlockSource,Measure.pi_map_eval]
  simp

theorem gaussianBlock_information_lower {n m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {μ : BlockJoint n m} [IsProbabilityMeasure μ] (hμ : μ.fst = gaussianBlockSource n K) :
    (∑ i, jointInformation (blockPositionJoint μ i)) ≤ jointInformation μ := by
  have h := independentSource_information_lower n (fun _ => gaussianVectorLaw K) μ hμ
    (fun i w => w i) (fun i => measurable_pi_apply i)
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jointInformation,gaussianBlock_positionLaw hμ,blockPositionJoint_snd,blockPositionJoint]

private theorem budgetRate_nonneg {m : ℕ} [NeZero m] (v : Fin m → ℝ) (D : ℝ) :
    0 ≤ budgetRate v D := by
  unfold budgetRate levelRate
  exact Finset.sum_nonneg fun _ _ => div_nonneg (le_max_left _ _) (by norm_num)

theorem gaussianVector_rate_support {m : ℕ} [NeZero m]
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) (hTrace : 0 < K.trace)
    (D B : ℝ≥0) (hD : (D:ℝ) ∈ Ioo 0 K.trace) (hB : 0 < B) :
    let v := fun i => (eigenVariances hK i:ℝ)
    budgetRate v D - ((B:ℝ) - D)/(2*waterLevel v D) ≤
      (vectorRateDistortion (gaussianVectorLaw K) (B:ℝ≥0∞)).toReal := by
  let v := fun i => (eigenVariances hK i:ℝ)
  have htr : K.trace = totalVariance v := hK.1.trace_eq_sum_eigenvalues
  have hD' : (D:ℝ) ∈ Ioo 0 (totalVariance v) := htr ▸ hD
  have hv (i : Fin m) : 0 ≤ v i := NNReal.coe_nonneg (eigenVariances hK i)
  obtain ⟨hθ,hfill⟩ := waterLevel_spec v hv hD'
  rw [gaussianVector_reverseWaterFilling hK hTrace,if_neg hB.ne']
  by_cases hBi : (B:ℝ) < K.trace
  · rw [if_pos hBi,ENNReal.toReal_ofReal (budgetRate_nonneg _ _)]
    have hBi' : (B:ℝ) ∈ Ioo 0 (totalVariance v) := ⟨NNReal.coe_pos.mpr hB,htr ▸ hBi⟩
    obtain ⟨hb,hbfill⟩ := waterLevel_spec v hv hBi'
    have hs := levelRate_support v hv hθ hb
    rwa [hfill,hbfill] at hs
  · rw [if_neg hBi,ENNReal.toReal_zero]
    let t := maxVariance v
    have ht : 0 < t := hθ.trans (waterLevel_lt_max v hv hD')
    have htFill : waterFill v t = totalVariance v := waterFill_of_max_le v le_rfl
    have htRate : levelRate v t = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hl : Real.log (v i/t) ≤ 0 := Real.log_nonpos (div_nonneg (hv i) ht.le)
        ((div_le_one ht).mpr (variance_le_maxVariance v i))
      rw [max_eq_left hl,zero_div]
    have hs := levelRate_support v hv hθ ht
    rw [htFill,hfill,htRate,← htr] at hs
    have hmono : (K.trace-(D:ℝ))/(2*waterLevel v D) ≤ ((B:ℝ)-D)/(2*waterLevel v D) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (le_of_not_gt hBi) _) (by positivity)
    exact (sub_le_sub_left hmono _).trans hs

private theorem gaussianVector_rate_for_mean_budget {n m : ℕ} [NeZero n] [NeZero m]
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) (hTrace : 0 < K.trace)
    (d : Fin n → ℝ≥0∞) (D : ℝ≥0) (L : ℝ) (hL : 0 ≤ L)
    (hDist : (∑ i, d i)/(n:ℝ≥0∞) ≤ (D:ℝ≥0∞))
    (hRate : (∑ i, vectorRateDistortion (gaussianVectorLaw K) (d i)) ≤ ENNReal.ofReal L) :
    vectorRateDistortion (gaussianVectorLaw K) (D:ℝ≥0∞) ≤ ENNReal.ofReal (L/n) := by
  let R := vectorRateDistortion (gaussianVectorLaw K)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hDsum : (∑ i, d i) ≤ (D:ℝ≥0∞) * (n:ℝ≥0∞) :=
    (ENNReal.div_le_iff (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)).mp hDist
  have hdf (i : Fin n) : d i ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := D)) (ENNReal.natCast_ne_top n)) ?_
    exact (Finset.single_le_sum (fun j _ => zero_le (d j)) (Finset.mem_univ i)).trans hDsum
  have hrf (i : Fin n) : R (d i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun j _ => zero_le (R (d j))) (Finset.mem_univ i)).trans hRate)
  have hdpos (i : Fin n) : 0 < d i := by
    by_contra hi
    have hz : d i = 0 := le_antisymm (le_of_not_gt hi) (zero_le _)
    apply hrf i
    rw [hz]
    change vectorRateDistortion (gaussianVectorLaw K) ((0:ℝ≥0):ℝ≥0∞) = ⊤
    rw [gaussianVector_reverseWaterFilling hK hTrace,if_pos rfl]
  have hDpos : 0 < D := by
    by_contra hz
    have h0 : D = 0 := le_antisymm (le_of_not_gt hz) (zero_le _)
    have hh := (Finset.single_le_sum (fun j _ => zero_le (d j)) (Finset.mem_univ (0:Fin n))).trans hDsum
    rw [h0,ENNReal.coe_zero,zero_mul] at hh
    exact (hdpos 0).not_ge hh
  rw [gaussianVector_reverseWaterFilling hK hTrace,if_neg hDpos.ne']
  by_cases hDi : (D:ℝ) < K.trace
  · rw [if_pos hDi]
    let v := fun i => (eigenVariances hK i:ℝ)
    let c := 2*waterLevel v D
    have hD' : (D:ℝ) ∈ Ioo 0 K.trace := ⟨NNReal.coe_pos.mpr hDpos,hDi⟩
    have he : K.trace = totalVariance v := hK.1.trace_eq_sum_eigenvalues
    have hDr : (D:ℝ) ∈ Ioo 0 (totalVariance v) := he ▸ hD'
    have hc : 0 < c :=
      mul_pos (by norm_num) (waterLevel_spec v (fun i => NNReal.coe_nonneg (eigenVariances hK i)) hDr).1
    have hterms (i : Fin n) : budgetRate v D - ((d i).toReal-(D:ℝ))/c ≤ (R (d i)).toReal := by
      let B := (d i).toNNReal
      have hB : (B:ℝ≥0∞) = d i := ENNReal.coe_toNNReal (hdf i)
      have hBp : 0 < B := NNReal.coe_pos.mp (ENNReal.toReal_pos (hdpos i).ne' (hdf i))
      have h := gaussianVector_rate_support hK hTrace D B hD' hBp
      dsimp only at h
      rw [hB] at h
      exact h
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterms i
    have hdreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top n)) hDsum
    rw [ENNReal.toReal_sum (fun i _ => hdf i),ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_natCast] at hdreal
    have hrreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRate
    rw [ENNReal.toReal_sum (fun i _ => hrf i),ENNReal.toReal_ofReal hL] at hrreal
    rw [Finset.sum_sub_distrib,← Finset.sum_div] at hsum
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum
    have hdnonpos : ((∑ i, (d i).toReal) - (n:ℝ)*D)/c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hdreal]) hc.le
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hn).mpr
    change budgetRate v D * (n:ℝ) ≤ L
    linarith only [hsum,hrreal,hdnonpos]
  · rw [if_neg hDi]
    exact zero_le _

/-- Math Workspace anchor: #h-aa2bc21c87e1edd8

A Borel deterministic code with finitely many messages satisfies the
mutual-information converse for independent Gaussian vector samples. -/
theorem gaussianBlock_operational_converse {n m M : ℕ} [NeZero n] [NeZero m] [NeZero M]
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) (hTrace : 0 < K.trace)
    {encode : VectorBlock n m → Fin M} {decode : Fin M → VectorBlock n m}
    (he : Measurable encode) (hd : Measurable decode) :
    let P := gaussianBlockSource n K
    let J := reconstructionLaw P (decode ∘ encode)
    let d i := vectorSquareDistortion (blockPositionJoint J i)
    (∑ i, vectorRateDistortion (gaussianVectorLaw K) (d i)) ≤
      (∑ i, jointInformation (blockPositionJoint J i)) ∧
    (∑ i, jointInformation (blockPositionJoint J i)) ≤ jointInformation J ∧
    jointInformation J ≤ ENNReal.ofReal (Real.log M) ∧
    ∀ D : ℝ≥0, blockMeanDistortion J ≤ (D:ℝ≥0∞) →
      vectorRateDistortion (gaussianVectorLaw K) (D:ℝ≥0∞) ≤ ENNReal.ofReal (Real.log M/n) := by
  dsimp only
  let P := gaussianBlockSource n K
  let J := reconstructionLaw P (decode ∘ encode)
  let d i := vectorSquareDistortion (blockPositionJoint J i)
  letI : IsProbabilityMeasure J :=
    P.isProbabilityMeasure_map (measurable_id.prodMk (hd.comp he)).aemeasurable
  have hj : J.fst = P := reconstructionLaw_fst P (hd.comp he)
  have h₁ : (∑ i, vectorRateDistortion (gaussianVectorLaw K) (d i)) ≤
      ∑ i, jointInformation (blockPositionJoint J i) :=
    Finset.sum_le_sum fun i _ => vectorRateDistortion_le
      ⟨inferInstance,gaussianBlock_positionLaw hj i,le_rfl⟩
  have h₂ := gaussianBlock_information_lower hj
  have h₃ := finiteReconstruction_information_le P he hd
  refine ⟨h₁,h₂,h₃,?_⟩
  intro D hb
  exact gaussianVector_rate_for_mean_budget hK hTrace d D _ (Real.log_natCast_nonneg M)
    hb (h₁.trans (h₂.trans h₃))

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
