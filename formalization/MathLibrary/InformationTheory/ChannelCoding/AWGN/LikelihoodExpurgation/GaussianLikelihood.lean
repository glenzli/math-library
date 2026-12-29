import MathLibrary.InformationTheory.ChannelCoding.AWGN.LikelihoodExpurgation.Model
import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianComparison.GaussianReference
import Mathlib.Probability.Independence.Integration

/-!
# The likelihood relative to a centered Gaussian output law
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

def letterLogLikelihood (P N : ℝ≥0) (x y : ℝ) : ℝ :=
  capacityValue P N + y^2/(2*((P:ℝ)+N))-(y-x)^2/(2*(N:ℝ))

def wordLogLikelihood {n : ℕ} (P N : ℝ≥0) (x y : Word n) : ℝ :=
  ∑ i, letterLogLikelihood P N (x i) (y i)

theorem measurable_letterLogLikelihood (P N : ℝ≥0) :
    Measurable (fun w : ℝ × ℝ => letterLogLikelihood P N w.1 w.2) := by
  unfold letterLogLikelihood
  fun_prop

theorem measurable_wordLogLikelihood {n : ℕ} (P N : ℝ≥0) :
    Measurable (fun w : Word n × Word n => wordLogLikelihood P N w.1 w.2) := by
  unfold wordLogLikelihood
  apply Finset.measurable_fun_sum
  intro i _
  have hp : Measurable (fun w : Word n × Word n => (w.1 i,w.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_letterLogLikelihood P N).comp hp

theorem measurable_letterLogLikelihood_fixed (P N : ℝ≥0) (x : ℝ) :
    Measurable (letterLogLikelihood P N x) := by
  have hp : Measurable (fun y : ℝ => (x,y)) := measurable_const.prodMk measurable_id
  exact (measurable_letterLogLikelihood P N).comp hp

theorem letterLogLikelihood_eq_log_div (P N : ℝ≥0) (hN : 0 < N) (x y : ℝ) :
    letterLogLikelihood P N x y =
      Real.log ((gaussianPDF x N y).toReal / (gaussianPDF 0 (P+N) y).toReal) := by
  have hv : 0 < P+N := lt_of_lt_of_le hN (le_add_of_nonneg_left (zero_le P))
  have hp : 0 < (N:ℝ) := NNReal.coe_pos.mpr hN
  have hS : 0 < (P:ℝ)+(N:ℝ) := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hp
  have hc : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have ha : 0 < (gaussianPDF x N y).toReal :=
    ENNReal.toReal_pos (gaussianPDF_pos x hN.ne' y).ne' ENNReal.ofReal_ne_top
  have hb : 0 < (gaussianPDF 0 (P+N) y).toReal :=
    ENNReal.toReal_pos (gaussianPDF_pos 0 hv.ne' y).ne' ENNReal.ofReal_ne_top
  rw [Real.log_div ha.ne' hb.ne',gaussian_logPDF hN.ne',gaussian_logPDF hv.ne',
    NNReal.coe_add,sub_zero]
  have hlog : Real.log (2*Real.pi*((P:ℝ)+N)) - Real.log (2*Real.pi*(N:ℝ)) =
      Real.log (1+(P:ℝ)/N) := by
    rw [← Real.log_div (mul_pos hc hS).ne' (mul_pos hc hp).ne']
    congr 1
    field_simp [hc.ne',hp.ne']
    ring
  unfold letterLogLikelihood capacityValue
  linarith only [hlog]

theorem letterRow_withDensity (P N : ℝ≥0) (hN : 0 < N) (x : ℝ) :
    gaussianReal x N =
      (gaussianReal 0 (P+N)).withDensity (fun y => ENNReal.ofReal (Real.exp (letterLogLikelihood P N x y))) := by
  let f (y : ℝ) := ENNReal.ofReal (Real.exp (letterLogLikelihood P N x y))
  have hv : 0 < P+N := lt_of_lt_of_le hN (le_add_of_nonneg_left (zero_le P))
  have hm : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_letterLogLikelihood_fixed P N x).exp
  have he : gaussianPDF 0 (P+N) * f = gaussianPDF x N := by
    funext y
    change gaussianPDF 0 (P+N) y * ENNReal.ofReal (Real.exp (letterLogLikelihood P N x y)) =
      gaussianPDF x N y
    have ha : 0 < gaussianPDFReal x N y := gaussianPDFReal_pos _ _ _ hN.ne'
    have hb : 0 < gaussianPDFReal 0 (P+N) y := gaussianPDFReal_pos _ _ _ hv.ne'
    rw [letterLogLikelihood_eq_log_div P N hN,toReal_gaussianPDF,toReal_gaussianPDF,
      Real.exp_log (div_pos ha hb)]
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul hb.le]
    congr 1
    field_simp
  calc
    _ = (volume : Measure ℝ).withDensity (gaussianPDF x N) :=
      gaussianReal_of_var_ne_zero x hN.ne'
    _ = (volume : Measure ℝ).withDensity (gaussianPDF 0 (P+N)*f) := by rw [he]
    _ = _ := by
      rw [withDensity_mul (volume : Measure ℝ) (measurable_gaussianPDF _ _) hm,
        ← gaussianReal_of_var_ne_zero 0 hv.ne']

private theorem pi_withDensity_product {n : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Fin n → Measure α) [∀ i, IsProbabilityMeasure (Q i)] {f : Fin n → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, IsProbabilityMeasure ((Q i).withDensity (f i))] :
    Measure.pi (fun i => (Q i).withDensity (f i)) =
      (Measure.pi Q).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hfun : (univ.pi s).indicator (fun x : Fin n → α => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases h : x ∈ univ.pi s
    · rw [Set.indicator_of_mem h]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.mp h i)]
    · rw [Set.indicator_of_notMem h]
      obtain ⟨i,hi⟩ : ∃ i, x i ∉ s i := by simpa only [Set.mem_univ_pi,not_forall] using h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  let g i := (s i).indicator (f i)
  have hg (i : Fin n) : Measurable (g i) := (hf i).indicator (hs i)
  have hInd := iIndepFun_pi (μ := Q) (X := g) (fun i => (hg i).aemeasurable)
  have hm (i : Fin n) : Measurable (fun x : Fin n → α => g i (x i)) :=
    (hg i).comp (measurable_pi_apply i)
  rw [hfun]
  change (∫⁻ x, ∏ i, g i (x i) ∂Measure.pi Q) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hInd hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    _ = ∫⁻ x, g i x ∂(Measure.pi Q).map (Function.eval i) :=
      (lintegral_map (hg i) (measurable_pi_apply i)).symm
    _ = _ := by
      rw [(measurePreserving_eval Q i).map_eq,withDensity_apply _ (hs i),← lintegral_indicator (hs i)]


set_option maxHeartbeats 900000 in
theorem wordRow_withDensity {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) (x : Word n) :
    wordRow N x = (gaussianWord n (P+N)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (wordLogLikelihood P N x y))) := by
  let f (i : Fin n) (y : ℝ) := ENNReal.ofReal (Real.exp (letterLogLikelihood P N (x i) y))
  have hf (i : Fin n) : Measurable (f i) :=
    ENNReal.measurable_ofReal.comp (measurable_letterLogLikelihood_fixed P N (x i)).exp
  letI (i : Fin n) : IsProbabilityMeasure ((gaussianReal 0 (P+N)).withDensity (f i)) := by
    change IsProbabilityMeasure ((gaussianReal 0 (P+N)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (letterLogLikelihood P N (x i) y))))
    rw [← letterRow_withDensity P N hN (x i)]
    infer_instance
  have hrow : wordRow N x = Measure.pi (fun i => (gaussianReal 0 (P+N)).withDensity (f i)) := by
    unfold wordRow
    congr 1
    funext i
    exact letterRow_withDensity P N hN (x i)
  rw [hrow,pi_withDensity_product (fun _ => gaussianReal 0 (P+N)) hf]
  congr 1
  funext y
  unfold wordLogLikelihood
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]

theorem wordRow_measure_le_reference {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) (x : Word n)
    {s : Set (Word n)} (hs : MeasurableSet s) {γ : ℝ} (hγ : ∀ y ∈ s, wordLogLikelihood P N x y ≤ γ) :
    (wordRow N x).real s ≤ Real.exp γ * (gaussianWord n (P+N)).real s := by
  have h : wordRow N x s ≤ ENNReal.ofReal (Real.exp γ) * gaussianWord n (P+N) s := by
    rw [wordRow_withDensity P N hN x,withDensity_apply _ hs,← lintegral_indicator hs]
    calc
      _ ≤ ∫⁻ y, s.indicator (fun _ => ENNReal.ofReal (Real.exp γ)) y ∂gaussianWord n (P+N) := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ s
        · simpa only [Set.indicator_of_mem hy] using
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hγ y hy))
        · simp [hy]
      _ = _ := by rw [lintegral_indicator hs,setLIntegral_const]
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

theorem reference_word_high_likelihood_le {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) (x : Word n) (γ : ℝ) :
    (gaussianWord n (P+N)).real {y | γ < wordLogLikelihood P N x y} ≤ Real.exp (-γ) := by
  let Q := gaussianWord n (P+N)
  let L (y : Word n) := ENNReal.ofReal (Real.exp (wordLogLikelihood P N x y))
  have hp : Measurable (fun y : Word n => (x,y)) := measurable_const.prodMk measurable_id
  have hm : Measurable L := ENNReal.measurable_ofReal.comp
    ((measurable_wordLogLikelihood P N).comp hp).exp
  have hNorm : ∫⁻ y, L y ∂Q = 1 := by
    change (∫⁻ y, ENNReal.ofReal (Real.exp (wordLogLikelihood P N x y)) ∂gaussianWord n (P+N)) = _
    have h := congrArg (fun μ : Measure (Word n) => μ univ) (wordRow_withDensity P N hN x)
    change wordRow N x univ = Q.withDensity L univ at h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at h
    exact h.symm
  have hex : ENNReal.ofReal (Real.exp γ) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hBound := (meas_ge_le_lintegral_div (μ := Q) hm.aemeasurable hex ENNReal.ofReal_ne_top)
  rw [hNorm,one_div] at hBound
  have hsubset : {y | γ < wordLogLikelihood P N x y} ⊆ {y | ENNReal.ofReal (Real.exp γ) ≤ L y} :=
    fun _ hy => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy.le)
  have hh := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hex) ((measure_mono hsubset).trans hBound)
  simpa only [Measure.real,L,ENNReal.toReal_inv,ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_neg] using hh

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN
