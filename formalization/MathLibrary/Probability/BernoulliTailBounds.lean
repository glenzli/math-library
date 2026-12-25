import MathLibrary.Probability.DiscreteDistributions.BernoulliBinomial
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability

open MathLibrary.Probability.DiscreteDistributions

/-- The probability law on actual Boolean records of independently tossing the same coin. -/
noncomputable def tossRecordLaw {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    Measure (Fin n → Bool) :=
  Measure.pi (fun _ ↦ (PMF.bernoulli p hp).toMeasure)

instance tossRecordLaw_isProbabilityMeasure {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    IsProbabilityMeasure (tossRecordLaw hp n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n ↦ (PMF.bernoulli p hp).toMeasure)))

/-- Each record has the product of the probabilities of its displayed bits. -/
theorem tossRecordLaw_atom {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ} (w : Fin n → Bool) :
    (tossRecordLaw hp n).real {w} =
      ∏ i, if w i then (p : ℝ) else 1 - (p : ℝ) := by
  rw [tossRecordLaw, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hP : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp
  have hFailure : (1 - (p : ℝ≥0∞)).toReal = 1 - (p : ℝ) := by
    rw [ENNReal.toReal_sub_of_le hP ENNReal.coe_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal]
  cases w i <;> simp [PMF.bernoulli_apply,hFailure]

/-- The number of heads recorded by the finite Boolean sample, regarded as a real number. -/
def tossHeads {n : ℕ} (w : Fin n → Bool) : ℝ := ((successCount w : ℕ) : ℝ)

/-- The two moments of the head count on the original product experiment. -/
theorem tossHeads_moments {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    (∫ w, tossHeads w ∂tossRecordLaw hp n) = (n : ℝ) * (p : ℝ) ∧
      Var[tossHeads; tossRecordLaw hp n] = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let C : Fin (n + 1) → ℝ := fun k ↦ (k : ℕ)
  have hCount : tossHeads (n := n) = C ∘ successCount := rfl
  have hMap : (tossRecordLaw hp n).map successCount = (PMF.binomial p hp n).toMeasure :=
    bernoulli_product_map_successCount hp n
  have hc : Measurable (successCount (n := n)) := Measurable.of_discrete
  have hC : Measurable C := Measurable.of_discrete
  rw [hCount, ← variance_map hC.aemeasurable hc.aemeasurable, hMap]
  constructor
  · change (∫ w, C (successCount w) ∂tossRecordLaw hp n) = _
    rw [← integral_map hc.aemeasurable hC.aestronglyMeasurable, hMap]
    exact (binomial_count_moments hp n).1
  · exact (binomial_count_moments hp n).2

/-- At deterministic coin parameters the original records have a deterministic head count. -/
theorem tossHeads_endpoint_probability (n : ℕ) :
    (tossRecordLaw (p := 0) (by norm_num) n).real {w | tossHeads w = 0} = 1 ∧
      (tossRecordLaw (p := 1) le_rfl n).real {w | tossHeads w = (n : ℝ)} = 1 := by
  have h0 : {w : Fin n → Bool | tossHeads w = 0} =
      successCount ⁻¹' ({0} : Set (Fin (n + 1))) := by
    ext w
    change ((successCount w).val : ℝ) = 0 ↔ successCount w = 0
    constructor
    · intro he
      apply Fin.ext
      change (successCount w).val = 0
      exact Nat.cast_eq_zero.mp he
    · intro he
      rw [he]
      norm_num
  have hN : {w : Fin n → Bool | tossHeads w = (n : ℝ)} =
      successCount ⁻¹' {Fin.last n} := by
    ext w
    change ((successCount w).val : ℝ) = (n : ℝ) ↔ successCount w = Fin.last n
    rw [← Fin.val_inj, Fin.val_last]
    norm_cast
  have hm : Measurable (successCount (n := n)) := Measurable.of_discrete
  obtain ⟨hB0,hB1,_⟩ := binomial_degenerate_counts n
  constructor
  · rw [h0, measureReal_def, ← Measure.map_apply hm (measurableSet_singleton _), tossRecordLaw,
      bernoulli_product_map_successCount, hB0, ENNReal.toReal_one]
  · rw [hN, measureReal_def, ← Measure.map_apply hm (measurableSet_singleton _), tossRecordLaw,
      bernoulli_product_map_successCount, hB1, ENNReal.toReal_one]

/-- Multiplying the deviation threshold by the positive sample size gives the count event. -/
theorem tossFrequency_deviation_event {n : ℕ} (hn : 0 < n) (p ε : ℝ) :
    {w : Fin n → Bool | ε ≤ |tossHeads w / (n : ℝ) - p|} =
      {w | (n : ℝ) * ε ≤ |tossHeads w - (n : ℝ) * p|} := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext w
  change (ε ≤ |tossHeads w / (n : ℝ) - p|) ↔ _
  have h : tossHeads w / (n : ℝ) - p = (tossHeads w - (n : ℝ) * p) / (n : ℝ) := by
    field_simp [hN.ne']
  rw [h, abs_div, abs_of_pos hN, le_div_iff₀ hN]
  exact iff_of_eq (congrArg (· ≤ |tossHeads w - (n : ℝ) * p|) (mul_comm ε (n : ℝ)))

/-- The Chebyshev bound for the empirical proportion, with the inclusive deviation threshold. -/
theorem tossFrequency_chebyshev {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    (tossRecordLaw hp n).real {w | ε ≤ |tossHeads w / (n : ℝ) - (p : ℝ)|} ≤
      ((p : ℝ) * (1 - (p : ℝ))) / ((n : ℝ) * ε ^ 2) := by
  have hP : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hThreshold : 0 < (n : ℝ) * ε := mul_pos hN hε
  obtain ⟨hMean,hVar⟩ := tossHeads_moments hp n
  have hMem : MemLp tossHeads 2 (tossRecordLaw hp n) := MemLp.of_discrete
  have h := meas_ge_le_variance_div_sq hMem hThreshold
  rw [hMean,hVar] at h
  have hNonneg : 0 ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / ((n : ℝ) * ε) ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hP)) (sq_nonneg _)
  rw [tossFrequency_deviation_event hn]
  calc
    _ ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / ((n : ℝ) * ε) ^ 2 := by
      have hR := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h
      rwa [ENNReal.toReal_ofReal hNonneg] at hR
    _ = _ := by field_simp [hN.ne',hε.ne']

/-- The worst-case Chebyshev bound at tolerance one tenth meets the target precisely
at sample sizes at least five hundred. -/
theorem tossFrequency_chebyshev_sample_size {n : ℕ} (hn : 0 < n) :
    (∀ p : ℝ≥0, p ≤ 1 →
      (p : ℝ) * (1 - (p : ℝ)) / ((n : ℝ) * (1/10 : ℝ) ^ 2) ≤ 1/20) ↔ 500 ≤ n := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hDen : 0 < (n : ℝ) * (1/10 : ℝ) ^ 2 := by positivity
  constructor
  · intro h
    have hHalf := (div_le_iff₀ hDen).mp (h (1/2) (by norm_num))
    norm_num at hHalf
    exact_mod_cast (show (500 : ℝ) ≤ n by linarith)
  · intro h p _
    have hN' : (500 : ℝ) ≤ n := by exact_mod_cast h
    have hBound : (p : ℝ) * (1 - (p : ℝ)) ≤ 1/4 := by
      nlinarith [sq_nonneg ((p : ℝ) - 1/2)]
    apply (div_le_iff₀ hDen).mpr
    norm_num
    linarith

/-- The stated sample size therefore guarantees the deviation-probability target. -/
theorem tossFrequency_sample_size_guarantee {n : ℕ} (hn : 500 ≤ n) {p : ℝ≥0} (hp : p ≤ 1) :
    (tossRecordLaw hp n).real {w | (1/10 : ℝ) ≤ |tossHeads w / (n : ℝ) - (p : ℝ)|} ≤ 1/20 := by
  have hn' : 0 < n := by omega
  exact (tossFrequency_chebyshev hp hn' (by norm_num)).trans
    ((tossFrequency_chebyshev_sample_size hn').mpr hn p hp)

end MathLibrary.Probability
