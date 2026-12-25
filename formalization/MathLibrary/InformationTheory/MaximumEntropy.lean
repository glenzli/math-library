import MathLibrary.InformationTheory.FiniteMutualInformation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform

/-! The maximum finite entropy in bits and the two uniformity criteria. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α : Type*}

/-- The KL divergence to the uniform law on a finite cover is the maximum-entropy gap in bits. -/
theorem uniform_divergence_gap [Fintype α] (p : PMF α) (s : Finset α) (hs : s.Nonempty)
    (h : p.support ⊆ (s : Set α)) :
    (klDivergence p (PMF.uniformOfFinset s hs)).toReal = Real.logb 2 s.card - entropy p := by
  classical
  have cover : p.support ⊆ (PMF.uniformOfFinset s hs).support := by
    simpa only [PMF.support_uniformOfFinset] using h
  have cardPos : 0 < (s.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hs)
  have atom (a : α) :
      (p a).toReal * Real.log ((p a).toReal / (PMF.uniformOfFinset s hs a).toReal) =
        (p a).toReal * Real.log (p a).toReal + (p a).toReal * Real.log s.card := by
    by_cases hz : p a = 0
    · simp [hz]
    · have hm : a ∈ s := h ((p.mem_support_iff a).mpr hz)
      have hp := ENNReal.toReal_pos hz (p.apply_ne_top a)
      have hu : (PMF.uniformOfFinset s hs a).toReal = (s.card : ℝ)⁻¹ := by
        rw [PMF.uniformOfFinset_apply_of_mem hs hm, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [hu, Real.log_div hp.ne' (inv_ne_zero cardPos.ne'), Real.log_inv]
      ring
  rw [klDivergence_toReal _ _ cover]
  simp_rw [atom]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass_toReal, one_mul, entropy, ← Real.log_div_log]
  simp only [Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib]
  ring

/-- A finite law supported in a nonempty set has at most the entropy of its uniform law. -/
theorem entropy_le_log_finset_card [Fintype α] (p : PMF α) (s : Finset α) (hs : s.Nonempty)
    (h : p.support ⊆ (s : Set α)) : entropy p ≤ Real.logb 2 s.card := by
  have hnonneg : 0 ≤ (klDivergence p (PMF.uniformOfFinset s hs)).toReal := ENNReal.toReal_nonneg
  rwa [uniform_divergence_gap p s hs h, sub_nonneg] at hnonneg

/-- Only the uniform law reaches the entropy bound for a prescribed finite set. -/
theorem entropy_eq_log_finset_card_iff [Fintype α] (p : PMF α) (s : Finset α) (hs : s.Nonempty)
    (h : p.support ⊆ (s : Set α)) : entropy p = Real.logb 2 s.card ↔ p = PMF.uniformOfFinset s hs := by
  have cover : p.support ⊆ (PMF.uniformOfFinset s hs).support := by
    simpa only [PMF.support_uniformOfFinset] using h
  have finite := (klDivergence_ne_top_iff p (PMF.uniformOfFinset s hs)).mpr cover
  have hzero : (klDivergence p (PMF.uniformOfFinset s hs)).toReal = 0 ↔ p = PMF.uniformOfFinset s hs := by
    simp only [ENNReal.toReal_eq_zero_iff, finite, or_false, klDivergence_eq_zero_iff]
  rw [uniform_divergence_gap p s hs h, sub_eq_zero] at hzero
  exact ⟨fun he => hzero.mp he.symm, fun he => (hzero.mpr he).symm⟩

/-- The support-cardinality upper bound is at most the full-alphabet upper bound. -/
theorem entropy_support_upper_bounds [Fintype α] (p : PMF α) :
    entropy p ≤ Real.logb 2 p.support.ncard ∧
      Real.logb 2 p.support.ncard ≤ Real.logb 2 (Fintype.card α) := by
  classical
  let hf : p.support.Finite := Set.toFinite _
  let s := hf.toFinset
  have hcard : p.support.ncard = s.card := Set.ncard_eq_toFinset_card p.support hf
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hs : s.Nonempty := ⟨a, hf.mem_toFinset.mpr ha⟩
  have hpos : 0 < p.support.ncard := by rw [hcard]; exact Finset.card_pos.mpr hs
  have hle : p.support.ncard ≤ Fintype.card α := by
    simpa only [Nat.card_eq_fintype_card] using p.support.ncard_le_card
  constructor
  · rw [hcard]
    exact entropy_le_log_finset_card p s hs (fun _ hx => hf.mem_toFinset.mpr hx)
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hle)

/-- The two logarithmic bounds coincide exactly when the support has full cardinality. -/
theorem log_support_eq_log_alphabet_card_iff [Fintype α] (p : PMF α) :
    Real.logb 2 p.support.ncard = Real.logb 2 (Fintype.card α) ↔
      p.support.ncard = Fintype.card α := by
  constructor
  · intro h
    obtain ⟨a, _⟩ := p.support_nonempty
    have hx : 0 < (p.support.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite p.support)).mpr p.support_nonempty
    have hy : 0 < (Fintype.card α : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
    exact_mod_cast Real.logb_injOn_pos (by norm_num : 1 < (2 : ℝ)) hx hy h
  · intro h
    rw [h]

/-- A distribution reaches the support bound exactly when every supported mass is uniform. -/
theorem entropy_eq_log_support_card_iff [Fintype α] (p : PMF α) :
    entropy p = Real.logb 2 p.support.ncard ↔
      ∀ a ∈ p.support, p a = (p.support.ncard : ℝ≥0∞)⁻¹ := by
  classical
  let hf : p.support.Finite := Set.toFinite _
  let s := hf.toFinset
  have hcard : p.support.ncard = s.card := Set.ncard_eq_toFinset_card p.support hf
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hs : s.Nonempty := ⟨a, hf.mem_toFinset.mpr ha⟩
  rw [hcard, entropy_eq_log_finset_card_iff p s hs (fun _ hx => hf.mem_toFinset.mpr hx)]
  constructor
  · intro h x hx
    simpa only [PMF.uniformOfFinset_apply_of_mem hs (hf.mem_toFinset.mpr hx)] using
      congrArg (fun q : PMF α => q x) h
  · intro h
    apply PMF.ext
    intro x
    by_cases hx : x ∈ p.support
    · rw [PMF.uniformOfFinset_apply_of_mem hs (hf.mem_toFinset.mpr hx)]
      exact h x hx
    · rw [PMF.uniformOfFinset_apply_of_notMem hs (mt hf.mem_toFinset.mp hx)]
      exact (p.apply_eq_zero_iff x).mpr hx

/-- A distribution reaches the full alphabet bound exactly when every label has uniform mass. -/
theorem entropy_eq_log_alphabet_card_iff [Fintype α] (p : PMF α) :
    entropy p = Real.logb 2 (Fintype.card α) ↔
      ∀ a, p a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨a, _⟩ := p.support_nonempty
  have hs : (Finset.univ : Finset α).Nonempty := ⟨a, Finset.mem_univ a⟩
  have criterion := entropy_eq_log_finset_card_iff p Finset.univ hs (by simp)
  rw [Finset.card_univ] at criterion
  rw [criterion]
  constructor
  · intro h x
    simpa only [PMF.uniformOfFinset_apply_of_mem hs (Finset.mem_univ x), Finset.card_univ] using
      congrArg (fun q : PMF α => q x) h
  · intro h
    exact PMF.ext fun x => by
      rw [PMF.uniformOfFinset_apply_of_mem hs (Finset.mem_univ x), Finset.card_univ]
      exact h x

end

end MathLibrary.InformationTheory
