import MathLibrary.InformationTheory.ChannelRelativeEntropy
import MathLibrary.InformationTheory.FiniteErasureChannel

/-! Exact relative-entropy loss under a finite input-independent erasure channel. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {α : Type*} [Fintype α]

private theorem erasure_bind_none (p : PMF α) (e : ℝ≥0) (he : e ≤ 1) :
    p.bind (erasureChannel e he) none = e := by
  rw [← channelJoint_snd, erasureChannel_output_none]

private theorem erasure_bind_some (p : PMF α) (e : ℝ≥0) (he : e ≤ 1) (x : α) :
    p.bind (erasureChannel e he) (some x) = p x * ((1 - e : ℝ≥0) : ℝ≥0∞) := by
  rw [← channelJoint_snd, erasureChannel_output_some]

/-- Short of complete erasure, the same reference-support condition holds at the output. -/
theorem erasure_kl_support_iff (p q : PMF α) (e : ℝ≥0) (he : e ≤ 1) (he₁ : e ≠ 1) :
    (p.bind (erasureChannel e he)).support ⊆ (q.bind (erasureChannel e he)).support ↔ p.support ⊆ q.support := by
  have hc : ((1 - e : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt (lt_of_le_of_ne he he₁)).ne'
  constructor
  · intro ho x hx
    have hp : some x ∈ (p.bind (erasureChannel e he)).support := by
      rw [PMF.mem_support_iff, erasure_bind_some]
      exact mul_ne_zero ((p.mem_support_iff x).1 hx) hc
    have hq := ho hp
    rw [PMF.mem_support_iff, erasure_bind_some, mul_ne_zero_iff] at hq
    exact (q.mem_support_iff x).2 hq.1
  · exact channel_support_mono p q (erasureChannel e he)

/-- Complete erasure sends any pair to the same point mass. -/
theorem erasure_kl_complete (p q : PMF α) :
    klDivergence (p.bind (erasureChannel 1 le_rfl)) (q.bind (erasureChannel 1 le_rfl)) = 0 := by
  have hp (r : PMF α) : r.bind (erasureChannel 1 le_rfl) = PMF.pure none := by
    apply PMF.ext
    intro y
    cases y with
    | none => rw [erasure_bind_none, PMF.pure_apply_self, ENNReal.coe_one]
    | some x => simp only [erasure_bind_some, tsub_self, ENNReal.coe_zero, mul_zero,
        PMF.pure_apply_of_ne _ _ (Option.some_ne_none x)]
  exact (klDivergence_eq_zero_iff _ _).2 ((hp p).trans (hp q).symm)

/-- On finite input divergence, the KL loss is exactly the erased fraction. -/
theorem erasure_kl_supported (p q : PMF α) (e : ℝ≥0) (he : e ≤ 1) (h : p.support ⊆ q.support) :
    klDivergence (p.bind (erasureChannel e he)) (q.bind (erasureChannel e he)) =
      ((1 - e : ℝ≥0) : ℝ≥0∞) * klDivergence p q := by
  let P := p.bind (erasureChannel e he)
  let Q := q.bind (erasureChannel e he)
  have hOut := channel_support_mono p q (erasureChannel e he) h
  have hi := (klDivergence_ne_top_iff _ _).2 h
  have ho := (klDivergence_ne_top_iff _ _).2 hOut
  apply (ENNReal.toReal_eq_toReal_iff' ho (ENNReal.mul_ne_top ENNReal.coe_ne_top hi)).1
  change (klDivergence P Q).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, klDivergence_toReal _ _ hOut, klDivergence_toReal p q h,
    Fintype.sum_option]
  have hzero : (P none).toReal * Real.log ((P none).toReal / (Q none).toReal) = 0 := by
    change (p.bind (erasureChannel e he) none).toReal * Real.log
      ((p.bind (erasureChannel e he) none).toReal / (q.bind (erasureChannel e he) none).toReal) = 0
    simp only [erasure_bind_none, ENNReal.coe_toReal]
    by_cases h₀ : (e : ℝ) = 0
    · rw [h₀, zero_mul]
    · rw [div_self h₀, Real.log_one, mul_zero]
  have hterm (x : α) : (P (some x)).toReal * Real.log ((P (some x)).toReal / (Q (some x)).toReal) =
      (1 - (e : ℝ)) * ((p x).toReal * Real.log ((p x).toReal / (q x).toReal)) := by
    change (p.bind (erasureChannel e he) (some x)).toReal * Real.log
      ((p.bind (erasureChannel e he) (some x)).toReal / (q.bind (erasureChannel e he) (some x)).toReal) = _
    simp only [erasure_bind_some, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub he, NNReal.coe_one]
    by_cases hc : 1 - (e : ℝ) = 0
    · simp [hc]
    · rw [mul_div_mul_right _ _ hc]
      ring
  simp only [P, Q] at hzero hterm
  simp only [hzero, hterm, zero_add, ← Finset.mul_sum, NNReal.coe_sub he, NNReal.coe_one]
  rw [mul_div_assoc]

/-- The output divergence stays infinite if a missing reference atom has positive survival. -/
theorem erasure_kl_singular (p q : PMF α) (e : ℝ≥0) (he : e ≤ 1) (he₁ : e ≠ 1)
    (h : ¬ p.support ⊆ q.support) : klDivergence (p.bind (erasureChannel e he)) (q.bind (erasureChannel e he)) = ⊤ := by
  rw [← not_ne_iff, klDivergence_ne_top_iff, erasure_kl_support_iff p q e he he₁]
  exact h

/-- Strict contraction occurs for distinct supported laws with positive erasure, or for
singular laws with complete erasure. -/
theorem erasure_kl_lt_iff (p q : PMF α) (e : ℝ≥0) (he : e ≤ 1) :
    klDivergence (p.bind (erasureChannel e he)) (q.bind (erasureChannel e he)) < klDivergence p q ↔
      (p.support ⊆ q.support ∧ p ≠ q ∧ 0 < e) ∨ (¬ p.support ⊆ q.support ∧ e = 1) := by
  by_cases h : p.support ⊆ q.support
  · rw [erasure_kl_supported p q e he h]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro hl
      refine ⟨?_, ?_⟩
      · rintro rfl
        rw [(klDivergence_eq_zero_iff p p).2 rfl, mul_zero] at hl
        exact (lt_irrefl _ hl)
      · by_contra! he₀
        have hz : e = 0 := le_antisymm he₀ (zero_le _)
        rw [hz, tsub_zero, ENNReal.coe_one, one_mul] at hl
        exact lt_irrefl _ hl
    · rintro ⟨hp, he₀⟩
      have hf := (klDivergence_ne_top_iff p q).2 h
      have hz := (klDivergence_eq_zero_iff p q).not.mpr hp
      have hD := ENNReal.toReal_pos hz hf
      apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) hf).1
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub he, NNReal.coe_one]
      have he' : 0 < (e : ℝ) := by exact_mod_cast he₀
      simpa only [one_mul] using mul_lt_mul_of_pos_right (sub_lt_self (1 : ℝ) he') hD
  · have hi : klDivergence p q = ⊤ := not_ne_iff.mp fun hf => h ((klDivergence_ne_top_iff p q).1 hf)
    by_cases he₁ : e = 1
    · subst e
      simp [erasure_kl_complete, h, hi]
    · rw [erasure_kl_singular p q e he he₁ h, hi]
      simp [h, he₁]

end

end MathLibrary.InformationTheory
