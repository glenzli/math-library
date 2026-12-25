import MathLibrary.InformationTheory.FiniteInformationTables

/-! Change of units for finite relative entropy, retaining the extended value at a missing atom. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α : Type*}

local instance (α : Type*) : MeasurableSpace α := ⊤
local notation "Dₙ[" p ", " q "]" => _root_.InformationTheory.klDiv (PMF.toMeasure p) (PMF.toMeasure q)

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Mathlib's natural-unit divergence and the Chapter 2 divergence differ by `log 2`, including
when the divergence is infinite. -/
theorem klDiv_nats_eq_log_two_mul_bits (p q : PMF α) :
    Dₙ[p, q] = ENNReal.ofReal (Real.log 2) * klDivergence p q := by
  rw [mul_comm, klDivergence, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr log_two_pos).ne'
    ENNReal.ofReal_ne_top]

/-- For finite PMFs, natural-unit divergence is finite precisely when the support is included. -/
theorem klDiv_nats_ne_top_iff_support [Fintype α] (p q : PMF α) :
    Dₙ[p, q] ≠ ∞ ↔ p.support ⊆ q.support := by
  rw [klDiv_nats_eq_log_two_mul_bits, ← klDivergence_ne_top_iff]
  constructor
  · intro hn ht
    apply hn
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr log_two_pos).ne']
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top

/-- The finite natural-log ratio sum. Zero numerator terms vanish. -/
theorem klDiv_nats_toReal_sum [Fintype α] (p q : PMF α) (h : p.support ⊆ q.support) :
    Dₙ[p, q].toReal = ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  rw [klDiv_nats_eq_log_two_mul_bits, ENNReal.toReal_mul, ENNReal.toReal_ofReal log_two_pos.le,
    klDivergence_toReal p q h, mul_comm, div_mul_cancel₀ _ log_two_pos.ne']

/-- The finite natural-log formula in the extended codomain used for divergence. -/
theorem klDiv_nats_eq_ofReal_sum [Fintype α] (p q : PMF α) (h : p.support ⊆ q.support) :
    Dₙ[p, q] = ENNReal.ofReal (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
  rw [← klDiv_nats_toReal_sum p q h, ENNReal.ofReal_toReal ((klDiv_nats_ne_top_iff_support p q).2 h)]

private theorem log_sum_term_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  have he : a * (b / a) = b := by rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  simp only [Real.log_div hb.ne' ha.ne', mul_sub, he, mul_one] at h
  rw [Real.log_div ha.ne' hb.ne', mul_sub]
  linarith

/-- The reference mass outside the first law's support gives the textbook lower bound. -/
theorem klDiv_nats_support_lower_bound [Fintype α] (p q : PMF α) (h : p.support ⊆ q.support) :
    1 - (q.toOuterMeasure p.support).toReal ≤ Dₙ[p, q].toReal := by
  classical
  have hfin (a : α) : p.support.indicator q a ≠ ∞ := by
    by_cases ha : a ∈ p.support
    · rw [Set.indicator_of_mem ha]
      exact q.apply_ne_top a
    · simp [Set.indicator_of_notMem ha]
  rw [klDiv_nats_toReal_sum p q h, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun a _ => hfin a), ← sum_mass_toReal p, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ p.support
  · rw [Set.indicator_of_mem ha]
    exact log_sum_term_lower
      (ENNReal.toReal_pos ((p.mem_support_iff _).1 ha) (p.apply_ne_top a))
      (ENNReal.toReal_pos ((q.mem_support_iff _).1 (h ha)) (q.apply_ne_top a))
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_ne_iff] using ha
    simp [hz]

/-- The two directions of the Chapter 2 point-to-half-law example, in nats. -/
theorem point_and_half_law_nats :
    Dₙ[PMF.pure (0 : Fin 3), halfFirstTwo] = ENNReal.ofReal (Real.log 2) ∧
      Dₙ[halfFirstTwo, PMF.pure (0 : Fin 3)] = ∞ := by
  obtain ⟨hf, hr, _, _⟩ := point_and_half_law_divergences
  rw [klDiv_nats_eq_log_two_mul_bits, klDiv_nats_eq_log_two_mul_bits, hf, hr, mul_one,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr log_two_pos).ne']
  exact ⟨rfl, rfl⟩

end

end MathLibrary.InformationTheory
