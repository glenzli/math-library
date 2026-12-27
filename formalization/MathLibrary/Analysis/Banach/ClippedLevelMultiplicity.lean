import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal

/-- An interior level has precisely the same parameter fiber before and after clipping. -/
theorem clipped_level_fiber_eq_of_mem_Ioo {f : ℝ → ℝ} {a b c d y : ℝ} (hy : y ∈ Ioo c d) :
    {t ∈ Icc a b | max c (min d (f t)) = y} = {t ∈ Icc a b | f t = y} := by
  ext t
  constructor
  · rintro ⟨ht, hEq⟩
    refine ⟨ht, ?_⟩
    by_cases hMin : min d (f t) ≤ c
    · rw [max_eq_left hMin] at hEq
      exact (hy.1.ne hEq).elim
    rw [max_eq_right (le_of_not_ge hMin)] at hEq
    by_cases hValue : d ≤ f t
    · rw [min_eq_left hValue] at hEq
      exact (hy.2.ne hEq.symm).elim
    rwa [min_eq_right (le_of_not_ge hValue)] at hEq
  · rintro ⟨ht, hEq⟩
    refine ⟨ht, ?_⟩
    rw [hEq, min_eq_right hy.2.le, max_eq_right hy.1.le]

/-- Targets outside the closed clipping band have no parameter preimage. -/
theorem clipped_level_fiber_eq_empty_of_not_mem_Icc {f : ℝ → ℝ} {a b c d y : ℝ}
    (hcd : c ≤ d) (hy : y ∉ Icc c d) :
    {t ∈ Icc a b | max c (min d (f t)) = y} = ∅ := by
  ext t
  constructor
  · rintro ⟨_, hEq⟩
    exfalso
    apply hy
    rw [← hEq]
    exact ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  · simp

/-- The clipped multiplicity is the original multiplicity restricted to the open band
almost everywhere. The threshold fibers may have arbitrary cardinality. -/
theorem ae_clipped_level_multiplicity_eq_indicator (f : ℝ → ℝ) (a b : ℝ)
    {c d : ℝ} (hcd : c < d) :
    (fun y : ℝ => ({t ∈ Icc a b | max c (min d (f t)) = y}).encard.toENNReal) =ᵐ[volume]
      (Ioo c d).indicator (fun y => ({t ∈ Icc a b | f t = y}).encard.toENNReal) := by
  filter_upwards [(countable_singleton c).ae_notMem volume,
    (countable_singleton d).ae_notMem volume] with y hyc hyd
  change ({t ∈ Icc a b | max c (min d (f t)) = y}).encard.toENNReal =
    (Ioo c d).indicator (fun z => ({t ∈ Icc a b | f t = z}).encard.toENNReal) y
  by_cases hy : y ∈ Ioo c d
  · rw [indicator_of_mem hy, clipped_level_fiber_eq_of_mem_Ioo hy]
  · have hOutside : y ∉ Icc c d := by
      intro hyClosed
      exact hy ⟨lt_of_le_of_ne hyClosed.1 (Ne.symm hyc), lt_of_le_of_ne hyClosed.2 hyd⟩
    rw [indicator_of_notMem hy, clipped_level_fiber_eq_empty_of_not_mem_Icc hcd.le hOutside,
      encard_empty, ENat.toENNReal_zero]

/-- Integrating the clipped layer counts is the restricted integral of the original
counts over the open band. No finite-fiber or continuity hypothesis is needed. -/
theorem lintegral_clipped_level_multiplicity (f : ℝ → ℝ) (a b : ℝ) {c d : ℝ} (hcd : c < d) :
    (∫⁻ y : ℝ, ({t ∈ Icc a b | max c (min d (f t)) = y}).encard.toENNReal) =
      ∫⁻ y in Ioo c d, ({t ∈ Icc a b | f t = y}).encard.toENNReal := by
  rw [lintegral_congr_ae (ae_clipped_level_multiplicity_eq_indicator f a b hcd),
    lintegral_indicator measurableSet_Ioo]

end MathLibrary.Analysis
