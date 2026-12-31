import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Math Workspace anchor: h-da7ebb9196b3081c

The probability step in (23.1). A bad selected interval implies at least one
bad candidate, even when the rule depends on the entire outcome. -/
theorem selected_content_measure_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (candidates : Finset ι)
    (content : ι → Ω → ℝ) (select : Ω → ι) (p : ℝ) (badBudget : ι → ℝ≥0∞)
    (hSel : ∀ ω, select ω ∈ candidates)
    (hBad : ∀ i ∈ candidates, μ {ω | content i ω < p} ≤ badBudget i) :
    1 - min 1 (∑ i ∈ candidates, badBudget i) ≤ μ {ω | p ≤ content (select ω) ω} := by
  let G : Set Ω := {ω | p ≤ content (select ω) ω}
  let B : Set Ω := {ω | content (select ω) ω < p}
  let E (i : ι) : Set Ω := {ω | content i ω < p}
  have hSub : B ⊆ ⋃ i ∈ candidates, E i := by
    intro ω hω
    exact mem_iUnion.2 ⟨select ω, mem_iUnion.2 ⟨hSel ω, hω⟩⟩
  have hB : μ B ≤ min 1 (∑ i ∈ candidates, badBudget i) := by
    refine le_min prob_le_one ((measure_mono hSub).trans ?_)
    exact (measure_biUnion_finset_le candidates E).trans (Finset.sum_le_sum hBad)
  have hCompl : Gᶜ = B := by
    ext ω
    change ¬ p ≤ content (select ω) ω ↔ content (select ω) ω < p
    exact not_le
  have hCover : (1 : ℝ≥0∞) ≤ μ G + μ B := by
    rw [← measure_univ (μ := μ), ← hCompl]
    exact measure_univ_le_add_compl G
  apply tsub_le_iff_right.2
  exact hCover.trans (add_le_add le_rfl hB)

/-- The single-window binomial tail in Example 23.2, taking `n = 12`, `k = 10`, `p = 1/2`. -/
noncomputable def twelveWindowFailureBound : ℝ :=
  ∑ j ∈ Finset.Icc 10 12, (Nat.choose 12 j : ℝ) * (1 / 2) ^ j * (1 - 1 / 2) ^ (12 - j)

theorem twelveWindowFailureBound_eq : twelveWindowFailureBound = 79 / 4096 := by
  unfold twelveWindowFailureBound
  rw [show Finset.Icc 10 12 = ({10, 11, 12} : Finset ℕ) by decide]
  norm_num [Nat.choose]

/-- Math Workspace anchor: h-7bdffe819cc2662f

Exercise 23.1. Arbitrary selection from the two windows, including by shorter physical length. -/
theorem twelve_window_simultaneous_confidence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (content : Fin 2 → Ω → ℝ) (select : Ω → Fin 2)
    (hCandidate : ∀ i, μ {ω | content i ω < 1 / 2} ≤ ENNReal.ofReal twelveWindowFailureBound) :
    ENNReal.ofReal (1969 / 2048) ≤ μ {ω | (1 / 2 : ℝ) ≤ content (select ω) ω} ∧
    ENNReal.ofReal (19 / 20) < μ {ω | (1 / 2 : ℝ) ≤ content (select ω) ω} := by
  have hBound := selected_content_measure_bound μ Finset.univ content select (1 / 2)
    (fun _ => ENNReal.ofReal twelveWindowFailureBound) (fun _ => Finset.mem_univ _) (fun i _ => hCandidate i)
  simp only [twelveWindowFailureBound_eq, Fin.sum_univ_two] at hBound
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 79 / 4096) (by norm_num : (0 : ℝ) ≤ 79 / 4096)] at hBound
  have hTotal : (79 / 4096 : ℝ) + 79 / 4096 = 158 / 4096 := by norm_num
  rw [hTotal, min_eq_right (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num))] at hBound
  have hExact : (1 : ℝ≥0∞) - ENNReal.ofReal (158 / 4096) = ENNReal.ofReal (1969 / 2048) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 158 / 4096)]
    congr 1
    norm_num
  rw [hExact] at hBound
  exact ⟨hBound, (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1969 / 2048)).2
    (by norm_num : (19 / 20 : ℝ) < 1969 / 2048) |>.trans_le hBound⟩

end MathLibrary.UncertaintyQuantification
