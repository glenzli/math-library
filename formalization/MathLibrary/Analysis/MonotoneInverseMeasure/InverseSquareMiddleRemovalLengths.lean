import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable def inverseSquareMiddleRemovalRatio (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) ^ 2

/-- The accumulated length factor after the first `n` removals. -/
noncomputable def inverseSquareRemainingLength (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - inverseSquareMiddleRemovalRatio (i + 1))

theorem inverseSquareRemainingLength_formula (n : ℕ) :
    inverseSquareRemainingLength n = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num [inverseSquareRemainingLength]
  | succ n ih =>
    rw [inverseSquareRemainingLength, Finset.prod_range_succ]
    change inverseSquareRemainingLength n * (1 - inverseSquareMiddleRemovalRatio (n + 1)) = _
    rw [ih, inverseSquareMiddleRemovalRatio]
    push_cast
    have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn₂ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hn₁, hn₂]
    ring

theorem tendsto_inverseSquareRemainingLength :
    Tendsto inverseSquareRemainingLength atTop (𝓝 (1 / 2 : ℝ)) := by
  have hTail : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hTail.const_mul (1 / 2 : ℝ))
  convert h using 1
  · funext n
    rw [inverseSquareRemainingLength_formula]
    have hDenom : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hDenom]
    ring
  · norm_num

/-- Continuity from above for decreasing closed stages with the actual length formula. -/
theorem volume_iInter_eq_half_of_inverseSquareRemainingLength {s : ℕ → Set ℝ}
    (hClosed : ∀ n, IsClosed (s n)) (hNested : Antitone s)
    (hLength : ∀ n, volume (s n) = ENNReal.ofReal (inverseSquareRemainingLength n)) :
    volume (⋂ n, s n) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hActual := tendsto_measure_iInter_atTop (μ := (volume : Measure ℝ))
    (fun n => (hClosed n).measurableSet.nullMeasurableSet) hNested
    ⟨0, by rw [hLength]; exact ENNReal.ofReal_ne_top⟩
  have hLimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_inverseSquareRemainingLength
  exact tendsto_nhds_unique hActual (hLimit.congr fun n => (hLength n).symm)

end MathLibrary.Analysis
