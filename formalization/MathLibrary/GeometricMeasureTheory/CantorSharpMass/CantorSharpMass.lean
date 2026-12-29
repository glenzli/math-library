import MathLibrary.GeometricMeasureTheory.CantorSharpMass.CantorSharpSpan
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set MathLibrary.Analysis.Whitney
open scoped ENNReal Topology

private theorem retainedInterval_subset_thickened_Icc {a b x : ℝ} {n : ℕ} {w : List Bool}
    (hw : w.length = n) (hxJ : x ∈ Icc a b) (hxw : x ∈ cantorRetainedInterval w) :
    cantorRetainedInterval w ⊆ Icc (a - (3⁻¹ : ℝ)^n) (b + (3⁻¹ : ℝ)^n) := by
  intro y hy
  have hDist : |y - x| ≤ (3⁻¹ : ℝ)^n := by
    rw [← hw, abs_le]
    rw [cantor_retained_interval_eq_Icc_digit_sum] at hxw hy
    exact ⟨by linarith only [hxw.2, hy.1], by linarith only [hy.2, hxw.1]⟩
  obtain ⟨hLo, hHi⟩ := abs_le.1 hDist
  exact ⟨by linarith only [hxJ.1, hLo], by linarith only [hxJ.2, hHi]⟩

/-- Each level furnishes a bound using the width of the target interval enlarged
at both ends by one cylinder length.

Math Workspace anchor: h-3a073c88389c4b7d
-/
theorem dyadicCantorProbability_Icc_le_thickened_level {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    dyadicCantorProbability (Icc a b) ≤
      ENNReal.ofReal ((b - a + 2 * (3⁻¹ : ℝ)^n) ^ cantorCriticalExponent) := by
  classical
  let words := (Finset.univ.image (List.ofFn : (Fin n → Bool) → List Bool)).filter
    fun w => (Icc a b ∩ cantorRetainedInterval w).Nonempty
  have hLevel : ∀ w ∈ words, w.length = n := by
    intro w hw
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hw).1
    exact List.length_ofFn
  have hInto {w : List Bool} (hw : w.length = n)
      (hMeet : (Icc a b ∩ cantorRetainedInterval w).Nonempty) : w ∈ words := by
    apply Finset.mem_filter.2
    refine ⟨?_, hMeet⟩
    subst n
    exact Finset.mem_image.2 ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩
  have hCover : Icc a b ∩ cantorSet ⊆ ⋃ w ∈ words, cantorRetainedInterval w := by
    intro x hx
    have hStage : x ∈ preCantorSet n := mem_iInter.1 hx.2 n
    rw [preCantorSet_eq_word_intervals] at hStage
    obtain ⟨w, hw, hxw⟩ := hStage
    exact mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hInto hw ⟨x, hx.1, hxw⟩, hxw⟩⟩
  let size := (3⁻¹ : ℝ) ^ n
  have hInside : ∀ w ∈ words, cantorRetainedInterval w ⊆ Icc (a - size) (b + size) := by
    intro w hw
    obtain ⟨x, hxJ, hxw⟩ := (Finset.mem_filter.1 hw).2
    exact retainedInterval_subset_thickened_Icc (hLevel w hw) hxJ hxw
  have hSize : 0 ≤ size := pow_nonneg (by norm_num) _
  have hOrder : a - size ≤ b + size := by linarith only [hab, hSize]
  have hSpan := dyadicCantorProbability_biUnion_retained_le_span words hOrder hLevel hInside
  have hWidth : b + size - (a - size) = b - a + 2 * (3⁻¹ : ℝ)^n := by
    dsimp only [size]
    ring
  rw [hWidth] at hSpan
  calc
    dyadicCantorProbability (Icc a b) = dyadicCantorProbability (Icc a b ∩ cantorSet) :=
      (measure_inter_conull dyadicCantorProbability_cantorSet_compl).symm
    _ ≤ dyadicCantorProbability (⋃ w ∈ words, cantorRetainedInterval w) := measure_mono hCover
    _ ≤ _ := hSpan

/-- The sharp interval mass bound for the actual dyadic pushforward in the textbook.
It applies at every finite interval length, including zero.

Math Workspace anchor: h-3a073c88389c4b7d
-/
theorem dyadicCantorProbability_Icc_le_rpow {a b : ℝ} (hab : a ≤ b) :
    dyadicCantorProbability (Icc a b) ≤ ENNReal.ofReal ((b - a) ^ cantorCriticalExponent) := by
  have hSize : Tendsto (fun n : ℕ => (3⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hWidth :
      Tendsto (fun n : ℕ => b - a + 2 * (3⁻¹ : ℝ) ^ n) atTop (𝓝 (b - a)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := b - a)).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hSize)
  have hLimit := ((ENNReal.continuous_ofReal.comp
    (Real.continuous_rpow_const cantor_critical_exponent_pos.le)).tendsto (b - a)).comp hWidth
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit
    (fun n => dyadicCantorProbability_Icc_le_thickened_level hab n)

end MathLibrary.GeometricMeasureTheory
