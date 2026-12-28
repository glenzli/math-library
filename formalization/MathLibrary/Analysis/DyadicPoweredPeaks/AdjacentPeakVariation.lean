import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace MathLibrary.Analysis

open Set
open scoped BigOperators ENNReal

/-- A chain of closed intervals listed from right to left contributes at most
the variation of a containing interval. -/
theorem sum_eVariationOn_Icc_le_of_reverse_adjacent
    {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] {F : α → E}
    {a b : α} {l r : ℕ → α}
    (hBounds : ∀ n, a ≤ l n ∧ l n ≤ r n ∧ r n ≤ b)
    (hAdjacent : ∀ n, r (n + 1) = l n) (N : ℕ) :
    (∑ n ∈ Finset.range N, eVariationOn F (Icc (l n) (r n))) ≤
      eVariationOn F (Icc a b) := by
  have hLeft : Antitone l :=
    antitone_nat_of_succ_le fun n => (hBounds (n + 1)).2.1.trans_eq (hAdjacent n)
  have hChain (k : ℕ) :
      (∑ n ∈ Finset.range (k + 1), eVariationOn F (Icc (l n) (r n))) =
        eVariationOn F (Icc (l k) (r 0)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, add_comm, hAdjacent k]
      exact (by
        simpa only [univ_inter] using
          eVariationOn.Icc_add_Icc F (s := (univ : Set α))
            (hLeft (Nat.le_succ k)) ((hLeft (Nat.zero_le k)).trans (hBounds 0).2.1)
            (mem_univ (l k)))
  cases N with
  | zero => simp
  | succ k =>
    rw [hChain k]
    exact eVariationOn.mono F (Icc_subset_Icc (hBounds k).1 (hBounds 0).2.2)

private theorem ofReal_two_mul_peak_le_eVariationOn
    {F : ℝ → ℝ} {l m r A : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) (hA : 0 ≤ A)
    (hLeft : F l = 0) (hPeak : F m = A) (hRight : F r = 0) :
    ENNReal.ofReal (2 * A) ≤ eVariationOn F (Icc l r) := by
  have hFirst := eVariationOn.edist_le F (left_mem_Icc.mpr hlm) (right_mem_Icc.mpr hlm)
  have hSecond := eVariationOn.edist_le F (left_mem_Icc.mpr hmr) (right_mem_Icc.mpr hmr)
  rw [edist_dist, Real.dist_eq, hLeft, hPeak, zero_sub, abs_neg, abs_of_nonneg hA] at hFirst
  rw [edist_dist, Real.dist_eq, hPeak, hRight, sub_zero, abs_of_nonneg hA] at hSecond
  rw [two_mul, ENNReal.ofReal_add hA hA]
  calc
    ENNReal.ofReal A + ENNReal.ofReal A ≤
        eVariationOn F (Icc l m) + eVariationOn F (Icc m r) :=
      add_le_add hFirst hSecond
    _ = eVariationOn F (Icc l r) := by
      simpa only [univ_inter] using
        eVariationOn.Icc_add_Icc F (s := (univ : Set ℝ)) hlm hmr (mem_univ m)

/-- Each peak contributes its rise and its fall to the finite lower bound. -/
theorem sum_ofReal_two_mul_peak_heights_le_eVariationOn
    {F : ℝ → ℝ} {a b : ℝ} {l m r A : ℕ → ℝ}
    (hBounds : ∀ n, a ≤ l n ∧ l n ≤ r n ∧ r n ≤ b)
    (hAdjacent : ∀ n, r (n + 1) = l n)
    (hMid : ∀ n, l n ≤ m n ∧ m n ≤ r n)
    (hNonneg : ∀ n, 0 ≤ A n)
    (hLeft : ∀ n, F (l n) = 0) (hPeak : ∀ n, F (m n) = A n)
    (hRight : ∀ n, F (r n) = 0) (N : ℕ) :
    (∑ n ∈ Finset.range N, ENNReal.ofReal (2 * A n)) ≤
      eVariationOn F (Icc a b) := by
  apply le_trans _ (sum_eVariationOn_Icc_le_of_reverse_adjacent (F := F) hBounds hAdjacent N)
  exact Finset.sum_le_sum fun n _ =>
    ofReal_two_mul_peak_le_eVariationOn (hMid n).1 (hMid n).2
      (hNonneg n) (hLeft n) (hPeak n) (hRight n)

/-- Absolute continuity on the containing interval forces the nonnegative
heights of such successive peaks to be summable. -/
theorem summable_peak_heights_of_absolutelyContinuousOnInterval
    {F : ℝ → ℝ} {a b : ℝ} {l m r A : ℕ → ℝ}
    (hBounds : ∀ n, a ≤ l n ∧ l n ≤ r n ∧ r n ≤ b)
    (hAdjacent : ∀ n, r (n + 1) = l n)
    (hMid : ∀ n, l n ≤ m n ∧ m n ≤ r n)
    (hNonneg : ∀ n, 0 ≤ A n)
    (hLeft : ∀ n, F (l n) = 0) (hPeak : ∀ n, F (m n) = A n)
    (hRight : ∀ n, F (r n) = 0)
    (hF : AbsolutelyContinuousOnInterval F a b) : Summable A := by
  obtain ⟨hal, hlr, hrb⟩ := hBounds 0
  have hab : a ≤ b := hal.trans (hlr.trans hrb)
  have hFinite : eVariationOn F (Icc a b) ≠ ∞ := by
    simpa only [uIcc_of_le hab, BoundedVariationOn] using hF.boundedVariationOn
  apply summable_of_sum_range_le hNonneg
  intro N
  have hVariation :=
    sum_ofReal_two_mul_peak_heights_le_eVariationOn
      hBounds hAdjacent hMid hNonneg hLeft hPeak hRight N
  have hNonnegDouble : ∀ n ∈ Finset.range N, 0 ≤ 2 * A n :=
    fun n _ => mul_nonneg (by norm_num) (hNonneg n)
  rw [← ENNReal.ofReal_sum_of_nonneg hNonnegDouble] at hVariation
  have hDoubleSum := ENNReal.toReal_mono hFinite hVariation
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hNonnegDouble)] at hDoubleSum
  exact (Finset.sum_le_sum fun n _ => by linarith [hNonneg n]).trans hDoubleSum

end MathLibrary.Analysis
