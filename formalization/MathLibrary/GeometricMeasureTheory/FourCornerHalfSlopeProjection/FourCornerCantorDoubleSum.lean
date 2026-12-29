import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorCode
import Mathlib.Analysis.Real.OfDigits

/-! # The sum of the base-four Cantor set and twice itself -/

noncomputable section

open Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

private def bitDigit (a : Bool) : Fin 4 := if a then 1 else 0

private def pairedDigit (a b : Bool) : Fin 4 :=
  if b then (if a then 3 else 2) else (if a then 1 else 0)

private theorem pairedDigit_surjective (d : Fin 4) :
    ∃ a b : Bool, pairedDigit a b = d := by
  fin_cases d
  · exact ⟨false, false, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨false, true, rfl⟩
  · exact ⟨true, true, rfl⟩

private def scaledCode (a : ℕ → Bool) : ℝ :=
  3 * Real.ofDigits (fun j => bitDigit (a j))

private theorem cantor_set_eq_scaled_code :
    fourCornerCantorSet = range scaledCode := by
  rw [fourCornerCantorSet]
  congr 1
  funext a
  rw [scaledCode, Real.ofDigits, ← tsum_mul_left]
  apply tsum_congr
  intro j
  cases hj : a j <;> norm_num [hj, Real.ofDigitsTerm, bitDigit, ← inv_pow]

private theorem sum_scaled_code_pair (a b : ℕ → Bool) :
    scaledCode a + (2 : ℝ) • scaledCode b =
      3 * Real.ofDigits (fun j => pairedDigit (a j) (b j)) := by
  have hDigits : Real.ofDigits (fun j => pairedDigit (a j) (b j)) =
      Real.ofDigits (fun j => bitDigit (a j)) +
        2 * Real.ofDigits (fun j => bitDigit (b j)) := by
    simp only [Real.ofDigits]
    rw [← tsum_mul_left, ← Real.summable_ofDigitsTerm.tsum_add
      (Real.summable_ofDigitsTerm.mul_left _)]
    apply tsum_congr
    intro j
    cases ha : a j <;> cases hb : b j <;>
      norm_num [ha, hb, Real.ofDigitsTerm, pairedDigit, bitDigit]
    ring
  simp only [scaledCode, smul_eq_mul, hDigits]
  ring

/-- Combining the two allowed digit sequences gives the full closed interval.
Each of the four digits can be chosen independently, and the all-three
expansion supplies the right endpoint. -/
theorem four_corner_cantor_sum_double :
    fourCornerCantorSet + (2 : ℝ) • fourCornerCantorSet = Icc 0 3 := by
  rw [cantor_set_eq_scaled_code]
  apply Subset.antisymm
  · rintro z ⟨u, ⟨a, rfl⟩, v, ⟨w, ⟨b, rfl⟩, rfl⟩, rfl⟩
    change scaledCode a + (2 : ℝ) • scaledCode b ∈ Icc 0 3
    rw [sum_scaled_code_pair]
    exact ⟨by linarith [Real.ofDigits_nonneg (digits := fun j => pairedDigit (a j) (b j))],
      by linarith [Real.ofDigits_le_one (digits := fun j => pairedDigit (a j) (b j))]⟩
  · intro z hz
    have hScaled : z / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨digits, _, hDigits⟩ := Real.ofDigits_SurjOn (b := 4) (by decide) hScaled
    choose a b hab using fun j : ℕ => pairedDigit_surjective (digits j)
    refine ⟨scaledCode a, ⟨a, rfl⟩, (2 : ℝ) • scaledCode b,
      ⟨scaledCode b, ⟨b, rfl⟩, rfl⟩, ?_⟩
    change scaledCode a + (2 : ℝ) • scaledCode b = z
    rw [sum_scaled_code_pair, show (fun j => pairedDigit (a j) (b j)) = digits from funext hab,
      hDigits]
    ring

end MathLibrary.GeometricMeasureTheory
