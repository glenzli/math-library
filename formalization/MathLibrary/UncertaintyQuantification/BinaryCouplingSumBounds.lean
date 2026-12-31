import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Set
open scoped BigOperators

noncomputable section

/-- A joint mass table on the two given binary supports, with the original fixed marginals. -/
def admissibleBinaryCoupling (π : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∑ i, ∑ j, π i j) = 1 ∧
    (∑ j, π 1 j) = 7 / 10 ∧ (∑ i, π i 1) = 2 / 5

/-- The four cells expressed in terms of the mass `z` on `(1,1)`. -/
def binaryCouplingOfOverlap (z : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 then (if j = 0 then z - 1 / 10 else 2 / 5 - z)
  else (if j = 0 then 7 / 10 - z else z)

/-- The event in the textbook is the non-strict deadline `X + Y ≤ t`. -/
def binarySumCDF (π : Fin 2 → Fin 2 → ℝ) (t : ℕ) : ℝ :=
  ∑ i, ∑ j, if i.val + j.val ≤ t then π i j else 0

theorem binaryCoupling_overlap_iff (π : Fin 2 → Fin 2 → ℝ) :
    admissibleBinaryCoupling π ↔ ∃ z ∈ Icc (1 / 10 : ℝ) (2 / 5), π = binaryCouplingOfOverlap z := by
  constructor
  · rintro ⟨hNonneg, hTotal, hRow, hCol⟩
    simp only [Fin.sum_univ_two] at hTotal hRow hCol
    refine ⟨π 1 1, ⟨by linarith [hNonneg 0 0], by linarith [hNonneg 0 1]⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [binaryCouplingOfOverlap] <;> linarith
  · rintro ⟨z, ⟨hLow, hHigh⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [binaryCouplingOfOverlap] <;> linarith
    · norm_num [binaryCouplingOfOverlap, Fin.sum_univ_two]
    · norm_num [binaryCouplingOfOverlap, Fin.sum_univ_two]
    · norm_num [binaryCouplingOfOverlap, Fin.sum_univ_two]

theorem binaryCoupling_cdf_zero (z : ℝ) :
    binarySumCDF (binaryCouplingOfOverlap z) 0 = z - 1 / 10 := by
  norm_num [binarySumCDF, binaryCouplingOfOverlap, Fin.sum_univ_two]

theorem binaryCoupling_cdf_one (z : ℝ) :
    binarySumCDF (binaryCouplingOfOverlap z) 1 = 1 - z := by
  norm_num [binarySumCDF, binaryCouplingOfOverlap, Fin.sum_univ_two]
  ring

/-- Math Workspace anchor: h-94b652d011f64802

Exercise 30.1. These intervals are exact ranges over all admissible couplings,
so both endpoints in each bound are attained. -/
theorem binary_deadline_cdf_sharp_bounds :
    {r | ∃ π, admissibleBinaryCoupling π ∧ binarySumCDF π 0 = r} = Icc (0 : ℝ) (3 / 10) ∧
    {r | ∃ π, admissibleBinaryCoupling π ∧ binarySumCDF π 1 = r} = Icc (3 / 5 : ℝ) (9 / 10) := by
  constructor
  · ext r
    change (∃ π, admissibleBinaryCoupling π ∧ binarySumCDF π 0 = r) ↔ 0 ≤ r ∧ r ≤ 3 / 10
    constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨z, ⟨hLow, hHigh⟩, rfl⟩ := (binaryCoupling_overlap_iff π).mp hπ
      rw [binaryCoupling_cdf_zero]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hLow, hHigh⟩
      refine ⟨binaryCouplingOfOverlap (r + 1 / 10), ?_, ?_⟩
      · exact (binaryCoupling_overlap_iff _).mpr ⟨r + 1 / 10, ⟨by linarith, by linarith⟩, rfl⟩
      · rw [binaryCoupling_cdf_zero]
        ring
  · ext r
    change (∃ π, admissibleBinaryCoupling π ∧ binarySumCDF π 1 = r) ↔ 3 / 5 ≤ r ∧ r ≤ 9 / 10
    constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨z, ⟨hLow, hHigh⟩, rfl⟩ := (binaryCoupling_overlap_iff π).mp hπ
      rw [binaryCoupling_cdf_one]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hLow, hHigh⟩
      refine ⟨binaryCouplingOfOverlap (1 - r), ?_, ?_⟩
      · exact (binaryCoupling_overlap_iff _).mpr ⟨1 - r, ⟨by linarith, by linarith⟩, rfl⟩
      · rw [binaryCoupling_cdf_one, sub_sub_cancel]

end

end MathLibrary.UncertaintyQuantification
