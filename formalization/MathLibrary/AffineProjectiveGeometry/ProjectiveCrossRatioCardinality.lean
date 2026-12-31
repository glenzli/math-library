import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioReordering
import Mathlib.Data.Set.Card

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioCardinality

open ProjectiveCrossRatio ProjectiveCrossRatioClassification ProjectiveCrossRatioReordering

noncomputable section

/-- The three real cross ratios for which some of the reordering expressions coincide. -/
def harmonicRatios : Set ℝ := {-1, 1/2, 2}

private def sixEntries (r : ℝ) : Fin 6 → ℝ := ![r, 1/r, 1-r, 1/(1-r), (r-1)/r, r/(r-1)]

private theorem range_sixEntries (r : ℝ) : Set.range (sixEntries r) = sixCrossRatios r := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [sixEntries, sixCrossRatios]
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private theorem sixEntries_injective {r : ℝ} (h₀ : r ≠ 0) (h₁ : r ≠ 1) (harmonic : r ∉ harmonicRatios) :
    Function.Injective (sixEntries r) := by
  have hn1 : r ≠ -1 := fun h => harmonic (Or.inl h)
  have hnHalf : r ≠ 1/2 := fun h => harmonic (Or.inr (Or.inl h))
  have hnTwo : r ≠ 2 := fun h => harmonic (Or.inr (Or.inr h))
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have hsub' : 1 - r ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hplus : r + 1 ≠ 0 := fun he => hn1 (by linarith only [he])
  have hminus : r - 2 ≠ 0 := sub_ne_zero.mpr hnTwo
  have increasing {i j : Fin 6} (hij : i < j) : sixEntries r i ≠ sixEntries r j := by
    intro he
    fin_cases i <;> fin_cases j <;> try omega
    all_goals
      simp [sixEntries] at he
      field_simp at he
      first
      | nlinarith only [he, sq_nonneg (r - 1/2)]
      | exact hnHalf (by nlinarith only [he])
      | exact hnTwo (by nlinarith only [he])
      | exact hn1 (by nlinarith only [he])
      | exact mul_ne_zero hsub hplus (by nlinarith only [he])
      | exact mul_ne_zero h₀ hminus (by nlinarith only [he])
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact increasing h he
  · exact increasing h he.symm

/-- At each harmonic cross ratio the set of reordered values is exactly the harmonic set. -/
theorem sixCrossRatios_eq_harmonic {r : ℝ} (h : r ∈ harmonicRatios) : sixCrossRatios r = harmonicRatios := by
  rcases h with rfl | rfl | rfl <;> ext x <;>
    norm_num [sixCrossRatios, harmonicRatios, or_assoc, or_left_comm, or_comm]

private theorem harmonicRatios_ncard : harmonicRatios.ncard = 3 := by
  unfold harmonicRatios
  rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]

/-- Away from the harmonic set, the actual set of six formulas has six elements. -/
theorem sixCrossRatios_ncard_of_nonharmonic {r : ℝ} (h₀ : r ≠ 0) (h₁ : r ≠ 1) (h : r ∉ harmonicRatios) :
    (sixCrossRatios r).ncard = 6 := by
  rw [← range_sixEntries, Set.ncard_range_of_injective (sixEntries_injective h₀ h₁ h)]
  simp

/-- If the initial ratio is harmonic, all permutations give exactly `{-1,1/2,2}`. -/
theorem reorderings_eq_harmonic (P : Fin 4 → Point) (hp : Function.Injective P)
    (h : orderedCrossRatio P hp ∈ harmonicRatios) : Set.range (reorderedCrossRatio P hp) = harmonicRatios := by
  rw [reorderedCrossRatio_range, sixCrossRatios_eq_harmonic h]

/-- The number of different reordered cross ratios is three exactly for harmonic initial ratios. -/
theorem reorderings_ncard_three_iff (P : Fin 4 → Point) (hp : Function.Injective P) :
    (Set.range (reorderedCrossRatio P hp)).ncard = 3 ↔ orderedCrossRatio P hp ∈ harmonicRatios := by
  obtain ⟨h₀, h₁⟩ := crossRatio_ne_zero_one (injective_fourDistinct hp)
  constructor
  · intro he
    by_contra hn
    rw [reorderedCrossRatio_range, sixCrossRatios_ncard_of_nonharmonic (r := orderedCrossRatio P hp) h₀ h₁ hn] at he
    norm_num at he
  · intro h
    rw [reorderings_eq_harmonic P hp h, harmonicRatios_ncard]

/-- Every other allowed initial cross ratio gives exactly six distinct values. -/
theorem reorderings_ncard_six_iff (P : Fin 4 → Point) (hp : Function.Injective P) :
    (Set.range (reorderedCrossRatio P hp)).ncard = 6 ↔ orderedCrossRatio P hp ∉ harmonicRatios := by
  obtain ⟨h₀, h₁⟩ := crossRatio_ne_zero_one (injective_fourDistinct hp)
  constructor
  · intro he hh
    rw [reorderings_eq_harmonic P hp hh, harmonicRatios_ncard] at he
    norm_num at he
  · intro hn
    rw [reorderedCrossRatio_range, sixCrossRatios_ncard_of_nonharmonic (r := orderedCrossRatio P hp) h₀ h₁ hn]

/-- Math Workspace anchor: h-1ffe4e8ae802db61. The real reordering values number three or six. -/
theorem reorderings_ncard_three_or_six (P : Fin 4 → Point) (hp : Function.Injective P) :
    (Set.range (reorderedCrossRatio P hp)).ncard = 3 ∨ (Set.range (reorderedCrossRatio P hp)).ncard = 6 := by
  by_cases h : orderedCrossRatio P hp ∈ harmonicRatios
  · exact Or.inl ((reorderings_ncard_three_iff P hp).mpr h)
  · exact Or.inr ((reorderings_ncard_six_iff P hp).mpr h)

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioCardinality
