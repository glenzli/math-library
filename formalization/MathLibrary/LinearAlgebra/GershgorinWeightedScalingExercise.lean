import MathLibrary.LinearAlgebra.WeightedGershgorinCounts

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Metric Set
open scoped BigOperators

/-- Math Workspace anchor: h-5e848ff11bbd125a
Diagonal weights turn the two ordinary disks of exercise 43.3 into equal smaller
ones. The actual weighted disks exclude zero, proving invertibility. -/
theorem gershgorin_weighted_scaling_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![3, 4; 1, 3]
    let w : Fin 2 → ℝ := ![2, 1]
    let W := diagonal fun i => (w i : ℂ)
    let B := W⁻¹ * A * W
    let r (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : ℝ :=
      ∑ j ∈ Finset.univ.erase i, ‖M i j‖
    let D (i : Fin 2) := closedBall (A i i) (r A i)
    let DWeighted (i : Fin 2) := closedBall (A i i) (brauer_weighted_row_radius A w i)
    B = !![3, 2; 2, 3] ∧ B.charpoly = A.charpoly ∧
      r A 0 = 4 ∧ r A 1 = 1 ∧
      (∀ i, r B i = 2 ∧ brauer_weighted_row_radius A w i = 2) ∧
      D 0 = closedBall (3 : ℂ) 4 ∧ D 1 = closedBall (3 : ℂ) 1 ∧
      (∀ i, DWeighted i = closedBall (3 : ℂ) 2) ∧
      (⋃ i, D i) = closedBall (3 : ℂ) 4 ∧ (⋃ i, DWeighted i) = closedBall (3 : ℂ) 2 ∧
      (0 : ℂ) ∈ (⋃ i, D i) ∧ (0 : ℂ) ∉ (⋃ i, DWeighted i) ∧
      (0 : ℂ) ∉ spectrum ℂ A ∧ IsUnit A := by
  classical
  intro A w W B r D DWeighted
  have hErase0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hErase1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hPositive (i : Fin 2) : 0 < w i := by
    fin_cases i
    · change (0 : ℝ) < 2
      norm_num
    · change (0 : ℝ) < 1
      norm_num
  have hWeighted := weighted_gershgorin_counts A w hPositive
  have hB : B = !![3, 2; 2, 3] := by
    have hEntry (i j : Fin 2) : B i j = A i j * ((w j : ℂ) / (w i : ℂ)) :=
      hWeighted.2.1 i j
    ext i j
    rw [hEntry]
    fin_cases i <;> fin_cases j
    · change (3 : ℂ) * (2 / 2) = 3
      norm_num
    · change (4 : ℂ) * (1 / 2) = 2
      norm_num
    · change (1 : ℂ) * (2 / 1) = 2
      norm_num
    · change (3 : ℂ) * (1 / 1) = 3
      norm_num
  have hRadius0 : r A 0 = 4 := by
    change (∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖A 0 j‖) = 4
    rw [hErase0, Finset.sum_singleton]
    change ‖(4 : ℂ)‖ = 4
    norm_num
  have hRadius1 : r A 1 = 1 := by
    change (∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖A 1 j‖) = 1
    rw [hErase1, Finset.sum_singleton]
    change ‖(1 : ℂ)‖ = 1
    norm_num
  have hRadii (i : Fin 2) : r B i = 2 ∧ brauer_weighted_row_radius A w i = 2 := by
    fin_cases i
    · constructor
      · change (∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖B 0 j‖) = 2
        rw [hErase0, Finset.sum_singleton, hB]
        change ‖(2 : ℂ)‖ = 2
        norm_num
      · change (∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖A 0 j‖ * w j / w 0) = 2
        rw [hErase0, Finset.sum_singleton]
        change ‖(4 : ℂ)‖ * 1 / 2 = 2
        norm_num
    · constructor
      · change (∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖B 1 j‖) = 2
        rw [hErase1, Finset.sum_singleton, hB]
        change ‖(2 : ℂ)‖ = 2
        norm_num
      · change (∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖A 1 j‖ * w j / w 1) = 2
        rw [hErase1, Finset.sum_singleton]
        change ‖(1 : ℂ)‖ * 2 / 1 = 2
        norm_num
  have hDisk0 : D 0 = closedBall (3 : ℂ) 4 := by
    change closedBall (3 : ℂ) (r A 0) = _
    rw [hRadius0]
  have hDisk1 : D 1 = closedBall (3 : ℂ) 1 := by
    change closedBall (3 : ℂ) (r A 1) = _
    rw [hRadius1]
  have hCenter (i : Fin 2) : A i i = 3 := by fin_cases i <;> rfl
  have hWeightedDisks (i : Fin 2) : DWeighted i = closedBall (3 : ℂ) 2 := by
    change closedBall (A i i) (brauer_weighted_row_radius A w i) = _
    rw [hCenter, (hRadii i).2]
  have hOrdinaryUnion : (⋃ i, D i) = closedBall (3 : ℂ) 4 := by
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro i
      fin_cases i
      · exact hDisk0.le
      · change D 1 ⊆ closedBall (3 : ℂ) 4
        rw [hDisk1]
        exact closedBall_subset_closedBall (by norm_num)
    · rw [← hDisk0]
      exact Set.subset_iUnion D 0
  have hWeightedUnion : (⋃ i, DWeighted i) = closedBall (3 : ℂ) 2 := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun i => (hWeightedDisks i).le
    · rw [← hWeightedDisks 0]
      exact Set.subset_iUnion DWeighted 0
  have hZeroOrdinary : (0 : ℂ) ∈ ⋃ i, D i := by
    rw [hOrdinaryUnion]
    norm_num [mem_closedBall, dist_eq_norm]
  have hZeroWeighted : (0 : ℂ) ∉ ⋃ i, DWeighted i := by
    rw [hWeightedUnion]
    norm_num [mem_closedBall, dist_eq_norm]
  have hZeroSpectrum : (0 : ℂ) ∉ spectrum ℂ A :=
    fun hZero => hZeroWeighted (hWeighted.2.2.1 hZero)
  exact ⟨hB, hWeighted.1, hRadius0, hRadius1, hRadii, hDisk0, hDisk1, hWeightedDisks,
    hOrdinaryUnion, hWeightedUnion, hZeroOrdinary, hZeroWeighted, hZeroSpectrum,
    spectrum.isUnit_of_zero_notMem ℂ hZeroSpectrum⟩

end MathLibrary.LinearAlgebra
