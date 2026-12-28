import MathLibrary.LinearAlgebra.BrauerOvalRootCount

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Metric Set
open scoped BigOperators

noncomputable section

private def strictComparisonMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 5; 1, 8]

private def strictComparisonRadius (i : Fin 2) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖strictComparisonMatrix i k‖

private theorem strictComparisonRadius_zero : strictComparisonRadius 0 = 5 := by
  unfold strictComparisonRadius
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
  change ‖(5 : ℂ)‖ = 5
  norm_num

private theorem strictComparisonRadius_one : strictComparisonRadius 1 = 1 := by
  unfold strictComparisonRadius
  rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
  change ‖(1 : ℂ)‖ = 1
  norm_num

private theorem strictComparisonCassini_eq :
    brauer_cassini_union strictComparisonMatrix = {z | ‖z‖ * ‖z - (8 : ℂ)‖ ≤ 5} := by
  ext z
  change (∃ i j : Fin 2, i < j ∧
    ‖z - strictComparisonMatrix i i‖ * ‖z - strictComparisonMatrix j j‖ ≤
      strictComparisonRadius i * strictComparisonRadius j) ↔ _
  constructor
  · rintro ⟨i, j, hij, hz⟩
    fin_cases i <;> fin_cases j <;> norm_num [strictComparisonMatrix, strictComparisonRadius_zero,
      strictComparisonRadius_one] at *
    exact hz
  · intro hz
    refine ⟨0, 1, by decide, ?_⟩
    simpa [strictComparisonMatrix, strictComparisonRadius_zero, strictComparisonRadius_one] using hz

/-- Math Workspace anchor: h-645972fa1bbead7e
The actual Cassini oval is a proper compact subset of the two row disks,
with the point 4 witnessing strictness. -/
theorem brauer_strict_disk_comparison_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 5; 1, 8]
    let radius (i : Fin 2) := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let D (i : Fin 2) := closedBall (A i i) (radius i)
    let K := brauer_cassini_union A
    radius 0 = 5 ∧ radius 1 = 1 ∧
    D 0 = {z | ‖z‖ ≤ 5} ∧ D 1 = {z | ‖z - (8 : ℂ)‖ ≤ 1} ∧
    K = {z | ‖z‖ * ‖z - (8 : ℂ)‖ ≤ 5} ∧
    IsCompact K ∧ IsCompact (D 0 ∪ D 1) ∧ K ⊂ (D 0 ∪ D 1) ∧
    (4 : ℂ) ∈ D 0 ∧ (4 : ℂ) ∉ K ∧ ‖(4 : ℂ)‖ * ‖(4 : ℂ) - 8‖ = 16 := by
  intro A radius D K
  have hRadius0 : radius 0 = 5 := strictComparisonRadius_zero
  have hRadius1 : radius 1 = 1 := strictComparisonRadius_one
  have hDisk0 : D 0 = {z | ‖z‖ ≤ 5} := by
    change closedBall (0 : ℂ) (radius 0) = _
    rw [hRadius0]
    ext z
    simp [dist_eq_norm]
  have hDisk1 : D 1 = {z | ‖z - (8 : ℂ)‖ ≤ 1} := by
    change closedBall (8 : ℂ) (radius 1) = _
    rw [hRadius1]
    ext z
    simp [dist_eq_norm]
  have hOval : K = {z | ‖z‖ * ‖z - (8 : ℂ)‖ ≤ 5} := strictComparisonCassini_eq
  have hSubset : K ⊆ D 0 ∪ D 1 := by
    rw [hOval, hDisk0, hDisk1]
    intro z hz
    change ‖z‖ * ‖z - (8 : ℂ)‖ ≤ 5 at hz
    change ‖z‖ ≤ 5 ∨ ‖z - (8 : ℂ)‖ ≤ 1
    by_contra! hOutside
    nlinarith [mul_pos (sub_pos.mpr hOutside.1) (sub_pos.mpr hOutside.2)]
  have hDiskCompact (i : Fin 2) : IsCompact (D i) :=
    isCompact_closedBall (A i i) (radius i)
  have hUnionCompact : IsCompact (D 0 ∪ D 1) := (hDiskCompact 0).union (hDiskCompact 1)
  have hOvalClosed : IsClosed K := by
    rw [hOval]
    exact isClosed_le (continuous_norm.mul (continuous_id.sub continuous_const).norm) continuous_const
  have hOvalCompact : IsCompact K := hUnionCompact.of_isClosed_subset hOvalClosed hSubset
  have hPoint : (4 : ℂ) ∈ D 0 := by
    rw [hDisk0]
    change ‖(4 : ℂ)‖ ≤ 5
    norm_num
  have hProduct : ‖(4 : ℂ)‖ * ‖(4 : ℂ) - 8‖ = 16 := by
    rw [show (4 : ℂ) - 8 = -4 by norm_num, norm_neg]
    norm_num
  have hOutside : (4 : ℂ) ∉ K := by
    rw [hOval]
    change ¬ ‖(4 : ℂ)‖ * ‖(4 : ℂ) - 8‖ ≤ 5
    rw [hProduct]
    norm_num
  have hStrict : K ⊂ (D 0 ∪ D 1) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hSubset, ?_⟩
    intro hSame
    apply hOutside
    rw [hSame]
    exact Or.inl hPoint
  exact ⟨hRadius0, hRadius1, hDisk0, hDisk1, hOval, hOvalCompact, hUnionCompact, hStrict,
    hPoint, hOutside, hProduct⟩

end

end MathLibrary.LinearAlgebra
