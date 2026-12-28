import MathLibrary.LinearAlgebra.BrauerOvalRootCount

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Metric Polynomial Set
open scoped BigOperators

noncomputable section

private def separatedDisksMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 20; 1 / 20, 3]

private def separatedDisksRadius (i : Fin 2) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖separatedDisksMatrix i k‖

private theorem separatedDisksRadius_zero : separatedDisksRadius 0 = 20 := by
  unfold separatedDisksRadius
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
  change ‖(20 : ℂ)‖ = 20
  norm_num

private theorem separatedDisksRadius_one : separatedDisksRadius 1 = 1 / 20 := by
  unfold separatedDisksRadius
  rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
  change ‖(1 / 20 : ℂ)‖ = 1 / 20
  norm_num [norm_div]

private theorem separatedDisksCassini_eq :
    brauer_cassini_union separatedDisksMatrix = {z | ‖z‖ * ‖z - (3 : ℂ)‖ ≤ 1} := by
  ext z
  change (∃ i j : Fin 2, i < j ∧
    ‖z - separatedDisksMatrix i i‖ * ‖z - separatedDisksMatrix j j‖ ≤
      separatedDisksRadius i * separatedDisksRadius j) ↔ _
  constructor
  · rintro ⟨i, j, hij, hz⟩
    fin_cases i <;> fin_cases j <;> norm_num [separatedDisksRadius_zero,
      separatedDisksRadius_one, separatedDisksMatrix] at *
    exact hz
  · intro hz
    refine ⟨0, 1, by decide, ?_⟩
    simpa [separatedDisksRadius_zero, separatedDisksRadius_one, separatedDisksMatrix] using hz

private theorem separatedDisksRoot_mem {z : ℂ} (hz : z ∈ separatedDisksMatrix.charpoly.roots) :
    z ∈ brauer_cassini_union separatedDisksMatrix := by
  have hRoot := (Polynomial.mem_roots separatedDisksMatrix.charpoly_monic.ne_zero).mp hz
  have hEigen : Module.End.HasEigenvalue separatedDisksMatrix.toLin' z := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    rw [Matrix.spectrum_toLin']
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hRoot
  exact brauer_spectral_inclusion (by decide) hEigen

/-- Math Workspace anchor: h-61d8270e7f56d014
The nested row disks and the two disjoint unit disks, with one root each by the
Brauer count on their compact intersections with the Cassini region. -/
theorem brauer_separated_disks_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 20; 1 / 20, 3]
    let radius (i : Fin 2) := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let rowDisc (i : Fin 2) := closedBall (A i i) (radius i)
    let left := closedBall (0 : ℂ) 1
    let right := closedBall (3 : ℂ) 1
    let K := brauer_cassini_union A
    let rootCount (D : Set ℂ) := (A.charpoly.roots.filter fun z => z ∈ D).card
    radius 0 = 20 ∧ radius 1 = 1 / 20 ∧ rowDisc 1 ⊆ rowDisc 0 ∧
    (rowDisc 0 ∩ rowDisc 1).Nonempty ∧ K = {z | ‖z‖ * ‖z - (3 : ℂ)‖ ≤ 1} ∧
    Disjoint left right ∧ K = (K ∩ left) ∪ (K ∩ right) ∧
    IsCompact (K ∩ left) ∧ IsCompact (K ∩ right) ∧
    rootCount (K ∩ left) = 1 ∧ rootCount (K ∩ right) = 1 ∧
    rootCount left = 1 ∧ rootCount right = 1 := by
  intro A radius rowDisc left right K rootCount
  have hRadiusZero : radius 0 = 20 := separatedDisksRadius_zero
  have hRadiusOne : radius 1 = 1 / 20 := separatedDisksRadius_one
  have hRowZero : rowDisc 0 = closedBall (0 : ℂ) 20 := by
    change closedBall (0 : ℂ) (radius 0) = _
    rw [hRadiusZero]
  have hRowOne : rowDisc 1 = closedBall (3 : ℂ) (1 / 20) := by
    change closedBall (3 : ℂ) (radius 1) = _
    rw [hRadiusOne]
  have hDistance : dist (3 : ℂ) 0 = 3 := by norm_num [dist_eq_norm]
  have hNested : rowDisc 1 ⊆ rowDisc 0 := by
    rw [hRowOne, hRowZero]
    intro z hz
    have h := dist_triangle z (3 : ℂ) 0
    rw [hDistance] at h
    have hzBound := mem_closedBall.mp hz
    exact mem_closedBall.mpr (by linarith)
  have hOverlap : (rowDisc 0 ∩ rowDisc 1).Nonempty := by
    have hCenter : (3 : ℂ) ∈ rowDisc 1 := by
      rw [hRowOne]
      exact mem_closedBall_self (by norm_num)
    exact ⟨3, hNested hCenter, hCenter⟩
  have hCassini : K = {z | ‖z‖ * ‖z - (3 : ℂ)‖ ≤ 1} := separatedDisksCassini_eq
  have hClosed : IsClosed K := by
    rw [hCassini]
    exact isClosed_le (continuous_norm.mul ((continuous_id.sub continuous_const).norm))
      continuous_const
  have hSeparate : Disjoint left right := by
    apply closedBall_disjoint_closedBall
    rw [dist_comm, hDistance]
    norm_num
  have hCover : K ⊆ left ∪ right := by
    rw [hCassini]
    intro z hz
    change ‖z‖ * ‖z - (3 : ℂ)‖ ≤ 1 at hz
    have hProduct : dist z (0 : ℂ) * dist z (3 : ℂ) ≤ 1 := by
      simpa only [dist_eq_norm, sub_zero] using hz
    change dist z (0 : ℂ) ≤ 1 ∨ dist z (3 : ℂ) ≤ 1
    by_contra! hOutside
    nlinarith [mul_pos (sub_pos.mpr hOutside.1) (sub_pos.mpr hOutside.2)]
  have hPartition : K = (K ∩ left) ∪ (K ∩ right) := by
    apply Set.Subset.antisymm
    · intro z hz
      rcases hCover hz with hl | hr
      · exact Or.inl ⟨hz, hl⟩
      · exact Or.inr ⟨hz, hr⟩
    · exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hCompactLeft : IsCompact (K ∩ left) := (isCompact_closedBall (0 : ℂ) 1).inter_left hClosed
  have hCompactRight : IsCompact (K ∩ right) := (isCompact_closedBall (3 : ℂ) 1).inter_left hClosed
  have hPartDisjoint : Disjoint (K ∩ left) (K ∩ right) :=
    hSeparate.mono Set.inter_subset_right Set.inter_subset_right
  have hDiagonal_mem (i : Fin 2) : A i i ∈ K := by
    rw [hCassini]
    fin_cases i <;> norm_num [A]
  let diagonalIndices (D : Set ℂ) :=
    @Finset.filter (Fin 2) (fun i => A i i ∈ D) (fun _ => Classical.propDecidable _) Finset.univ
  have hDiagSame (D : Set ℂ) : diagonalIndices (K ∩ D) = diagonalIndices D := by
    unfold diagonalIndices
    exact @Finset.filter_congr (Fin 2) _ _ (fun _ => Classical.propDecidable _)
      (fun _ => Classical.propDecidable _) Finset.univ
      (fun i _ => ⟨And.right, fun h => ⟨hDiagonal_mem i, h⟩⟩)
  have hDiagLeft : (diagonalIndices left).card = 1 := by
    have hFiltered : diagonalIndices left = {0} := by
      ext i
      fin_cases i <;> norm_num [diagonalIndices, A, left, dist_eq_norm]
    rw [hFiltered, Finset.card_singleton]
  have hDiagRight : (diagonalIndices right).card = 1 := by
    have hFiltered : diagonalIndices right = {1} := by
      ext i
      fin_cases i <;> norm_num [diagonalIndices, A, right, dist_eq_norm]
    rw [hFiltered, Finset.card_singleton]
  have hRootSame (D : Set ℂ) : rootCount (K ∩ D) = rootCount D := by
    apply congrArg Multiset.card
    exact @Multiset.filter_congr ℂ _ _ (fun _ => Classical.propDecidable _)
      (fun _ => Classical.propDecidable _) A.charpoly.roots
      (fun z hz => ⟨And.right, fun h => ⟨separatedDisksRoot_mem hz, h⟩⟩)
  have hCountLeft : rootCount (K ∩ left) = 1 := by
    have h : rootCount (K ∩ left) = (diagonalIndices (K ∩ left)).card :=
      brauer_cassini_root_count (by decide : 2 ≤ 2) A
        hCompactLeft hCompactRight hPartDisjoint hPartition
    exact h.trans ((congrArg Finset.card (hDiagSame left)).trans hDiagLeft)
  have hCountRight : rootCount (K ∩ right) = 1 := by
    have h : rootCount (K ∩ right) = (diagonalIndices (K ∩ right)).card :=
      brauer_cassini_root_count (by decide : 2 ≤ 2) A hCompactRight hCompactLeft
        hPartDisjoint.symm (hPartition.trans (Set.union_comm _ _))
    exact h.trans ((congrArg Finset.card (hDiagSame right)).trans hDiagRight)
  exact ⟨hRadiusZero, hRadiusOne, hNested, hOverlap, hCassini, hSeparate, hPartition,
    hCompactLeft, hCompactRight, hCountLeft, hCountRight, (hRootSame left).symm.trans hCountLeft,
    (hRootSame right).symm.trans hCountRight⟩

end

end MathLibrary.LinearAlgebra
