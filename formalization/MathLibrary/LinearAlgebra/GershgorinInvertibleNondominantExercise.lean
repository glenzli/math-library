import MathLibrary.LinearAlgebra.GershgorinIsolatedDiskCount
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Metric Set
open scoped BigOperators

noncomputable section

private def nondominantMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 3]

private def nondominantRadius (i : Fin 2) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖nondominantMatrix i k‖

private theorem nondominantRadius_eq (i : Fin 2) : nondominantRadius i = 1 := by
  fin_cases i
  · change (∑ k ∈ Finset.univ.erase (0 : Fin 2), ‖nondominantMatrix 0 k‖) = 1
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    change ‖(1 : ℂ)‖ = 1
    norm_num
  · change (∑ k ∈ Finset.univ.erase (1 : Fin 2), ‖nondominantMatrix 1 k‖) = 1
    rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
    change ‖(1 : ℂ)‖ = 1
    norm_num

/-- Math Workspace anchor: h-084f4f2f3219949e
Two isolated unit disks count one root each for the actual invertible matrix,
whose first row fails strict diagonal dominance. -/
theorem gershgorin_invertible_nondominant_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 3]
    let r (i : Fin 2) : ℝ := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let D (i : Fin 2) := closedBall (A i i) (r i)
    let rootCount (S : Set ℂ) := (A.charpoly.roots.filter fun z => z ∈ S).card
    (∀ i, r i = 1) ∧ D 0 = closedBall (0 : ℂ) 1 ∧ D 1 = closedBall (3 : ℂ) 1 ∧
    Disjoint (D 0) (D 1) ∧ rootCount (D 0) = 1 ∧ rootCount (D 1) = 1 ∧
    ‖A 0 0‖ ≤ r 0 ∧ (¬ ∀ i, r i < ‖A i i‖) ∧
    A.det = -1 ∧ A.det ≠ 0 ∧ IsUnit A ∧ (0 : ℂ) ∉ spectrum ℂ A := by
  intro A r D rootCount
  have hRadii (i : Fin 2) : r i = 1 := nondominantRadius_eq i
  have hD0 : D 0 = closedBall (0 : ℂ) 1 := by
    change closedBall (0 : ℂ) (r 0) = _
    rw [hRadii]
  have hD1 : D 1 = closedBall (3 : ℂ) 1 := by
    change closedBall (3 : ℂ) (r 1) = _
    rw [hRadii]
  have hDis : Disjoint (D 0) (D 1) := by
    rw [hD0, hD1]
    apply closedBall_disjoint_closedBall
    norm_num [dist_eq_norm]
  let I : Finset (Fin 2) := {0}
  let U (J : Finset (Fin 2)) := ⋃ i ∈ J, D i
  have hCompl : Iᶜ = {1} := by decide
  have hLeft : U I = D 0 := by simp [U, I]
  have hRight : U Iᶜ = D 1 := by
    rw [hCompl]
    simp [U]
  have hGroupDis : Disjoint (U I) (U Iᶜ) := by
    rw [hLeft, hRight]
    exact hDis
  have hCounts := gershgorin_isolated_disk_count A I hGroupDis
  change rootCount (U I) = I.card ∧ rootCount (U Iᶜ) = 2 - I.card at hCounts
  have hCard : I.card = 1 := by decide
  rw [hLeft, hRight, hCard] at hCounts
  have hNotDominantRow : ‖A 0 0‖ ≤ r 0 := by
    rw [hRadii]
    change ‖(0 : ℂ)‖ ≤ 1
    norm_num
  have hNotDominant : ¬ ∀ i, r i < ‖A i i‖ :=
    fun h => (not_lt_of_ge hNotDominantRow) (h 0)
  have hDet : A.det = -1 := by
    rw [Matrix.det_fin_two]
    change (0 : ℂ) * 3 - 1 * 1 = -1
    norm_num
  have hDetNe : A.det ≠ 0 := by rw [hDet]; norm_num
  have hUnit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hDetNe)
  exact ⟨hRadii, hD0, hD1, hDis, hCounts.1, hCounts.2, hNotDominantRow, hNotDominant,
    hDet, hDetNe, hUnit, spectrum.zero_notMem ℂ hUnit⟩

end

end MathLibrary.LinearAlgebra
