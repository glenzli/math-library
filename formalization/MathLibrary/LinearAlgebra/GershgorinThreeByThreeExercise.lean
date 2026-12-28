import MathLibrary.LinearAlgebra.GershgorinIsolatedDiskCount

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Metric Set
open scoped BigOperators

noncomputable section

private def threeByThreeMatrix : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 1; 0, 1, 10]

private def threeByThreeRadius (i : Fin 3) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖threeByThreeMatrix i k‖

private theorem threeByThreeRadius_eq (i : Fin 3) :
    threeByThreeRadius i = ![(1 : ℝ), 2, 1] i := by
  fin_cases i
  · change (∑ k ∈ Finset.univ.erase (0 : Fin 3), ‖threeByThreeMatrix 0 k‖) = 1
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
    change ‖(1 : ℂ)‖ + ‖(0 : ℂ)‖ = 1
    norm_num
  · change (∑ k ∈ Finset.univ.erase (1 : Fin 3), ‖threeByThreeMatrix 1 k‖) = 2
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide)]
    change ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ = 2
    norm_num
  · change (∑ k ∈ Finset.univ.erase (2 : Fin 3), ‖threeByThreeMatrix 2 k‖) = 1
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
    change ‖(0 : ℂ)‖ + ‖(1 : ℂ)‖ = 1
    norm_num

/-- Math Workspace anchor: h-db34491b55b9a2ea
The three row disks and the two algebraic root counts for the Gershgorin example. -/
theorem gershgorin_three_by_three_exercise :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 1; 0, 1, 10]
    let r (i : Fin 3) : ℝ := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let D (i : Fin 3) := closedBall (A i i) (r i)
    let I : Finset (Fin 3) := {0, 1}
    let U (J : Finset (Fin 3)) := ⋃ i ∈ J, D i
    let rootCount (s : Set ℂ) := (A.charpoly.roots.filter fun z => z ∈ s).card
    (∀ i, r i = ![(1 : ℝ), 2, 1] i) ∧
    D 0 = closedBall (0 : ℂ) 1 ∧ D 1 = closedBall (0 : ℂ) 2 ∧
    D 2 = closedBall (10 : ℂ) 1 ∧ Iᶜ = {2} ∧
    U I = closedBall (0 : ℂ) 2 ∧ U Iᶜ = closedBall (10 : ℂ) 1 ∧
    Disjoint (U I) (U Iᶜ) ∧ rootCount (U I) = 2 ∧ rootCount (U Iᶜ) = 1 ∧
    ¬ Disjoint (U {0}) (U ({0} : Finset (Fin 3))ᶜ) := by
  intro A r D I U rootCount
  have hRadii (i : Fin 3) : r i = ![(1 : ℝ), 2, 1] i := threeByThreeRadius_eq i
  have hD0 : D 0 = closedBall (0 : ℂ) 1 := by
    change closedBall (0 : ℂ) (r 0) = _
    rw [hRadii 0]
    rfl
  have hD1 : D 1 = closedBall (0 : ℂ) 2 := by
    change closedBall (0 : ℂ) (r 1) = _
    rw [hRadii 1]
    rfl
  have hD2 : D 2 = closedBall (10 : ℂ) 1 := by
    change closedBall (10 : ℂ) (r 2) = _
    rw [hRadii 2]
    rfl
  have hCompl : Iᶜ = {2} := by decide
  have hLeft : U I = closedBall (0 : ℂ) 2 := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hz
      have hIndex : i = 0 ∨ i = 1 := by simpa [I] using hi
      rcases hIndex with rfl | rfl
      · rw [hD0] at hzi
        exact Metric.closedBall_subset_closedBall (by norm_num) hzi
      · rwa [hD1] at hzi
    · intro hz
      refine Set.mem_iUnion₂.mpr ⟨1, by simp [I], ?_⟩
      rwa [hD1]
  have hRight : U Iᶜ = closedBall (10 : ℂ) 1 := by
    rw [hCompl]
    simp [U, hD2]
  have hDis : Disjoint (U I) (U Iᶜ) := by
    rw [hLeft, hRight]
    apply closedBall_disjoint_closedBall
    norm_num [dist_eq_norm]
  have hCount := gershgorin_isolated_disk_count A I hDis
  change rootCount (U I) = I.card ∧ rootCount (U Iᶜ) = 3 - I.card at hCount
  have hCard : I.card = 2 := by decide
  rw [hCard] at hCount
  have hOverlap : ¬ Disjoint (U {0}) (U ({0} : Finset (Fin 3))ᶜ) := by
    intro h
    have h0 : (0 : ℂ) ∈ U {0} := by
      refine Set.mem_iUnion₂.mpr ⟨0, by simp, ?_⟩
      rw [hD0]
      exact mem_closedBall_self (by norm_num)
    have h1 : (0 : ℂ) ∈ U ({0} : Finset (Fin 3))ᶜ := by
      refine Set.mem_iUnion₂.mpr ⟨1, by decide, ?_⟩
      rw [hD1]
      exact mem_closedBall_self (by norm_num)
    exact Set.disjoint_left.mp h h0 h1
  exact ⟨hRadii, hD0, hD1, hD2, hCompl, hLeft, hRight, hDis, hCount.1, hCount.2, hOverlap⟩

end

end MathLibrary.LinearAlgebra
