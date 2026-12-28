import MathLibrary.LinearAlgebra.BrauerOvalRootCount

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Polynomial Set
open scoped BigOperators

noncomputable section

private def exerciseMatrix : Matrix (Fin 3) (Fin 3) ℂ := !![1, 4, 7; 0, 2, 0; 0, 0, 3]

private def exerciseRowRadius (i : Fin 3) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖exerciseMatrix i k‖

private def exerciseOval (i j : Fin 3) : Set ℂ :=
  {z | ‖z - exerciseMatrix i i‖ * ‖z - exerciseMatrix j j‖ ≤
    exerciseRowRadius i * exerciseRowRadius j}

private theorem exerciseRowRadius_eq (i : Fin 3) : exerciseRowRadius i = ![(11 : ℝ), 0, 0] i := by
  fin_cases i
  · change (∑ k ∈ Finset.univ.erase (0 : Fin 3), ‖exerciseMatrix 0 k‖) = 11
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
    rw [show exerciseMatrix 0 1 = 4 by rfl, show exerciseMatrix 0 2 = 7 by rfl]
    norm_num
  · change (∑ k ∈ Finset.univ.erase (1 : Fin 3), ‖exerciseMatrix 1 k‖) = 0
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide)]
    rw [show exerciseMatrix 1 0 = 0 by rfl, show exerciseMatrix 1 2 = 0 by rfl]
    norm_num
  · change (∑ k ∈ Finset.univ.erase (2 : Fin 3), ‖exerciseMatrix 2 k‖) = 0
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
    rw [show exerciseMatrix 2 0 = 0 by rfl, show exerciseMatrix 2 1 = 0 by rfl]
    norm_num

private theorem exerciseOval_eq (i j : Fin 3) (hij : i < j) :
    exerciseOval i j = {exerciseMatrix i i, exerciseMatrix j j} := by
  have hzero : exerciseRowRadius i * exerciseRowRadius j = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [exerciseRowRadius_eq] at *
  ext z
  change _ ≤ exerciseRowRadius i * exerciseRowRadius j ↔ _
  rw [hzero, ← norm_mul, norm_le_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp

private theorem exerciseUnion_eq : brauer_cassini_union exerciseMatrix = {1, 2, 3} := by
  ext z
  change (∃ i j : Fin 3, i < j ∧ z ∈ exerciseOval i j) ↔ _
  constructor
  · rintro ⟨i, j, hij, hz⟩
    rw [exerciseOval_eq i j hij] at hz
    fin_cases i <;> fin_cases j <;> norm_num [exerciseMatrix] at * <;> tauto
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by simp [exerciseOval_eq _ _ (by decide : (0 : Fin 3) < 1), exerciseMatrix]⟩
    · exact ⟨0, 1, by decide, by simp [exerciseOval_eq _ _ (by decide : (0 : Fin 3) < 1), exerciseMatrix]⟩
    · exact ⟨0, 2, by decide, by simp [exerciseOval_eq _ _ (by decide : (0 : Fin 3) < 2), exerciseMatrix]⟩

private theorem exerciseDiagonal_injective :
    Function.Injective (fun i : Fin 3 => exerciseMatrix i i) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [exerciseMatrix] at *

private theorem exerciseDiagonal_mem (i : Fin 3) : exerciseMatrix i i ∈ ({1, 2, 3} : Set ℂ) := by
  fin_cases i <;> simp [exerciseMatrix]

private theorem exerciseRoot_count_at_diagonal (k : Fin 3) :
    exerciseMatrix.charpoly.roots.count (exerciseMatrix k k) = 1 := by
  let z := exerciseMatrix k k
  let K := brauer_cassini_union exerciseMatrix
  have hz : z ∈ K := by
    change z ∈ brauer_cassini_union exerciseMatrix
    rw [exerciseUnion_eq]
    exact exerciseDiagonal_mem k
  have hFinite : K.Finite := by
    change (brauer_cassini_union exerciseMatrix).Finite
    rw [exerciseUnion_eq]
    exact (Set.finite_singleton (3 : ℂ)).insert 2 |>.insert 1
  have hDis : Disjoint ({z} : Set ℂ) (K \ {z}) := by
    apply Set.disjoint_left.mpr
    intro a ha h
    exact h.2 ha
  have hUnion : K = {z} ∪ (K \ {z}) := by
    ext a
    by_cases h : a = z
    · subst a
      simp [hz]
    · simp [h]
  have hFiltered : @Finset.filter (Fin 3) (fun i => exerciseMatrix i i ∈ ({z} : Set ℂ))
      (fun _ => Classical.propDecidable _) Finset.univ = {k} := by
    ext i
    simp [z, exerciseDiagonal_injective.eq_iff]
  have h := brauer_cassini_root_count (n := 3) (by decide) exerciseMatrix
    isCompact_singleton (hFinite.subset Set.diff_subset).isCompact hDis hUnion
  rw [hFiltered, Finset.card_singleton] at h
  rw [Multiset.count_eq_card_filter_eq]
  simpa only [Set.mem_singleton_iff, eq_comm] using h

private theorem exerciseRoots_subset {z : ℂ} (hz : z ∈ exerciseMatrix.charpoly.roots) :
    z ∈ ({1, 2, 3} : Set ℂ) := by
  have hRoot := (Polynomial.mem_roots exerciseMatrix.charpoly_monic.ne_zero).mp hz
  have hEigen : Module.End.HasEigenvalue exerciseMatrix.toLin' z := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    rw [Matrix.spectrum_toLin']
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hRoot
  rw [← exerciseUnion_eq]
  exact brauer_spectral_inclusion (by decide) hEigen

private theorem exerciseRoot_multiplicity (z : ℂ) :
    exerciseMatrix.charpoly.roots.count z = if z ∈ ({1, 2, 3} : Set ℂ) then 1 else 0 := by
  by_cases hz : z ∈ ({1, 2, 3} : Set ℂ)
  · rw [if_pos hz]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact exerciseRoot_count_at_diagonal 0
    · exact exerciseRoot_count_at_diagonal 1
    · exact exerciseRoot_count_at_diagonal 2
  · rw [if_neg hz]
    exact Multiset.count_eq_zero_of_notMem fun h => hz (exerciseRoots_subset h)

private theorem exerciseRoots_in_oval (i j : Fin 3) (hij : i < j) :
    (exerciseMatrix.charpoly.roots.filter fun z => z ∈ exerciseOval i j) =
      ({exerciseMatrix i i, exerciseMatrix j j} : Multiset ℂ) := by
  rw [exerciseOval_eq i j hij]
  let a := exerciseMatrix i i
  let b := exerciseMatrix j j
  have ha : a ∈ ({1, 2, 3} : Set ℂ) := exerciseDiagonal_mem i
  have hb : b ∈ ({1, 2, 3} : Set ℂ) := exerciseDiagonal_mem j
  have hab : a ≠ b := fun h => (ne_of_lt hij) (exerciseDiagonal_injective h)
  change (@Multiset.filter ℂ (fun z => z ∈ ({a, b} : Set ℂ))
    (fun _ => Classical.propDecidable _) exerciseMatrix.charpoly.roots) = ({a, b} : Multiset ℂ)
  apply Multiset.ext'
  intro z
  have hFilter := @Multiset.count_filter ℂ _ (fun w => w ∈ ({a, b} : Set ℂ))
    (fun _ => Classical.propDecidable _) z exerciseMatrix.charpoly.roots
  rw [hFilter, exerciseRoot_multiplicity, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  by_cases hza : z = a
  · subst z
    have hMember : a ∈ ({a, b} : Set ℂ) := by simp
    simp only [if_pos hMember, if_pos ha, if_neg hab, if_true, zero_add]
  · by_cases hzb : z = b
    · subst z
      have hMember : b ∈ ({a, b} : Set ℂ) := by simp
      simp only [if_pos hMember, if_pos hb, if_true, if_neg hza, add_zero]
    · have hNotMember : z ∉ ({a, b} : Set ℂ) := by simp [hza, hzb]
      simp only [if_neg hNotMember, if_neg hza, if_neg hzb, zero_add]

/-- Math Workspace anchor: h-14c261c661e4c55c
The actual Cassini ovals, their union, and every root multiplicity of the example. -/
theorem brauer_isolated_ovals_exercise :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 4, 7; 0, 2, 0; 0, 0, 3]
    let radius (i : Fin 3) := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let oval (i j : Fin 3) : Set ℂ :=
      {z | ‖z - A i i‖ * ‖z - A j j‖ ≤ radius i * radius j}
    (∀ i, radius i = ![(11 : ℝ), 0, 0] i) ∧
    oval 0 1 = {1, 2} ∧ oval 0 2 = {1, 3} ∧ oval 1 2 = {2, 3} ∧
    brauer_cassini_union A = {1, 2, 3} ∧
    (∀ z, A.charpoly.roots.count z = if z ∈ ({1, 2, 3} : Set ℂ) then 1 else 0) ∧
    (∀ i j : Fin 3, i < j → (A.charpoly.roots.filter fun z => z ∈ oval i j) =
      ({A i i, A j j} : Multiset ℂ)) := by
  intro A radius oval
  refine ⟨exerciseRowRadius_eq, ?_, ?_, ?_, exerciseUnion_eq, exerciseRoot_multiplicity,
    exerciseRoots_in_oval⟩
  · change exerciseOval 0 1 = {1, 2}
    simpa [exerciseMatrix] using exerciseOval_eq 0 1 (by decide)
  · change exerciseOval 0 2 = {1, 3}
    simpa [exerciseMatrix] using exerciseOval_eq 0 2 (by decide)
  · change exerciseOval 1 2 = {2, 3}
    simpa [exerciseMatrix] using exerciseOval_eq 1 2 (by decide)

end

end MathLibrary.LinearAlgebra
