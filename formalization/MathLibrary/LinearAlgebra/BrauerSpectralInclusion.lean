import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix

namespace MathLibrary.LinearAlgebra

open scoped BigOperators

private theorem eigenvector_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {μ : ℂ} {v : ι → ℂ}
    (hv : Matrix.toLin' A v = μ • v) (i : ι) {upper : ℝ}
    (hupper : ∀ k ≠ i, ‖v k‖ ≤ upper) :
    ‖μ - A i i‖ * ‖v i‖ ≤ (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * upper := by
  have hrow : (∑ k, A i k * v k) = μ * v i := by
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      using congrFun hv i
  have hdiag : (μ - A i i) * v i = ∑ k ∈ Finset.univ.erase i, A i k * v k := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hrow, sub_mul]
  rw [← norm_mul, hdiag, Finset.sum_mul]
  calc
    ‖∑ k ∈ Finset.univ.erase i, A i k * v k‖ ≤
        ∑ k ∈ Finset.univ.erase i, ‖A i k * v k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * upper := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hupper k (Finset.mem_erase.mp hk).1) (norm_nonneg _)

/-- Math Workspace anchor: h-9da0170a19a641c8. Brauer's inclusion of each eigenvalue
  in a Cassini oval determined by two distinct rows. -/
theorem brauer_spectral_inclusion {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i j : Fin n, i < j ∧
      ‖μ - A i i‖ * ‖μ - A j j‖ ≤
        (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨v, hv, hv_ne⟩ := hμ.exists_hasEigenvector
  have heq := Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin n ↦ ‖v k‖)
  have hmax : ∀ k : Fin n, ‖v k‖ ≤ ‖v i‖ := by
    intro k
    exact hi ▸ Finset.le_sup' (fun l ↦ ‖v l‖) (Finset.mem_univ k)
  have hi_ne : v i ≠ 0 := by
    intro hzero
    apply hv_ne
    funext k
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [hzero, norm_zero] using hmax k) (norm_nonneg _)
  have remaining : (Finset.univ.erase i).Nonempty := by
    obtain ⟨k, hk⟩ := exists_ne i
    exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup' remaining (fun k ↦ ‖v k‖)
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hsecond : ∀ k ≠ i, ‖v k‖ ≤ ‖v j‖ := by
    intro k hk
    exact hjmax ▸ Finset.le_sup' (fun l ↦ ‖v l‖) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  let radius (k : Fin n) : ℝ := ∑ l ∈ Finset.univ.erase k, ‖A k l‖
  have radius_nonneg (k : Fin n) : 0 ≤ radius k :=
    Finset.sum_nonneg fun l _ ↦ norm_nonneg (A k l)
  have first_bound : ‖μ - A i i‖ * ‖v i‖ ≤ radius i * ‖v j‖ :=
    eigenvector_row_bound heq i hsecond
  have second_bound : ‖μ - A j j‖ * ‖v j‖ ≤ radius j * ‖v i‖ :=
    eigenvector_row_bound heq j (fun k _ ↦ hmax k)
  have hi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hi_ne
  have bound : ‖μ - A i i‖ * ‖μ - A j j‖ ≤ radius i * radius j := by
    by_cases hjzero : v j = 0
    · have hzero : ‖μ - A i i‖ * ‖v i‖ ≤ 0 * ‖v i‖ := by
        simpa only [hjzero, norm_zero, mul_zero, zero_mul] using first_bound
      have hnorm : ‖μ - A i i‖ = 0 :=
        le_antisymm (le_of_mul_le_mul_right hzero hi_pos) (norm_nonneg _)
      have hdiag : μ = A i i := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
      rw [hdiag, sub_self, norm_zero, zero_mul]
      exact mul_nonneg (radius_nonneg i) (radius_nonneg j)
    · have hj_pos := norm_pos_iff.mpr hjzero
      apply le_of_mul_le_mul_right _ (mul_pos hi_pos hj_pos)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul first_bound second_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (radius_nonneg i) (norm_nonneg _))
  change ∃ i j : Fin n, i < j ∧ ‖μ - A i i‖ * ‖μ - A j j‖ ≤ radius i * radius j
  rcases lt_or_gt_of_ne (Ne.symm hji) with hij | hji'
  · exact ⟨i, j, hij, bound⟩
  · exact ⟨j, i, hji', by simpa only [mul_comm] using bound⟩

end MathLibrary.LinearAlgebra
