import MathLibrary.LinearAlgebra.GeneralizedDiagonalDominance

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The comparison matrix keeps the moduli on the diagonal and negates them off it. -/
noncomputable def entrywise_comparison_matrix (A : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then ‖A i i‖ else -‖A i j‖

private theorem comparison_mulVec_row (A : Matrix ι ι ℂ) (x : ι → ℝ) (i : ι) :
    (entrywise_comparison_matrix A *ᵥ x) i =
      ‖A i i‖ * x i - ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j := by
  have hOff : (∑ j ∈ Finset.univ.erase i, entrywise_comparison_matrix A i j * x j) =
      -(∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [entrywise_comparison_matrix, hne, neg_mul]
  change (∑ j, entrywise_comparison_matrix A i j * x j) = _
  rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ i), hOff]
  simp only [entrywise_comparison_matrix, Matrix.of_apply]
  abel

private theorem comparison_maximum_principle [Nonempty ι] {A : Matrix ι ι ℂ} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i)
    (hDominant : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ (entrywise_comparison_matrix A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  intro k
  by_contra h
  have hk : x k < 0 := lt_of_not_ge h
  let r (j : ι) := x j / w j
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  have hMin (j : ι) : r i ≤ r j := hi ▸ Finset.inf'_le r (Finset.mem_univ j)
  have hNeg : r i < 0 := (hMin k).trans_lt (div_neg_of_neg_of_pos hk (hw k))
  have hScale (j : ι) : r i * w j ≤ x j := (le_div_iff₀ (hw j)).mp (hMin j)
  have hiEq : x i = r i * w i := (div_mul_cancel₀ (x i) (ne_of_gt (hw i))).symm
  have hOff : r i * (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) ≤
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      r i * (‖A i j‖ * w j) = ‖A i j‖ * (r i * w j) := by ring
      _ ≤ ‖A i j‖ * x j := mul_le_mul_of_nonneg_left (hScale j) (norm_nonneg _)
  have hHead : ‖A i i‖ * x i = r i * (‖A i i‖ * w i) := by rw [hiEq]; ring
  have hContradiction : (entrywise_comparison_matrix A *ᵥ x) i < 0 := by
    calc
      (entrywise_comparison_matrix A *ᵥ x) i ≤
          r i * (‖A i i‖ * w i - ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) := by
        rw [comparison_mulVec_row, hHead, mul_sub]
        exact sub_le_sub_left hOff _
      _ < 0 := mul_neg_of_neg_of_pos hNeg (sub_pos.mpr (hDominant i))
  exact (not_lt_of_ge (hx i)) hContradiction

private theorem abs_row_comparison (A : Matrix ι ι ℂ) (x : ι → ℂ) (i : ι) :
    (entrywise_comparison_matrix A *ᵥ (fun j => ‖x j‖)) i ≤ ‖(A *ᵥ x) i‖ := by
  have hSplit : A i i * x i = (A *ᵥ x) i - ∑ j ∈ Finset.univ.erase i, A i j * x j := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ i), Matrix.mulVec, dotProduct]
    ring
  have hOff : ‖∑ j ∈ Finset.univ.erase i, A i j * x j‖ ≤
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ := by
    simpa only [norm_mul] using norm_sum_le (Finset.univ.erase i) (fun j => A i j * x j)
  rw [comparison_mulVec_row, sub_le_iff_le_add]
  calc
    ‖A i i‖ * ‖x i‖ = ‖(A *ᵥ x) i - ∑ j ∈ Finset.univ.erase i, A i j * x j‖ := by
      rw [← norm_mul, hSplit]
    _ ≤ ‖(A *ᵥ x) i‖ + ‖∑ j ∈ Finset.univ.erase i, A i j * x j‖ := norm_sub_le _ _
    _ ≤ ‖(A *ᵥ x) i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ := add_le_add le_rfl hOff

/-- Strict diagonal dominance with positive weights guarantees an invertible comparison
matrix with entrywise nonnegative inverse. Its actual inverse bounds both every vector
and every coordinate of the inverse of the original complex matrix.
Math Workspace anchor: h-bbfd52757c314e60 -/
theorem comparison_matrix_inverse_bounds [Nonempty ι] (A : Matrix ι ι ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i)
    (hDominant : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i) :
    let C := entrywise_comparison_matrix A
    IsUnit A ∧ IsUnit C ∧ (∀ i j, 0 ≤ C⁻¹ i j) ∧
      (∀ x : ι → ℂ, ∀ i, ‖x i‖ ≤ (C⁻¹ *ᵥ (fun j => ‖(A *ᵥ x) j‖)) i) ∧
      (∀ i j, ‖A⁻¹ i j‖ ≤ C⁻¹ i j) := by
  intro C
  have hA : IsUnit A := (weighted_diagonal_dominance_inverse_bound hw hDominant).2.2.1
  have hMax (x : ι → ℝ) (hx : ∀ i, 0 ≤ (C *ᵥ x) i) : ∀ i, 0 ≤ x i :=
    comparison_maximum_principle hw hDominant x hx
  have hKer (x : ι → ℝ) (hx : C *ᵥ x = 0) : x = 0 := by
    have hp := hMax x (by rw [hx]; exact fun _ => le_rfl)
    have hn := hMax (-x) (by rw [Matrix.mulVec_neg, hx, neg_zero]; exact fun _ => le_rfl)
    funext i
    exact le_antisymm (neg_nonneg.mp (hn i)) (hp i)
  have hC : IsUnit C := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y h
    apply sub_eq_zero.mp
    exact hKer (x - y) (by rw [Matrix.mulVec_sub, h, sub_self]))
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hNonnegative (i j : ι) : 0 ≤ C⁻¹ i j := by
    let e : ι → ℝ := Pi.single j 1
    let x := C⁻¹ *ᵥ e
    have hCe : C *ᵥ x = e := by
      change C *ᵥ (C⁻¹ *ᵥ e) = e
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mulVec]
    have he (k : ι) : 0 ≤ e k := by by_cases hkj : k = j <;> simp [e, hkj]
    have hi := hMax x (by simpa only [hCe] using he) i
    simpa only [x, e, Matrix.mulVec_single_one] using hi
  have hVector (x : ι → ℂ) (i : ι) : ‖x i‖ ≤ (C⁻¹ *ᵥ (fun j => ‖(A *ᵥ x) j‖)) i := by
    have hMultiply : (C⁻¹ *ᵥ (C *ᵥ (fun j => ‖x j‖))) i ≤ (C⁻¹ *ᵥ (fun j => ‖(A *ᵥ x) j‖)) i := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (abs_row_comparison A x j) (hNonnegative i j)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hCdet, Matrix.one_mulVec] at hMultiply
  refine ⟨hA, hC, hNonnegative, hVector, ?_⟩
  intro i j
  let e : ι → ℂ := Pi.single j 1
  let x := A⁻¹ *ᵥ e
  have hAe : A *ᵥ x = e := by
    change A *ᵥ (A⁻¹ *ᵥ e) = e
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.one_mulVec]
  have hAbs : (fun k => ‖e k‖) = Pi.single j (1 : ℝ) := by
    funext k
    by_cases hkj : k = j <;> simp [e, Pi.single_apply, hkj]
  have hx := hVector x i
  rw [hAe, hAbs, Matrix.mulVec_single_one] at hx
  simpa only [x, e, Matrix.mulVec_single_one] using hx

end MathLibrary.LinearAlgebra
