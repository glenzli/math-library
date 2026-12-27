import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Gershgorin

namespace MathLibrary.LinearAlgebra

open scoped BigOperators Matrix Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def weight_diagonal (w : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (w i : ℂ)

private noncomputable def inverse_weight_diagonal (w : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (w i : ℂ)⁻¹

private noncomputable def weight_conjugate (w : ι → ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  inverse_weight_diagonal w * A * weight_diagonal w

/-- The infinity norm after dividing each coordinate by its weight. -/
noncomputable def weighted_sup_norm (w : ι → ℝ) (x : ι → ℂ) : ℝ :=
  ‖inverse_weight_diagonal w *ᵥ x‖

/-- The operator norm induced by the weighted infinity norm for positive weights.
The matrix norm on the conjugate is Mathlib's infinity operator norm. -/
noncomputable def weighted_operator_norm (w : ι → ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  ‖weight_conjugate w A‖

/-- The diagonal modulus minus the weighted off-diagonal row sum. -/
noncomputable def weighted_row_gap (A : Matrix ι ι ℂ) (w : ι → ℝ) (i : ι) : ℝ :=
  ‖A i i‖ - ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * (w j / w i)

/-- The least weighted row gap. -/
noncomputable def weighted_dominance_margin [Nonempty ι] (A : Matrix ι ι ℂ) (w : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (weighted_row_gap A w)

private theorem weight_mul_inverse {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    weight_diagonal w * inverse_weight_diagonal w = 1 := by
  rw [weight_diagonal, inverse_weight_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hw i)))

private theorem inverse_mul_weight {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    inverse_weight_diagonal w * weight_diagonal w = 1 := by
  rw [weight_diagonal, inverse_weight_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hw i)))

private theorem norm_weight_conjugate_entry {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (A : Matrix ι ι ℂ) (i j : ι) :
    ‖weight_conjugate w A i j‖ = ‖A i j‖ * (w j / w i) := by
  simp only [weight_conjugate, weight_diagonal, inverse_weight_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hw i), abs_of_pos (hw j), div_eq_mul_inv]
  ring

private theorem weight_conjugate_apply {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    weight_conjugate w A *ᵥ (inverse_weight_diagonal w *ᵥ x) =
      inverse_weight_diagonal w *ᵥ (A *ᵥ x) := by
  simp only [Matrix.mulVec_mulVec]
  rw [weight_conjugate, Matrix.mul_assoc (inverse_weight_diagonal w * A),
    weight_mul_inverse hw, Matrix.mul_one]

private theorem row_gap_mul_norm_le [Nonempty ι] (A : Matrix ι ι ℂ) (x : ι → ℂ)
    {δ : ℝ} (hδ : ∀ i, δ ≤ ‖A i i‖ - ∑ k ∈ Finset.univ.erase i, ‖A i k‖) :
    δ * ‖x‖ ≤ ‖A *ᵥ x‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖x k‖)
  have hi_norm : ‖x i‖ = ‖x‖ := by
    refine le_antisymm (norm_le_pi_norm x i) ((pi_norm_le_iff_of_nonempty x).mpr ?_)
    intro k
    exact hi ▸ Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_univ k)
  have hrow : A i i * x i = (A *ᵥ x) i - ∑ k ∈ Finset.univ.erase i, A i k * x k := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ i), Matrix.mulVec, dotProduct]
    ring
  have htriangle : ‖A i i‖ * ‖x‖ ≤
      ‖(A *ᵥ x) i‖ + ‖∑ k ∈ Finset.univ.erase i, A i k * x k‖ := by
    rw [← hi_norm, ← norm_mul, hrow]
    exact norm_sub_le _ _
  have hoff : ‖∑ k ∈ Finset.univ.erase i, A i k * x k‖ ≤
      (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖x‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x k) (norm_nonneg _)
  calc
    δ * ‖x‖ ≤ (‖A i i‖ - ∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (hδ i) (norm_nonneg _)
    _ ≤ ‖(A *ᵥ x) i‖ := by rw [sub_mul]; linarith
    _ ≤ ‖A *ᵥ x‖ := norm_le_pi_norm _ _

/-- Math Workspace anchor: h-8607695031a195ef. Under strict weighted row diagonal
dominance, the minimum gap gives a lower bound for every vector and an upper bound
for the induced infinity norm of the inverse. -/
theorem weighted_diagonal_dominance_inverse_bound [Nonempty ι] {A : Matrix ι ι ℂ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hdominant : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i) :
    let δ := weighted_dominance_margin A w
    0 < δ ∧
      (∀ x, δ * weighted_sup_norm w x ≤ weighted_sup_norm w (A *ᵥ x)) ∧
      IsUnit A ∧ weighted_operator_norm w A⁻¹ ≤ 1 / δ := by
  let δ := weighted_dominance_margin A w
  let B := weight_conjugate w A
  have hgap (i : ι) : ‖B i i‖ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖ =
      weighted_row_gap A w i := by
    simp only [B, norm_weight_conjugate_entry hw, div_self (ne_of_gt (hw i)),
      mul_one, weighted_row_gap]
  have hpos (i : ι) : 0 < weighted_row_gap A w i := by
    refine sub_pos.mpr ?_
    calc
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * (w j / w i)) =
          (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) / w i := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
      _ < ‖A i i‖ := (div_lt_iff₀ (hw i)).mpr (hdominant i)
  have δ_pos : 0 < δ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hpos i
  have lower_bound (x : ι → ℂ) : δ * ‖x‖ ≤ ‖B *ᵥ x‖ := by
    refine row_gap_mul_norm_le B x fun i ↦ ?_
    rw [hgap i]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hB_det : B.det ≠ 0 :=
    det_ne_zero_of_sum_row_lt_diag fun i ↦ sub_pos.mp ((hgap i).symm ▸ hpos i)
  have hA_det : IsUnit A.det := isUnit_iff_ne_zero.mpr fun hzero ↦
    hB_det (by simp [B, weight_conjugate, Matrix.det_mul, hzero])
  have hB_inverse : B * weight_conjugate w A⁻¹ = 1 := by
    calc
      B * weight_conjugate w A⁻¹ =
          inverse_weight_diagonal w * A * (weight_diagonal w * inverse_weight_diagonal w) *
            A⁻¹ * weight_diagonal w := by
        simp only [B, weight_conjugate, Matrix.mul_assoc]
      _ = inverse_weight_diagonal w * (A * A⁻¹) * weight_diagonal w := by
        simp only [weight_mul_inverse hw, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one, inverse_mul_weight hw]
  refine ⟨δ_pos, ?_, (Matrix.isUnit_iff_isUnit_det A).mpr hA_det, ?_⟩
  · intro x
    simpa only [B, weighted_sup_norm, weight_conjugate_apply hw] using
      lower_bound (inverse_weight_diagonal w *ᵥ x)
  · rw [weighted_operator_norm, Matrix.linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr δ_pos.le) fun y ↦ ?_
    change ‖weight_conjugate w A⁻¹ *ᵥ y‖ ≤ 1 / δ * ‖y‖
    have hy := lower_bound (weight_conjugate w A⁻¹ *ᵥ y)
    rw [Matrix.mulVec_mulVec, hB_inverse, Matrix.one_mulVec] at hy
    calc
      ‖weight_conjugate w A⁻¹ *ᵥ y‖ ≤ ‖y‖ / δ :=
        (le_div_iff₀ δ_pos).mpr (by simpa only [mul_comm] using hy)
      _ = 1 / δ * ‖y‖ := by ring

end MathLibrary.LinearAlgebra
