import Mathlib.Analysis.Matrix.Normed

/-!
# Operator norms of matrices with two coordinate norms

The maximum-row-sum formula in example 2.9 is Mathlib's
`Matrix.linfty_opNorm_eq_opNorm` together with `Matrix.linfty_opNorm_def`.
Exercise 2.1 uses the same matrix action on coordinate spaces with the sum norm.
-/

open scoped BigOperators Matrix NNReal

namespace MathLibrary.FunctionalAnalysis

section ColumnSum

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [NontriviallyNormedField 𝕜]

private noncomputable def matrixL1Linear (A : Matrix m n 𝕜) :
    PiLp 1 (fun _ : n => 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : m => 𝕜) :=
  (WithLp.linearEquiv 1 𝕜 (m → 𝕜)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 1 𝕜 (n → 𝕜)).toLinearMap)

private theorem norm_matrixL1Linear_apply_le (A : Matrix m n 𝕜) (x : PiLp 1 (fun _ : n => 𝕜)) :
    ‖matrixL1Linear A x‖ ≤
      (↑((Finset.univ : Finset n).sup fun j => ∑ i : m, ‖A i j‖₊) : ℝ) * ‖x‖ := by
  let M : ℝ≥0 := (Finset.univ : Finset n).sup fun j => ∑ i : m, ‖A i j‖₊
  rw [PiLp.norm_eq_of_L1 (matrixL1Linear A x), PiLp.norm_eq_of_L1 x]
  change (∑ i : m, ‖∑ j : n, A i j * x j‖) ≤ (M : ℝ) * ∑ j : n, ‖x j‖
  calc
    _ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖x j‖ := by
      exact Finset.sum_le_sum fun i _ => by
        simpa only [norm_mul] using (norm_sum_le Finset.univ fun j : n => A i j * x j)
    _ = ∑ j : n, (∑ i : m, ‖A i j‖) * ‖x j‖ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ j : n, (M : ℝ) * ‖x j‖ := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h : (∑ i : m, ‖A i j‖₊) ≤ M :=
        Finset.le_sup (f := fun j => ∑ i : m, ‖A i j‖₊) hj
      simpa only [NNReal.coe_sum, coe_nnnorm] using (NNReal.coe_le_coe.mpr h)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Matrix-vector multiplication between the finite-dimensional spaces with the sum norm.

Math Workspace anchor: h-0eaf86956274f139
-/
noncomputable def matrixL1Map (A : Matrix m n 𝕜) :
    PiLp 1 (fun _ : n => 𝕜) →L[𝕜] PiLp 1 (fun _ : m => 𝕜) :=
  (matrixL1Linear A).mkContinuous _ (norm_matrixL1Linear_apply_le A)

theorem matrixL1Map_apply (A : Matrix m n 𝕜) (x : PiLp 1 (fun _ : n => 𝕜)) :
    matrixL1Map A x = WithLp.toLp 1 (A *ᵥ WithLp.ofLp x) :=
  rfl

/-- The existing matrix action sends a standard coordinate vector to its column.

Math Workspace anchor: h-0eaf86956274f139
-/
theorem matrixL1Map_apply_single [DecidableEq n] (A : Matrix m n 𝕜) (j : n) :
    matrixL1Map A (PiLp.single 1 j 1) = WithLp.toLp 1 (A.col j) := by
  rw [matrixL1Map_apply, PiLp.ofLp_single, Matrix.mulVec_single_one]

/-- The operator norm for the sum norms is the maximum absolute column sum.

Math Workspace anchor: h-0eaf86956274f139
-/
theorem norm_matrixL1Map (A : Matrix m n 𝕜) :
    ‖matrixL1Map A‖ = (↑((Finset.univ : Finset n).sup fun j => ∑ i : m, ‖A i j‖₊) : ℝ) := by
  classical
  apply le_antisymm
  · exact (matrixL1Map A).opNorm_le_bound (NNReal.coe_nonneg _) (norm_matrixL1Linear_apply_le A)
  · have h : (Finset.univ : Finset n).sup (fun j => ∑ i : m, ‖A i j‖₊) ≤ ‖matrixL1Map A‖₊ := by
      refine Finset.sup_le fun j _ => ?_
      have hcol : ‖matrixL1Map A (PiLp.single 1 j 1)‖ ≤ ‖matrixL1Map A‖ := by
        simpa only [PiLp.norm_single, norm_one, mul_one] using
          (matrixL1Map A).le_opNorm (PiLp.single 1 j 1)
      rw [matrixL1Map_apply_single, PiLp.norm_eq_of_L1] at hcol
      change (↑(∑ i : m, ‖A i j‖₊) : ℝ) ≤ ‖matrixL1Map A‖
      simpa only [NNReal.coe_sum, coe_nnnorm] using hcol
    exact NNReal.coe_le_coe.mpr h

/-- A column of maximal absolute sum provides a unit input attaining the operator norm.

Math Workspace anchor: h-0eaf86956274f139
-/
theorem matrixL1Map_norm_attained_at_single [DecidableEq n] [Nonempty n] (A : Matrix m n 𝕜) :
    ∃ j : n, ‖(PiLp.single 1 j 1 : PiLp 1 (fun _ : n => 𝕜))‖ = 1 ∧
      ‖matrixL1Map A (PiLp.single 1 j 1)‖ = ‖matrixL1Map A‖ := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : n => ∑ i : m, ‖A i j‖₊)
  refine ⟨j, by rw [PiLp.norm_single, norm_one], ?_⟩
  rw [norm_matrixL1Map, hj, NNReal.coe_sum, matrixL1Map_apply_single, PiLp.norm_eq_of_L1]
  rfl

end ColumnSum

/-- The matrix shared by example 2.9 and exercise 2.1.

Math Workspace anchor: h-f96859d6feb1f552
-/
def matrixA0 (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![1, -2; -3, 4]

private theorem finTwo_sup (f : Fin 2 → ℝ≥0) :
    (Finset.univ : Finset (Fin 2)).sup f = max (f 0) (f 1) := by
  rw [Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]

open scoped Matrix.Norms.Operator in
/-- The maximum-coordinate norm of the original matrix is seven, attained at `(-1, 1)`.

Math Workspace anchor: h-f96859d6feb1f552
-/
theorem matrixA0_sup_opNorm (𝕜 : Type*) [RCLike 𝕜] :
    ‖ContinuousLinearMap.mk (matrixA0 𝕜).mulVecLin‖ = 7 ∧
      ‖(![-1, 1] : Fin 2 → 𝕜)‖ = 1 ∧ (matrixA0 𝕜) *ᵥ ![-1, 1] = ![-3, 7] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.linfty_opNorm_eq_opNorm, Matrix.linfty_opNorm_def, finTwo_sup, NNReal.coe_max]
    norm_num [matrixA0, Fin.sum_univ_two, NNReal.coe_sum]
  · rw [Pi.norm_def, finTwo_sup, NNReal.coe_max]
    simp
  · funext i
    fin_cases i <;> norm_num [matrixA0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For the sum norm the same matrix has norm six, attained at the second basis vector.

Math Workspace anchor: h-0eaf86956274f139
-/
theorem matrixA0_l1_opNorm (𝕜 : Type*) [RCLike 𝕜] :
    ‖matrixL1Map (matrixA0 𝕜)‖ = 6 ∧
      ‖(PiLp.single 1 (1 : Fin 2) 1 : PiLp 1 (fun _ : Fin 2 => 𝕜))‖ = 1 ∧
      ‖matrixL1Map (matrixA0 𝕜) (PiLp.single 1 (1 : Fin 2) 1)‖ = 6 := by
  refine ⟨?_, by rw [PiLp.norm_single, norm_one], ?_⟩
  · rw [norm_matrixL1Map, finTwo_sup, NNReal.coe_max]
    norm_num [matrixA0, Fin.sum_univ_two, NNReal.coe_sum]
  · rw [matrixL1Map_apply_single, PiLp.norm_eq_of_L1]
    norm_num [matrixA0, Fin.sum_univ_two, Matrix.col]

end MathLibrary.FunctionalAnalysis
