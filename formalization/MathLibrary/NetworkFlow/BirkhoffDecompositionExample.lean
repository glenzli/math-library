import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.FinCases

open Matrix

namespace MathLibrary.NetworkFlow.BirkhoffExample

/-- The actual numerical matrix in exercise 6.5.

Math Workspace anchor: h-5ea27b4cf2b70f3a -/
noncomputable def sample : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 6 : ℝ) • !![3, 2, 1; 1, 3, 2; 2, 1, 3]

/-- The cycle sending the first row to the second column, then the third, then the first.

Math Workspace anchor: h-5ea27b4cf2b70f3a -/
def rotation : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- The identity and the two rotations in the order given in the paired answer.

Math Workspace anchor: h-5ea27b4cf2b70f3a -/
def samplePermutations : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl (Fin 3), rotation, rotation.symm]

/-- Weights for the three permutation matrices in the paired answer.

Math Workspace anchor: h-5ea27b4cf2b70f3a -/
noncomputable def sampleWeights : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

private theorem perm_entry (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [eq_comm]

/-- Math Workspace anchor: h-5ea27b4cf2b70f3a -/
theorem sample_entry_positive (i j : Fin 3) : 0 < sample i j := by
  fin_cases i <;> fin_cases j <;> norm_num [sample, Matrix.smul_apply]

/-- The sample has nonnegative entries and every row and column sums to one.

Math Workspace anchor: h-5ea27b4cf2b70f3a -/
theorem sample_doublyStochastic : sample ∈ doublyStochastic ℝ (Fin 3) := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (sample_entry_positive i j).le, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [sample, Fin.sum_univ_succ, Matrix.smul_apply]
  · intro j
    fin_cases j <;> norm_num [sample, Fin.sum_univ_succ, Matrix.smul_apply]

/-- The three distinct permutations give the stated convex combination.

Math Workspace anchor: h-5ea27b4cf2b70f3a -/
theorem sample_decomposition :
    Function.Injective samplePermutations ∧ (∀ i, 0 < sampleWeights i) ∧
      (∑ i, sampleWeights i) = 1 ∧
      sample = ∑ i, sampleWeights i • (samplePermutations i).permMatrix ℝ := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [sampleWeights]
  · norm_num [sampleWeights, Fin.sum_univ_succ]
  · ext i j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, perm_entry, sample]
    fin_cases i <;> fin_cases j <;>
      norm_num [samplePermutations, sampleWeights, rotation, cons_val_two, vecHead, vecTail, Fin.ext_iff]

/-- Even arbitrary real coefficients on two permutation matrices cannot give this sample.

Math Workspace anchor: h-5ea27b4cf2b70f3a -/
theorem sample_no_two_permutations (σ τ : Equiv.Perm (Fin 3)) (a b : ℝ) :
    sample ≠ a • σ.permMatrix ℝ + b • τ.permMatrix ℝ := by
  let used : Finset (Fin 3) := {σ 0, τ 0}
  have hsize : used.card < (Finset.univ : Finset (Fin 3)).card := by
    have h : used.card ≤ 2 := Finset.card_le_two
    simpa using lt_of_le_of_lt h (by decide : 2 < 3)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  have hσ : σ 0 ≠ j := fun h => hj (by simp [used, h])
  have hτ : τ 0 ≠ j := fun h => hj (by simp [used, h])
  intro h
  have hz := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 0 j) h
  change sample 0 j = (a • σ.permMatrix ℝ + b • τ.permMatrix ℝ) 0 j at hz
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, perm_entry, hσ, hτ, if_false,
    mul_zero, add_zero] at hz
  exact (sample_entry_positive 0 j).ne' hz

end MathLibrary.NetworkFlow.BirkhoffExample
