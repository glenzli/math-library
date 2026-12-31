import MathLibrary.MathematicalControl.LuenbergerObserverError
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The observer feedback separation principle

The actual joint generator in state and estimate coordinates is similar to the
block upper triangular generator in state and error coordinates.
-/

namespace MathLibrary.MathematicalControl

open Matrix NormedSpace Polynomial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ)

/-- The joint plant and observer generator when the feedback is applied to the estimate.
Math Workspace anchor: h-4db79be43acc7e88. -/
def observerFeedbackJointMatrix : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A (-(B * K)) (L * C) (A - B * K - L * C)

/-- The same joint generator in coordinates consisting of the state and observer error.
Math Workspace anchor: h-4db79be43acc7e88. -/
def observerFeedbackErrorMatrix : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (A - B * K) (B * K) 0 (A - L * C)

/-- The transformation from state and estimate to state and error coordinates.
Math Workspace anchor: h-4db79be43acc7e88. -/
def observerFeedbackCoordinates (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 1 (-1)

/-- Applying the change of coordinates replaces the estimate by the actual state minus the estimate.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_coordinates_apply (x estimate : Fin n → ℝ) :
    observerFeedbackCoordinates n *ᵥ Sum.elim x estimate = Sum.elim x (x - estimate) := by
  simp [observerFeedbackCoordinates, Matrix.fromBlocks_mulVec, sub_eq_add_neg, Function.comp_def,
    Matrix.neg_mulVec]

/-- Applying the state and error change twice recovers the original coordinates.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_coordinates_square :
    observerFeedbackCoordinates n * observerFeedbackCoordinates n = 1 := by
  rw [observerFeedbackCoordinates, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- In the original coordinates the blocks act by the actual plant and Luenberger observer equations.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_joint_rhs (x estimate : Fin n → ℝ) :
    observerFeedbackJointMatrix A B C K L *ᵥ Sum.elim x estimate =
      Sum.elim (A *ᵥ x + B *ᵥ (-(K *ᵥ estimate)))
        (luenbergerObserverRhs A B C L estimate (-(K *ᵥ estimate)) (C *ᵥ x)) := by
  rw [observerFeedbackJointMatrix, Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i | i
  · simp [Function.comp_def, Matrix.neg_mulVec, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
  · simp [Function.comp_def, luenbergerObserverRhs, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
    abel

/-- The shared feedback input cancels from the error and leaves the stated block state equation.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_split_rhs (x estimate : Fin n → ℝ) :
    A *ᵥ x + B *ᵥ (-(K *ᵥ estimate)) = (A - B * K) *ᵥ x + (B * K) *ᵥ (x - estimate) ∧
    (A *ᵥ x + B *ᵥ (-(K *ᵥ estimate))) -
      luenbergerObserverRhs A B C L estimate (-(K *ᵥ estimate)) (C *ᵥ x) =
      (A - L * C) *ᵥ (x - estimate) := by
  refine ⟨?_, luenbergerObserver_error_rhs A B C L x estimate (-(K *ᵥ estimate))⟩
  simp only [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
  abel

/-- Conjugating the joint generator gives the upper triangular block matrix.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_similarity :
    observerFeedbackCoordinates n * observerFeedbackJointMatrix A B C K L * observerFeedbackCoordinates n =
      observerFeedbackErrorMatrix A B C K L := by
  simp [observerFeedbackCoordinates, observerFeedbackJointMatrix, observerFeedbackErrorMatrix,
    Matrix.fromBlocks_multiply]
  abel_nf
  simp

/-- The original joint matrix in consecutive state and estimate coordinates.
Math Workspace anchor: h-4db79be43acc7e88. -/
def observerFeedbackGenerator : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (observerFeedbackJointMatrix A B C K L)

/-- The full characteristic polynomial factors, preserving the algebraic multiplicities of both blocks.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_charpoly :
    (observerFeedbackGenerator A B C K L).charpoly = (A - B * K).charpoly * (A - L * C).charpoly := by
  rw [observerFeedbackGenerator, Matrix.charpoly_reindex,
    ← Matrix.one_mul (observerFeedbackJointMatrix A B C K L),
    ← observer_feedback_coordinates_square (n := n), Matrix.mul_assoc,
    Matrix.charpoly_mul_comm, observer_feedback_similarity, observerFeedbackErrorMatrix,
    Matrix.charpoly_fromBlocks_zero₂₁]

private theorem isHurwitz_iff_charpoly_roots {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    IsHurwitz F ↔ ∀ z : ℂ, (F.charpoly.map Complex.ofRealHom).IsRoot z → z.re < 0 := by
  unfold IsHurwitz
  change (∀ z ∈ spectrum ℂ (F.map Complex.ofRealHom), z.re < 0) ↔ _
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]

/-- The joint observer feedback generator is Hurwitz exactly when both diagonal blocks are Hurwitz.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_hurwitz_iff :
    IsHurwitz (observerFeedbackGenerator A B C K L) ↔ IsHurwitz (A - B * K) ∧ IsHurwitz (A - L * C) := by
  simp only [isHurwitz_iff_charpoly_roots, observer_feedback_charpoly, Polynomial.map_mul,
    Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, or_imp, forall_and]

/-- Separating the two Hurwitz tests characterizes uniform exponential decay for every joint initial state.
Math Workspace anchor: h-4db79be43acc7e88. -/
theorem observer_feedback_exponential_iff :
    (∃ M ≥ 1, ∃ α > 0, ∀ (t : ℝ), 0 ≤ t → ∀ z : EuclideanSpace ℝ (Fin (n + n)),
      ‖(exp (t • observerFeedbackGenerator A B C K L)).toEuclideanLin z‖ ≤
        M * Real.exp (-α * t) * ‖z‖) ↔ IsHurwitz (A - B * K) ∧ IsHurwitz (A - L * C) := by
  by_cases hn : 0 < n
  · let F := observerFeedbackGenerator A B C K L
    rw [← observer_feedback_hurwitz_iff A B C K L,
      isHurwitz_iff_uniform_exponential_decay F (by omega)]
    constructor
    · rintro ⟨M, hM, α, hα, hb⟩
      refine ⟨M, hM, α, hα, fun t ht => ?_⟩
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (zero_le_one.trans hM) (Real.exp_pos _).le) (hb t ht)
    · rintro ⟨M, hM, α, hα, hb⟩
      refine ⟨M, hM, α, hα, fun t ht z => ?_⟩
      have h := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (exp (t • F))).le_opNorm z
      rw [← Matrix.l2_opNorm_def] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg z))
  · have hzero : n = 0 := by omega
    subst n
    constructor
    · intro _
      simp [IsHurwitz]
    · intro _
      refine ⟨1, le_rfl, 1, zero_lt_one, fun _ _ z => ?_⟩
      have hz : z = 0 := by
        apply WithLp.ofLp_injective 2
        funext i
        exact Fin.elim0 i
      simp [hz]

end

end MathLibrary.MathematicalControl
