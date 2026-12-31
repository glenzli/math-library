import MathLibrary.MathematicalControl.DiscreteReachability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.MathematicalControl

open Matrix
open scoped BigOperators

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- Full reachability from zero lets every initial state reach zero at the same horizon.
Math Workspace anchor: h-ca8c69e9b8197ae8 -/
theorem fullReachability_implies_nullReachability (N : ℕ)
    (h : reachable A B 0 N = Set.univ) (x : Fin n → ℝ) :
    0 ∈ reachable A B x N := by
  have htarget : -(A ^ N *ᵥ x) ∈ reachable A B 0 N := by simp [h]
  rw [reachable_from_zero] at htarget
  obtain ⟨v, hv⟩ := htarget
  change reachabilityMatrix A B N *ᵥ v = -(A ^ N *ᵥ x) at hv
  rw [reachable_eq_range]
  refine ⟨v, ?_⟩
  change A ^ N *ᵥ x + reachabilityMatrix A B N *ᵥ v = 0
  rw [hv, add_neg_cancel]

/-- When the state matrix is invertible, reaching zero from every start implies full reachability.
Math Workspace anchor: h-ca8c69e9b8197ae8 -/
theorem fullReachability_iff_nullReachability_of_isUnit (N : ℕ) (hA : IsUnit A) :
    reachable A B 0 N = Set.univ ↔ ∀ x, 0 ∈ reachable A B x N := by
  refine ⟨fullReachability_implies_nullReachability A B N, ?_⟩
  intro h
  obtain ⟨U, hU⟩ := hA.pow N
  rw [Set.eq_univ_iff_forall]
  intro y
  let x : Fin n → ℝ := (↑(U⁻¹) : Matrix (Fin n) (Fin n) ℝ) *ᵥ (-y)
  have hx : A ^ N *ᵥ x = -y := by
    rw [← hU]
    dsimp [x]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]
    simp
  have hy := h x
  rw [reachable_eq_range] at hy
  obtain ⟨v, hv⟩ := hy
  change A ^ N *ᵥ x + reachabilityMatrix A B N *ᵥ v = 0 at hv
  rw [hx] at hv
  rw [reachable_from_zero]
  refine ⟨v, ?_⟩
  calc
    reachabilityMatrix A B N *ᵥ v = y + (-y + reachabilityMatrix A B N *ᵥ v) := by
      rw [← add_assoc, add_neg_cancel, zero_add]
    _ = y := by rw [hv, add_zero]

/-- The two-state idempotent state matrix of the null-reachability counterexample.
Math Workspace anchor: h-ca8c69e9b8197ae8 -/
def nullReachabilityExampleA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]

/-- The nonzero single-input matrix of the counterexample.
Math Workspace anchor: h-ca8c69e9b8197ae8 -/
def nullReachabilityExampleB : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

private theorem nullReachabilityExampleA_mul_self :
    nullReachabilityExampleA * nullReachabilityExampleA = nullReachabilityExampleA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nullReachabilityExampleA, Matrix.mul_apply, Fin.sum_univ_two]

private theorem nullReachabilityExampleA_pow_succ (N : ℕ) :
    nullReachabilityExampleA ^ (N + 1) = nullReachabilityExampleA := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, ih, nullReachabilityExampleA_mul_self]

private theorem nullReachabilityExampleA_mul_B :
    nullReachabilityExampleA * nullReachabilityExampleB = nullReachabilityExampleB := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nullReachabilityExampleA, nullReachabilityExampleB, Matrix.mul_apply, Fin.sum_univ_two]

private theorem nullReachabilityExampleA_pow_mul_B (N : ℕ) :
    nullReachabilityExampleA ^ N * nullReachabilityExampleB = nullReachabilityExampleB := by
  cases N with
  | zero => simp
  | succ N => rw [nullReachabilityExampleA_pow_succ, nullReachabilityExampleA_mul_B]

/-- At every positive horizon the textbook counterexample can reach zero from every initial state.
The state (0, 1) is unreachable from zero.
Math Workspace anchor: h-ca8c69e9b8197ae8 -/
theorem nullReachability_counterexample (N : ℕ) :
    nullReachabilityExampleB ≠ 0 ∧
      (∀ x, 0 ∈ reachable nullReachabilityExampleA nullReachabilityExampleB x (N + 1)) ∧
      ![0, 1] ∉ reachable nullReachabilityExampleA nullReachabilityExampleB 0 (N + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ => M 0 0) h
    norm_num [nullReachabilityExampleB] at h00
  · intro x
    let last : Fin 1 → ℝ := fun _ => -(x 0 + x 1)
    let u : Fin (N + 1) → Fin 1 → ℝ := Fin.lastCases last (fun _ => 0)
    refine ⟨u, ?_⟩
    rw [stateAt_eq_power_add_sum, nullReachabilityExampleA_pow_succ, Fin.sum_univ_castSucc]
    simp only [u, Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.mulVec_zero,
      Finset.sum_const_zero, zero_add, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, Matrix.one_mulVec]
    ext i
    fin_cases i <;>
      norm_num [last, nullReachabilityExampleA, nullReachabilityExampleB, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one]
  · rw [reachable_from_zero]
    rintro ⟨v, hv⟩
    have h1 := congrArg (fun x : Fin 2 → ℝ => x 1) hv
    simp only [reachabilityMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      nullReachabilityExampleA_pow_mul_B] at h1
    norm_num [nullReachabilityExampleB] at h1

end

end MathLibrary.MathematicalControl
