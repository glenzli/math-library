import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace MathLibrary.MathematicalControl

open Matrix
open scoped BigOperators

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- One discrete linear state update with fixed state and input matrices.
Math Workspace anchor: h-5d38523b2dd181f3 -/
def discreteStep (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- The endpoint after exactly the specified finite input sequence, in time order.
Math Workspace anchor: h-5d38523b2dd181f3 -/
def stateAt (x : Fin n → ℝ) : (N : ℕ) → (Fin N → Fin m → ℝ) → Fin n → ℝ
  | 0, _ => x
  | N + 1, u =>
    discreteStep A B (stateAt x N (fun j => u j.castSucc)) (u (Fin.last N))

/-- The finite-step solution with one summand for each input at its actual time.
Math Workspace anchor: h-9fc4c51b21a63b78 -/
theorem stateAt_eq_power_add_sum (x : Fin n → ℝ) (N : ℕ) (u : Fin N → Fin m → ℝ) :
    stateAt A B x N u = A ^ N *ᵥ x +
      ∑ j : Fin N, A ^ (N - 1 - (j : ℕ)) *ᵥ (B *ᵥ u j) := by
  induction N with
  | zero => simp [stateAt]
  | succ N ih =>
    have hsum :
        (∑ j : Fin N, A *ᵥ (A ^ (N - 1 - (j : ℕ)) *ᵥ (B *ᵥ u j.castSucc))) =
          ∑ j : Fin N, A ^ (N - (j : ℕ)) *ᵥ (B *ᵥ u j.castSucc) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hj := j.isLt
      rw [show N - 1 - (j : ℕ) + 1 = N - (j : ℕ) by omega]
    rw [stateAt, discreteStep, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, hsum, Fin.sum_univ_castSucc]
    simp [add_assoc]

/-- The set of endpoints at time N with unconstrained inputs and prescribed initial state.
Math Workspace anchor: h-18e51fe135b2ffef -/
def reachable (x : Fin n → ℝ) (N : ℕ) : Set (Fin n → ℝ) :=
  Set.range (stateAt A B x N)

/-- Block j of the reachability matrix is A to the j-th power times B.
Math Workspace anchor: h-18e51fe135b2ffef -/
def reachabilityMatrix (N : ℕ) : Matrix (Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun i col => (A ^ (col.1 : ℕ) * B) i col.2

private theorem reachabilityMatrix_mulVec (N : ℕ) (v : Fin N × Fin m → ℝ) :
    reachabilityMatrix A B N *ᵥ v =
      ∑ j : Fin N, A ^ (j : ℕ) *ᵥ (B *ᵥ fun k => v (j, k)) := by
  funext i
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, reachabilityMatrix,
    Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_apply]

private theorem stateAt_eq_reachabilityMatrix (x : Fin n → ℝ) (N : ℕ)
    (u : Fin N → Fin m → ℝ) :
    stateAt A B x N u = A ^ N *ᵥ x +
      reachabilityMatrix A B N *ᵥ (fun col => u col.1.rev col.2) := by
  rw [stateAt_eq_power_add_sum, reachabilityMatrix_mulVec]
  congr 1
  calc
    (∑ j : Fin N, A ^ (N - 1 - (j : ℕ)) *ᵥ (B *ᵥ u j)) =
        ∑ j : Fin N, A ^ ((Fin.revPerm j : Fin N) : ℕ) *ᵥ (B *ᵥ u (Fin.revPerm j).rev) := by
      simp [Fin.val_rev, Nat.sub_sub, Nat.add_comm (1 : ℕ)]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun j : Fin N => A ^ (j : ℕ) *ᵥ (B *ᵥ u j.rev))

/-- The endpoint set is the zero-input endpoint plus the image of the reachability matrix.
Math Workspace anchor: h-978b87ad215ef07e -/
theorem reachable_eq_range (x : Fin n → ℝ) (N : ℕ) :
    reachable A B x N =
      Set.range (fun v : Fin N × Fin m → ℝ => A ^ N *ᵥ x + reachabilityMatrix A B N *ᵥ v) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun col => u col.1.rev col.2, (stateAt_eq_reachabilityMatrix A B x N u).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨fun j k => v (j.rev, k), ?_⟩
    simpa using stateAt_eq_reachabilityMatrix A B x N (fun j k => v (j.rev, k))

/-- From the zero state, the endpoint set is the image of the reachability matrix.
Math Workspace anchor: h-978b87ad215ef07e -/
theorem reachable_from_zero (N : ℕ) :
    reachable A B 0 N = Set.range (fun v => reachabilityMatrix A B N *ᵥ v) := by
  simp [reachable_eq_range]

/-- With no updates, the only endpoint is the initial state.
Math Workspace anchor: h-978b87ad215ef07e -/
theorem reachable_zero_steps (x : Fin n → ℝ) : reachable A B x 0 = {x} := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact Set.mem_singleton _
  · intro hy
    exact ⟨fun j => Fin.elim0 j, (Set.mem_singleton_iff.mp hy).symm⟩

/-- At any fixed initial state, every target is reachable exactly when the matrix has full rank.
Math Workspace anchor: h-978b87ad215ef07e -/
theorem reachable_eq_univ_iff_rank (x : Fin n → ℝ) (N : ℕ) :
    reachable A B x N = Set.univ ↔ (reachabilityMatrix A B N).rank = n := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [reachable_eq_range, Set.range_eq_univ, Matrix.rank]
  constructor
  · intro h
    have h' : Function.Surjective (reachabilityMatrix A B N).mulVecLin := by
      intro y
      obtain ⟨v, hv⟩ := h (A ^ N *ᵥ x + y)
      exact ⟨v, add_left_cancel hv⟩
    rw [LinearMap.range_eq_top.mpr h']
    simp
  · intro h
    have h' := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans hdim.symm))
    intro y
    obtain ⟨v, hv⟩ := h' (y - A ^ N *ᵥ x)
    change reachabilityMatrix A B N *ᵥ v = _ at hv
    refine ⟨v, ?_⟩
    change A ^ N *ᵥ x + reachabilityMatrix A B N *ᵥ v = y
    rw [hv, add_comm, sub_add_cancel]

/-- Splitting off the last input yields the recursion for the endpoint sets.
Math Workspace anchor: h-dccec0cf7b8275d9 -/
theorem reachable_succ (x : Fin n → ℝ) (N : ℕ) :
    reachable A B x (N + 1) =
      {y | ∃ z ∈ reachable A B x N, ∃ u, discreteStep A B z u = y} := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨fun j => u j.castSucc, rfl⟩, u (Fin.last N), rfl⟩
  · rintro ⟨z, ⟨u, rfl⟩, v, rfl⟩
    refine ⟨Fin.lastCases v u, ?_⟩
    simp [stateAt]

/-- Equality of consecutive endpoint sets persists at all later times.
Math Workspace anchor: h-dccec0cf7b8275d9 -/
theorem reachable_stabilizes (x : Fin n → ℝ) (N : ℕ)
    (h : reachable A B x (N + 1) = reachable A B x N) :
    ∀ k ≥ N, reachable A B x k = reachable A B x N := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [reachable_succ, ih, ← reachable_succ, h]

end

end MathLibrary.MathematicalControl
