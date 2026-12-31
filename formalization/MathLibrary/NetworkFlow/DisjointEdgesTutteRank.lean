import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.TutteMatrix.DisjointEdges

variable {K : Type*} [Field K] {r : ℕ}

abbrev Vertices (r k : ℕ) := (Fin r ⊕ Fin r) ⊕ Fin k

private def swapMates (r k : ℕ) : Vertices r k ≃ Vertices r k :=
  Equiv.sumCongr (Equiv.sumComm (Fin r) (Fin r)) (Equiv.refl (Fin k))

private def diagonalWeights (k : ℕ) (w : Fin r → K) : Vertices r k → K
  | .inl (.inl i) => w i
  | .inl (.inr i) => -w i
  | .inr _ => 0

/-- The weighted alternating matrix on `r` disjoint edges and `k` additional isolated vertices. -/
def assignedMatrix (k : ℕ) (w : Fin r → K) : Matrix (Vertices r k) (Vertices r k) K :=
  (Matrix.diagonal (diagonalWeights k w)).submatrix (Equiv.refl _) (swapMates r k)

theorem edge_blocks (k : ℕ) (w : Fin r → K) (i j : Fin r) :
    assignedMatrix k w (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = (if i = j then w i else 0) ∧
    assignedMatrix k w (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = (if i = j then -w i else 0) := by
  constructor <;> by_cases h : i = j <;> simp [assignedMatrix, swapMates, diagonalWeights, h]

theorem isolated_rows_zero (k : ℕ) (w : Fin r → K) (i : Fin k) (j : Vertices r k) :
    assignedMatrix k w (Sum.inr i) j = 0 := by
  simp [assignedMatrix, Matrix.diagonal_apply, diagonalWeights]

theorem isolated_columns_zero (k : ℕ) (w : Fin r → K) (i : Fin k) (j : Vertices r k) :
    assignedMatrix k w j (Sum.inr i) = 0 := by
  rcases j with j | j
  · simp [assignedMatrix, swapMates]
  · simp [assignedMatrix, swapMates, Matrix.diagonal_apply, diagonalWeights]

theorem same_side_entries_zero (k : ℕ) (w : Fin r → K) (i j : Fin r) :
    assignedMatrix k w (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = 0 ∧
    assignedMatrix k w (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = 0 := by
  simp [assignedMatrix, swapMates]

private def nonzeroDiagonalEquiv (k : ℕ) (w : Fin r → K) :
    {x : Vertices r k // diagonalWeights k w x ≠ 0} ≃
      ({i : Fin r // w i ≠ 0} ⊕ {i : Fin r // w i ≠ 0}) where
  toFun
    | ⟨.inl (.inl i), hi⟩ => .inl ⟨i, hi⟩
    | ⟨.inl (.inr i), hi⟩ => .inr ⟨i, fun h => hi (by simp [diagonalWeights, h])⟩
    | ⟨.inr _, hi⟩ => (hi rfl).elim
  invFun
    | .inl i => ⟨.inl (.inl i.val), i.property⟩
    | .inr i => ⟨.inl (.inr i.val), fun h => i.property (neg_eq_zero.mp h)⟩
  left_inv := by
    rintro ⟨(i | i) | i, hi⟩
    · rfl
    · rfl
    · exact (hi rfl).elim
  right_inv := by rintro (i | i) <;> rfl

/-- Each nonzero weighted edge contributes rank two, independently of the others. -/
theorem assigned_rank (k : ℕ) (w : Fin r → K) [DecidableEq K] :
    (assignedMatrix k w).rank = 2 * Fintype.card {i : Fin r // w i ≠ 0} := by
  rw [assignedMatrix, Matrix.rank_submatrix, Matrix.rank_diagonal, Fintype.card_congr (nonzeroDiagonalEquiv k w),
    Fintype.card_sum, two_mul]

theorem full_rank_iff (k : ℕ) (w : Fin r → K) : (assignedMatrix k w).rank = 2 * r ↔ ∀ i, w i ≠ 0 := by
  classical
  rw [assigned_rank]
  constructor
  · intro h i hi
    have hl : Fintype.card {j : Fin r // w j ≠ 0} < r :=
      (Fintype.card_subtype_lt (p := fun j : Fin r => w j ≠ 0) (fun hn => hn hi)).trans_eq (Fintype.card_fin r)
    exact (ne_of_lt hl) (Nat.mul_left_cancel zero_lt_two h)
  · intro h
    let e : {i : Fin r // w i ≠ 0} ≃ Fin r := ⟨Subtype.val, fun i => ⟨i, h i⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]

private def fullRankEquiv (K : Type*) [Field K] (r k : ℕ) :
    {w : Fin r → K // (assignedMatrix k w).rank = 2 * r} ≃ (Fin r → {x : K // x ≠ 0}) where
  toFun w i := ⟨w.val i, (full_rank_iff k w.val).mp w.property i⟩
  invFun f := ⟨fun i => (f i).val, (full_rank_iff k _).mpr fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The fraction of uniform, independently assigned edge weights that give full rank. -/
noncomputable def fullRankFraction (K : Type*) [Field K] [Fintype K] (r k : ℕ) : ℚ :=
  (Nat.card {w : Fin r → K // (assignedMatrix k w).rank = 2 * r} : ℚ) / Nat.card (Fin r → K)

/-- Exercise 19.5, the exact full-rank probability for independent uniform finite-field values.

Math Workspace anchor: h-1179ae9b09c817fa -/
theorem full_rank_fraction (K : Type*) [Field K] [Fintype K] (r k : ℕ) :
    fullRankFraction K r k = (1 - 1 / (Fintype.card K : ℚ)) ^ r := by
  classical
  have hCount : Fintype.card {a : K // a ≠ 0} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype_compl (fun a : K => a = 0), Fintype.card_subtype_eq 0]
  have hq : 0 < Fintype.card K := Fintype.card_pos
  simp only [fullRankFraction, Nat.card_congr (fullRankEquiv K r k), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, hCount]
  push_cast [hq]
  rw [← div_pow]
  congr 1
  field_simp

theorem failure_fraction_le_union (K : Type*) [Field K] [Fintype K] (r k : ℕ) :
    1 - fullRankFraction K r k ≤ (r : ℚ) / Fintype.card K := by
  have hq : (0 : ℚ) < Fintype.card K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hOne : (1 : ℚ) ≤ Fintype.card K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hInv : 1 / (Fintype.card K : ℚ) ≤ 1 := (div_le_iff₀ hq).mpr (by simpa using hOne)
  have hBern := one_add_mul_le_pow (a := -(1 / (Fintype.card K : ℚ))) (by linarith) r
  rw [full_rank_fraction]
  calc
    _ ≤ 1 - (1 + (r : ℚ) * -(1 / (Fintype.card K : ℚ))) :=
      sub_le_sub_left (by simpa only [sub_eq_add_neg] using hBern) _
    _ = _ := by ring

theorem empty_edge_success (K : Type*) [Field K] [Fintype K] (k : ℕ) : fullRankFraction K 0 k = 1 := by
  rw [full_rank_fraction, pow_zero]

end MathLibrary.NetworkFlow.TutteMatrix.DisjointEdges
