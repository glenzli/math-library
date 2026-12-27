import MathLibrary.Analysis.SharpC11.SharpWhitneyPairConstant
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set
open scoped NNReal ENNReal BigOperators

/-- The maximum of the adjacent two-point costs for a finite ordered list,
with value zero for a list consisting of a single point. -/
noncomputable def adjacentSharpJetConstant {N : ℕ} (e : Fin (N + 1) → ℝ)
    (f d : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ i : Fin N, ENNReal.ofReal (sharpJetPairConstant f d (e i.castSucc) (e i.succ))

/-- Every adjacent cost is attained by a member of the list of all pairs. -/
theorem adjacentSharpJetConstant_le_global {N : ℕ} {e : Fin (N + 1) → ℝ}
    (he : StrictMono e) (f d : ℝ → ℝ) :
    adjacentSharpJetConstant e f d ≤ sharpJetOptimalConstant (range e) f d := by
  apply iSup_le
  intro i
  exact le_sSup ⟨e i.castSucc, ⟨_, rfl⟩, e i.succ, ⟨_, rfl⟩, he i.castSucc_lt_succ, rfl⟩

/-- A list with at least one adjacent pair attains its maximum at an actual index. -/
theorem adjacentSharpJetConstant_eq_some_pair {N : ℕ} (hN : 0 < N)
    (e : Fin (N + 1) → ℝ) (f d : ℝ → ℝ) :
    ∃ i : Fin N, adjacentSharpJetConstant e f d =
      ENNReal.ofReal (sharpJetPairConstant f d (e i.castSucc) (e i.succ)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
    (f := fun i : Fin N => ENNReal.ofReal (sharpJetPairConstant f d (e i.castSucc) (e i.succ)))
  exact ⟨i, hi.symm⟩

theorem adjacentSharpJetConstant_ne_top {N : ℕ} (e : Fin (N + 1) → ℝ) (f d : ℝ → ℝ) :
    adjacentSharpJetConstant e f d ≠ ⊤ := by
  cases N with
  | zero =>
    rw [adjacentSharpJetConstant, iSup_of_empty]
    exact bot_ne_top
  | succ n =>
    obtain ⟨i, hi⟩ := adjacentSharpJetConstant_eq_some_pair (Nat.succ_pos n) e f d
    rw [hi]
    exact ENNReal.ofReal_ne_top

end MathLibrary.Analysis.WhitneyFiniteOrder
