import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic

/-!
# The three cyclic assignments of the positive binary blocks
-/

namespace MathLibrary.GeometricMeasureTheory

open Filter

/-- The zero-based factor number i stands for the textbook group i+1.

Math Workspace anchor: h-01162e24196d6d94
-/
def tripleBinaryBlockSelects (i : Fin 3) (j : ℕ) : Prop :=
  j % 3 = (i.val + 1) % 3

theorem tripleBinaryBlockSelects_disjoint {i l : Fin 3} (hne : i ≠ l) {j : ℕ}
    (hi : tripleBinaryBlockSelects i j) (hl : tripleBinaryBlockSelects l j) : False := by
  apply hne
  apply Fin.ext
  have hltI := i.isLt
  have hltL := l.isLt
  unfold tripleBinaryBlockSelects at hi hl
  omega

theorem tripleBinaryBlockSelects_covers (j : ℕ) :
    tripleBinaryBlockSelects 0 j ∨ tripleBinaryBlockSelects 1 j ∨ tripleBinaryBlockSelects 2 j := by
  change j % 3 = 1 ∨ j % 3 = 2 ∨ j % 3 = 0
  omega

theorem frequently_tripleBinaryBlockSelects (i : Fin 3) :
    ∃ᶠ j : ℕ in atTop, tripleBinaryBlockSelects i j := by
  apply frequently_atTop.2
  intro N
  refine ⟨3 * N + i.val + 1, by omega, ?_⟩
  unfold tripleBinaryBlockSelects
  omega

theorem frequently_not_tripleBinaryBlockSelects (i : Fin 3) :
    ∃ᶠ j : ℕ in atTop, ¬ tripleBinaryBlockSelects i j := by
  apply frequently_atTop.2
  intro N
  refine ⟨3 * N + i.val + 2, by omega, ?_⟩
  unfold tripleBinaryBlockSelects
  omega

theorem frequently_not_tripleBinaryBlockSelects_pair (i l : Fin 3) :
    ∃ᶠ j : ℕ in atTop, ¬ (tripleBinaryBlockSelects i j ∨ tripleBinaryBlockSelects l j) := by
  have hThird : ∀ i l : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ l := by decide
  obtain ⟨k, hki, hkl⟩ := hThird i l
  exact (frequently_tripleBinaryBlockSelects k).mono fun _ hk h =>
    h.elim (tripleBinaryBlockSelects_disjoint hki hk) (tripleBinaryBlockSelects_disjoint hkl hk)

end MathLibrary.GeometricMeasureTheory
