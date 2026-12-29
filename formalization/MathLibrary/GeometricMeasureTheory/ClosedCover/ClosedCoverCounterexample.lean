import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Instances.Real.Lemmas

namespace MathLibrary.GeometricMeasureTheory

open Set

/-- The original countable cover: the singleton zero and every interval
from the reciprocal of a positive integer to one.

Math Workspace anchor: h-a027311d2f258c4c
-/
def closedUnitCounterexampleCover : ℕ → Set ℝ
  | 0 => {0}
  | n + 1 => Icc ((n : ℝ) + 1)⁻¹ 1

/-- This closed cover of the unit interval has no finite subcover.

Math Workspace anchor: h-a027311d2f258c4c
-/
theorem closedUnitCounterexampleCover_no_finite_subcover :
    (∀ n, IsClosed (closedUnitCounterexampleCover n)) ∧
      (⋃ n, closedUnitCounterexampleCover n) = Icc 0 1 ∧
      ∀ F : Finset ℕ, ¬ Icc (0 : ℝ) 1 ⊆ ⋃ n ∈ F, closedUnitCounterexampleCover n := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · cases n with
    | zero => exact isClosed_singleton
    | succ n => exact isClosed_Icc
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.1 hx
      cases n with
      | zero =>
        have hx0 : x = 0 := hn
        simp [hx0]
      | succ n =>
        change ((n : ℝ)+1)⁻¹ ≤ x ∧ x ≤ 1 at hn
        exact ⟨(by positivity : 0 ≤ ((n : ℝ)+1)⁻¹).trans hn.1, hn.2⟩
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with hZero | hPos
      · exact mem_iUnion.2 ⟨0,hZero.symm⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge x⁻¹
        have hnPos : 0 < (n : ℝ)+1 := by positivity
        have hInv : x⁻¹ ≤ (n : ℝ)+1 := hn.trans (le_add_of_nonneg_right zero_le_one)
        have hOne : 1 ≤ x * ((n : ℝ)+1) := (inv_le_iff_one_le_mul₀' hPos).1 hInv
        exact mem_iUnion.2 ⟨n+1, (inv_le_iff_one_le_mul₀ hnPos).2 hOne, hx.2⟩
  · intro F hCover
    let m := F.sup id
    let x : ℝ := ((m : ℝ)+1)⁻¹
    have hDenom : 0 < (m : ℝ)+1 := by positivity
    have hx : 0 < x := inv_pos.mpr hDenom
    have hxLe : x ≤ 1 := (inv_le_iff_one_le_mul₀' hDenom).2 (by
      rw [mul_one]
      exact le_add_of_nonneg_left (Nat.cast_nonneg m))
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hCover ⟨hx.le,hxLe⟩)
    obtain ⟨hFin,hMem⟩ := mem_iUnion.1 hi
    cases i with
    | zero => exact hx.ne' (show x = 0 from hMem)
    | succ i =>
      have hiM : i+1 ≤ m := Finset.le_sup (f := id) hFin
      have hiCast : (i : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast hiM
      have hiPos : 0 < (i : ℝ)+1 := by positivity
      have hLess : x < ((i : ℝ)+1)⁻¹ := (inv_lt_inv₀ hDenom hiPos).2
        (hiCast.trans_lt (lt_add_one _))
      exact hLess.not_ge hMem.1

end MathLibrary.GeometricMeasureTheory
