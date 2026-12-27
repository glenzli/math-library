import MathLibrary.Combinatorics.IntervalOrders.ShiftColoring.IncomingColors
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# The exact chromatic number of the pair shift graph

Use the first differing bit, read from the most significant end of a padded
binary expansion. The smaller endpoint has zero there and the larger has one.
-/

namespace MathLibrary.Combinatorics.IntervalOrders

/-- The last differing bit in least-significant-first indexing is the first differing bit
when the strings are read from the most significant end. -/
theorem exists_first_differing_bit {a b width : ℕ} (less : a < b) (fits : b < 2 ^ width) :
    ∃ bit : Fin width, a.testBit bit = false ∧ b.testBit bit = true ∧
      ∀ j : ℕ, (bit : ℕ) < j → a.testBit j = b.testBit j := by
  let merge (k : ℕ) : Prop := a / 2 ^ k = b / 2 ^ k
  have atWidth : merge width :=
    (Nat.div_eq_of_lt (less.trans fits)).trans (Nat.div_eq_of_lt fits).symm
  have someMerge : ∃ k, merge k := ⟨width, atWidth⟩
  let m := Nat.find someMerge
  have first : merge m := Nat.find_spec someMerge
  have mLe : m ≤ width := Nat.find_min' someMerge atWidth
  have mPositive : 0 < m := by
    by_contra nonpos
    have zero : m = 0 := by omega
    rw [zero] at first
    exact less.ne (by simpa [merge] using first)
  let k := m - 1
  have next : k + 1 = m := by dsimp [k]; omega
  have kLt : k < width := by omega
  have notMerged : ¬ merge k := fun equal => by
    have bound : m ≤ k := Nat.find_min' someMerge equal
    omega
  have aLt : a / 2 ^ k < b / 2 ^ k :=
    lt_of_le_of_ne (Nat.div_le_div_right less.le) notMerged
  have halves : (a / 2 ^ k) / 2 = (b / 2 ^ k) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ, next]
    exact first
  have zeroBit : a / 2 ^ k % 2 = 0 := by omega
  have oneBit : b / 2 ^ k % 2 = 1 := by omega
  refine ⟨⟨k, kLt⟩, ?_, ?_, ?_⟩
  · simp [Nat.testBit_eq_decide_div_mod_eq, zeroBit]
  · simp [Nat.testBit_eq_decide_div_mod_eq, oneBit]
  · intro j later
    change k < j at later
    have hmk : m ≤ j := by omega
    have observed := congrArg (fun x : ℕ => x.testBit (j - m)) first
    simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hmk] using observed

/-- Assign the actual most significant differing bit of a pair as its color. -/
noncomputable def firstDifferingBitColor {n width : ℕ} (fits : n ≤ 2 ^ width)
    (pair : ShiftPair (Fin n)) : Fin width :=
  Classical.choose (exists_first_differing_bit pair.increasing (pair.last.isLt.trans_le fits))

theorem firstDifferingBitColor_spec {n width : ℕ} (fits : n ≤ 2 ^ width)
    (pair : ShiftPair (Fin n)) :
    pair.first.val.testBit (firstDifferingBitColor fits pair) = false ∧
      pair.last.val.testBit (firstDifferingBitColor fits pair) = true ∧
      ∀ j : ℕ, (firstDifferingBitColor fits pair : ℕ) < j →
        pair.first.val.testBit j = pair.last.val.testBit j :=
  Classical.choose_spec (exists_first_differing_bit pair.increasing (pair.last.isLt.trans_le fits))

/-- The shared endpoint accounts for the clash if two adjacent pairs had the same color. -/
theorem firstDifferingBitColor_proper {n width : ℕ} (fits : n ≤ 2 ^ width) :
    ProperPairColoring (firstDifferingBitColor fits) := by
  intro i j k hij hjk equal
  have before := (firstDifferingBitColor_spec fits ⟨i, j, hij⟩).2.1
  have after := (firstDifferingBitColor_spec fits ⟨j, k, hjk⟩).1
  rw [equal] at before
  exact (by decide : true ≠ false) (before.symm.trans after)

/-- The exact least palette size, expressed as the natural ceiling of the real logarithm. -/
theorem pair_shift_chromatic_number (n : ℕ) :
    IsLeast {width : ℕ | ∃ color : ShiftPair (Fin n) → Fin width, ProperPairColoring color}
      ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  rw [show ⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n from Real.natCeil_logb_natCast 2 n]
  have fits : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  refine ⟨⟨firstDifferingBitColor fits, firstDifferingBitColor_proper fits⟩, ?_⟩
  rintro width ⟨color, proper⟩
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    (by simpa only [Fintype.card_fin] using card_le_power_of_pair_coloring proper)

end MathLibrary.Combinatorics.IntervalOrders
