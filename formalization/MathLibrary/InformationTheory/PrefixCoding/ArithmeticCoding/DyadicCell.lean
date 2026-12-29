import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic cells inside a half-open interval

A cell is indexed by a fixed-length binary word. Rounding the left endpoint
up to a grid point loses less than one grid width, leaving a whole cell when
the available interval has width at least twice the grid width.
-/

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

/-- The nonnegative integer represented by a bit word, most significant bit first. -/
def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 2 ^ rest.length else 0) + binaryValue rest

theorem binaryValue_lt_two_pow (bits : List Bool) : binaryValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp [binaryValue, pow_succ] <;> omega

/-- Leading zeroes are allowed, so each grid index has a word of the stated length. -/
theorem exists_binary_word {m k : ℕ} (hk : k < 2 ^ m) :
    ∃ word : List Bool, word.length = m ∧ binaryValue word = k := by
  induction m generalizing k with
  | zero =>
    have hzero : k = 0 := by simpa using hk
    exact ⟨[], rfl, hzero.symm⟩
  | succ m ih =>
    by_cases hlow : k < 2 ^ m
    · obtain ⟨w, hw, hv⟩ := ih hlow
      exact ⟨false :: w, by simp [hw], by simp [binaryValue, hv]⟩
    · have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
      have hhigh : k - 2 ^ m < 2 ^ m := by omega
      obtain ⟨w, hw, hv⟩ := ih hhigh
      refine ⟨true :: w, by simp [hw], ?_⟩
      simp only [binaryValue, if_true, hw, hv]
      omega

/-- The half-open grid cell for index k at level m. -/
noncomputable def dyadicCell (m k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)

/-- A grid index in range whose whole cell is inside the given interval. -/
def CellFits (L U : ℝ) (m k : ℕ) : Prop :=
  k < 2 ^ m ∧ dyadicCell m k ⊆ Set.Ico L U

/-- The cell described by a word includes its left endpoint, but not its right. -/
noncomputable def wordCell (word : List Bool) : Set ℝ :=
  dyadicCell word.length (binaryValue word)

theorem cellFits_iff (L U : ℝ) (m k : ℕ) :
    CellFits L U m k ↔ k < 2 ^ m ∧
      L ≤ (k : ℝ) / (2 : ℝ) ^ m ∧ ((k : ℝ) + 1) / (2 : ℝ) ^ m ≤ U := by
  have he : (k : ℝ) / (2 : ℝ) ^ m < ((k : ℝ) + 1) / (2 : ℝ) ^ m :=
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  rw [CellFits, dyadicCell, Set.Ico_subset_Ico_iff he]

private theorem neg_log_nonneg {W : ℝ} (hW : 0 < W) (hmax : W ≤ 1) :
    0 ≤ -Real.logb 2 W := by
  apply neg_nonneg.mpr
  exact (Real.logb_le_iff_le_rpow (b := 2) (by norm_num) hW).mpr
    (by simpa only [Real.rpow_zero] using hmax)

private theorem reciprocal_le_pow {W : ℝ} (hW : 0 < W) {m : ℕ}
    (h : -Real.logb 2 W ≤ (m : ℝ)) : W⁻¹ ≤ (2 : ℝ) ^ m := by
  have hh : Real.logb 2 W⁻¹ ≤ (m : ℝ) := by simpa only [Real.logb_inv] using h
  simpa only [Real.rpow_natCast] using
    (Real.logb_le_iff_le_rpow (b := 2) (by norm_num) (inv_pos.mpr hW)).mp hh

/-- The grid level one above the ceiling of the information length always
supplies a complete cell. -/
theorem exists_bounded_cell {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U) (hU : U ≤ 1) :
    ∃ m k, CellFits L U m k ∧ m ≤ ⌈-Real.logb 2 (U - L)⌉₊ + 1 := by
  let W := U - L
  let n := ⌈-Real.logb 2 W⌉₊
  let m := n + 1
  let q := (2 : ℝ) ^ m
  have hp : (0 : ℝ) < q := by dsimp [q]; positivity
  have hW : 0 < W := sub_pos.mpr hLU
  have hn : W⁻¹ ≤ (2 : ℝ) ^ n := reciprocal_le_pow hW (Nat.le_ceil _)
  have hscale : 1 ≤ W * (2 : ℝ) ^ n := by
    simpa only [mul_inv_cancel₀ hW.ne'] using mul_le_mul_of_nonneg_left hn hW.le
  have hwide : 2 ≤ (U - L) * q := by
    change 2 ≤ W * (2 : ℝ) ^ (n + 1)
    rw [pow_succ, ← mul_assoc]
    linarith
  let k := ⌈L * q⌉₊
  have hlo : L * q ≤ (k : ℝ) := Nat.le_ceil _
  have hrnd : (k : ℝ) < L * q + 1 := Nat.ceil_lt_add_one (mul_nonneg hL hp.le)
  have hhi : (k : ℝ) + 1 ≤ U * q := by nlinarith [hwide]
  have hUq : U * q ≤ q := (mul_le_mul_of_nonneg_right hU hp.le).trans_eq (one_mul q)
  have hcast : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := hhi.trans hUq
  have hkNat : k + 1 ≤ 2 ^ m := by exact_mod_cast hcast
  refine ⟨m, k, (cellFits_iff L U m k).mpr ⟨by omega, ?_, ?_⟩, le_rfl⟩
  · exact (le_div_iff₀ hp).mpr hlo
  · exact (div_le_iff₀ hp).mpr hhi

theorem log_width_le_of_fits {L U : ℝ} (hLU : L < U) {m k : ℕ}
    (h : CellFits L U m k) : -Real.logb 2 (U - L) ≤ (m : ℝ) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hW : 0 < U - L := sub_pos.mpr hLU
  obtain ⟨_, hlo, hhi⟩ := (cellFits_iff L U m k).mp h
  have hgap : (1 : ℝ) / (2 : ℝ) ^ m ≤ U - L := by
    calc
      _ = (((k : ℝ) + 1) / (2 : ℝ) ^ m) - (k : ℝ) / (2 : ℝ) ^ m := by ring
      _ ≤ _ := sub_le_sub hhi hlo
  have hinv : (U - L)⁻¹ ≤ (2 : ℝ) ^ m := by
    rw [← one_div]
    exact (div_le_iff₀ hW).mpr (by simpa only [mul_comm] using (div_le_iff₀ hp).mp hgap)
  rw [← Real.logb_inv]
  apply (Real.logb_le_iff_le_rpow (b := 2) (by norm_num) (inv_pos.mpr hW)).mpr
  simpa only [Real.rpow_natCast] using hinv

/-- Math Workspace anchor: #h-49c8cf84b7799164

A shortest word whose half-open cell fits has length between the information
length and the information length plus two, with a strict upper bound. It also
satisfies the sharper ceiling-plus-one construction bound.
-/
theorem shortest_word_bounds {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U) (hU : U ≤ 1) :
    ∃ word : List Bool,
      wordCell word ⊆ Set.Ico L U ∧
      (∀ other : List Bool, wordCell other ⊆ Set.Ico L U → word.length ≤ other.length) ∧
      word.length ≤ ⌈-Real.logb 2 (U - L)⌉₊ + 1 ∧
      -Real.logb 2 (U - L) ≤ (word.length : ℝ) ∧
      (word.length : ℝ) < -Real.logb 2 (U - L) + 2 := by
  classical
  obtain ⟨m, j, hj, hbound⟩ := exists_bounded_cell hL hLU hU
  have hex : ∃ n : ℕ, ∃ k : ℕ, CellFits L U n k := ⟨m, j, hj⟩
  let n := Nat.find hex
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  obtain ⟨word, hw, hv⟩ := exists_binary_word hk.1
  have hmin {r u : ℕ} (hr : CellFits L U r u) : n ≤ r := Nat.find_min' hex ⟨u, hr⟩
  have hceiling : n ≤ ⌈-Real.logb 2 (U - L)⌉₊ + 1 := (hmin hj).trans hbound
  have hcast : (n : ℝ) ≤ (⌈-Real.logb 2 (U - L)⌉₊ : ℝ) + 1 := by exact_mod_cast hceiling
  have hround := Nat.ceil_lt_add_one (neg_log_nonneg (sub_pos.mpr hLU) (show U - L ≤ 1 by linarith))
  refine ⟨word, ?_, ?_, hw ▸ hceiling, ?_, ?_⟩
  · simpa only [wordCell, hw, hv] using hk.2
  · intro other ho
    rw [hw]
    exact hmin ⟨binaryValue_lt_two_pow other, ho⟩
  · rw [hw]
    exact log_width_le_of_fits hLU hk
  · rw [hw]
    linarith

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
