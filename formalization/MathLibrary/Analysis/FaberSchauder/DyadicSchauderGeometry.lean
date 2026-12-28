import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Semiring

namespace MathLibrary.Analysis

open Set
open scoped BigOperators NNReal

/-- Grid node at index `k` and resolution `2^j`. -/
noncomputable def dyadicNode (j k : ℕ) : ℝ := (k : ℝ) / 2 ^ j

/-- Local coordinate, zero at the left grid point and one at the right. -/
noncomputable def dyadicCoord (j k : ℕ) (x : ℝ) : ℝ := 2 ^ j * x - k

/-- The Faber–Schauder hat supported on one closed dyadic cell. -/
noncomputable def dyadicHat (j k : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - 2 * |dyadicCoord j k x - 1 / 2|)

/-- The finite contribution from the hats at one resolution. -/
noncomputable def dyadicLayer (c : ℕ → ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ j), c j k * dyadicHat j k x

noncomputable def dyadicBlend (v w t : ℝ) : ℝ := (1 - t) * v + t * w

/-- Affine endpoint term and the first `n` hat layers. -/
noncomputable def dyadicPartial (v w : ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  dyadicBlend v w x + ∑ j ∈ Finset.range n, dyadicLayer c j x

@[simp] theorem dyadicBlend_zero (v w : ℝ) : dyadicBlend v w 0 = v := by
  simp [dyadicBlend]
@[simp] theorem dyadicBlend_one (v w : ℝ) : dyadicBlend v w 1 = w := by
  simp [dyadicBlend]

@[simp] theorem dyadicNode_zero (j : ℕ) : dyadicNode j 0 = 0 := by simp [dyadicNode]
@[simp] theorem dyadicNode_full (j : ℕ) : dyadicNode j (2 ^ j) = 1 := by
  simp [dyadicNode, pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]

theorem dyadicCoord_node (j k i : ℕ) : dyadicCoord j k (dyadicNode j i) = (i : ℝ) - k := by
  unfold dyadicCoord dyadicNode
  field_simp

theorem dyadicCoord_mem_iff (j k : ℕ) (x : ℝ) :
    dyadicCoord j k x ∈ Icc 0 1 ↔ x ∈ Icc (dyadicNode j k) (dyadicNode j (k + 1)) := by
  have hp : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  simp only [mem_Icc, dyadicCoord, dyadicNode, le_div_iff₀ hp, div_le_iff₀ hp,
    Nat.cast_add, Nat.cast_one]
  rw [mul_comm x]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem dyadicCoord_succ_even (j k : ℕ) (x : ℝ) :
    dyadicCoord (j + 1) (2 * k) x = 2 * dyadicCoord j k x := by
  simp only [dyadicCoord, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem dyadicCoord_succ_odd (j k : ℕ) (x : ℝ) :
    dyadicCoord (j + 1) (2 * k + 1) x = 2 * dyadicCoord j k x - 1 := by
  simp only [dyadicCoord, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem dyadicNode_succ_even (j k : ℕ) :
    dyadicNode (j + 1) (2 * k) = dyadicNode j k := by
  simp only [dyadicNode, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

theorem dyadicNode_succ_odd (j k : ℕ) :
    dyadicNode (j + 1) (2 * k + 1) = (dyadicNode j k + dyadicNode j (k + 1)) / 2 := by
  simp only [dyadicNode, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
  field_simp; ring

theorem dyadicHat_eq_source (j k : ℕ) (x : ℝ) :
    dyadicHat j k x =
      max 0 (1 - (2 : ℝ) ^ (j + 1) * |x - dyadicNode (j + 1) (2 * k + 1)|) := by
  have hp : 0 < (2 : ℝ)^j := pow_pos (by norm_num) _
  have hArg : dyadicCoord j k x - 1 / 2 =
      2 ^ j * (x - dyadicNode (j + 1) (2 * k + 1)) := by
    simp only [dyadicCoord, dyadicNode, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, pow_succ]
    field_simp; ring
  rw [dyadicHat, hArg, abs_mul, abs_of_pos hp, pow_succ]
  congr 1
  ring

theorem dyadicHat_left {j k : ℕ} {x : ℝ}
    (h : dyadicCoord j k x ∈ Icc 0 (1 / 2)) :
    dyadicHat j k x = 2 * dyadicCoord j k x := by
  rw [dyadicHat, abs_of_nonpos (sub_nonpos.mpr h.2)]
  rw [show 1 - 2 * -(dyadicCoord j k x - 1 / 2) = 2 * dyadicCoord j k x by ring]
  exact max_eq_right (by linarith [h.1])

theorem dyadicHat_right {j k : ℕ} {x : ℝ}
    (h : dyadicCoord j k x ∈ Icc (1 / 2) 1) :
    dyadicHat j k x = 2 * (1 - dyadicCoord j k x) := by
  rw [dyadicHat, abs_of_nonneg (sub_nonneg.mpr h.1)]
  rw [show 1 - 2 * (dyadicCoord j k x - 1 / 2) = 2 * (1 - dyadicCoord j k x) by ring]
  exact max_eq_right (by linarith [h.2])

theorem dyadicHat_eq_zero_of_coord {j k : ℕ} {x : ℝ}
    (h : dyadicCoord j k x ≤ 0 ∨ 1 ≤ dyadicCoord j k x) : dyadicHat j k x = 0 := by
  rw [dyadicHat]
  apply max_eq_left
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith : dyadicCoord j k x - 1 / 2 ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ dyadicCoord j k x - 1 / 2)]
    linarith

theorem dyadicHat_mem_unit (j k : ℕ) (x : ℝ) : dyadicHat j k x ∈ Icc 0 1 := by
  unfold dyadicHat
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg (dyadicCoord j k x - 1 / 2)])⟩

theorem dyadicLayer_on_cell (c : ℕ → ℕ → ℝ) {j k : ℕ} {x : ℝ}
    (hk : k < 2 ^ j) (hx : dyadicCoord j k x ∈ Icc 0 1) :
    dyadicLayer c j x = c j k * dyadicHat j k x := by
  unfold dyadicLayer
  refine Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk) ?_
  intro i _ hne
  have hi : i + 1 ≤ k ∨ k + 1 ≤ i := by omega
  have hzero : dyadicHat j i x = 0 := by
    apply dyadicHat_eq_zero_of_coord
    rcases hi with hi | hi
    · right
      have hl : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
      have h := hx.1
      unfold dyadicCoord at h ⊢
      linarith
    · left
      have hl : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi
      have h := hx.2
      unfold dyadicCoord at h ⊢
      linarith
  simp [hzero]

theorem dyadicLayer_node_eq_zero (c : ℕ → ℕ → ℝ) {i j : ℕ}
    (hij : i ≤ j) (k : ℕ) : dyadicLayer c j (dyadicNode i k) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hgrid : dyadicNode (i + d) (k * 2 ^ d) = dyadicNode i k := by
    simp only [dyadicNode, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  unfold dyadicLayer
  apply Finset.sum_eq_zero
  intro l _
  suffices dyadicHat (i + d) l (dyadicNode i k) = 0 by simp [this]
  apply dyadicHat_eq_zero_of_coord
  rw [← hgrid, dyadicCoord_node]
  by_cases h : k * 2 ^ d ≤ l
  · left
    exact sub_nonpos.mpr (by exact_mod_cast h)
  · right
    have hh : l + 1 ≤ k * 2 ^ d := by omega
    have hc : (l : ℝ) + 1 ≤ ((k * 2 ^ d : ℕ) : ℝ) := by exact_mod_cast hh
    linarith

theorem dyadicPartial_succ (v w : ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) :
    dyadicPartial v w c (n + 1) x = dyadicPartial v w c n x + dyadicLayer c n x := by
  simp only [dyadicPartial, Finset.sum_range_succ, add_assoc]

theorem dyadicPartial_node_stable (v w : ℝ) (c : ℕ → ℕ → ℝ) {i n : ℕ}
    (hin : i ≤ n) (k : ℕ) :
    dyadicPartial v w c n (dyadicNode i k) = dyadicPartial v w c i (dyadicNode i k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hin
  clear hin
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show i + d.succ = i + d + 1 by omega, dyadicPartial_succ, ih,
      dyadicLayer_node_eq_zero c (by omega : i ≤ i + d) k, add_zero]

theorem continuous_dyadicHat (j k : ℕ) : Continuous (dyadicHat j k) := by
  unfold dyadicHat dyadicCoord
  fun_prop

theorem continuous_dyadicLayer (c : ℕ → ℕ → ℝ) (j : ℕ) : Continuous (dyadicLayer c j) := by
  unfold dyadicLayer
  exact continuous_finset_sum _ (fun k _ => continuous_const.mul (continuous_dyadicHat j k))

theorem continuous_dyadicPartial (v w : ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ) :
    Continuous (dyadicPartial v w c n) := by
  unfold dyadicPartial dyadicBlend
  exact (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).add
    (continuous_finset_sum _ fun j _ => continuous_dyadicLayer c j)

end MathLibrary.Analysis
