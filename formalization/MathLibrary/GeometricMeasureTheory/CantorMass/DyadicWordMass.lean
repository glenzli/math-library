import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

private theorem bool_toNat_le_one (b : Bool) : Bool.toNat b ≤ 1 := by
  cases b <;> decide

private theorem bool_toNat_injective : Function.Injective Bool.toNat := by
  intro a b
  cases a <;> cases b <;> simp [Bool.toNat]

/-- The exact level index in the dyadic partition of the half-open unit interval. -/
noncomputable def cantorDyadicIndex (u : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ n * u⌋₊

/-- Binary digits selected by Mathlib's floor convention, with zero-based indices. -/
noncomputable def cantorDyadicBits (u : ℝ) (i : ℕ) : Bool :=
  decide ((Real.digits u 2 i).val = 1)

private theorem toNat_cantorDyadicBits (u : ℝ) (i : ℕ) :
    Bool.toNat (cantorDyadicBits u i) = cantorDyadicIndex u (i + 1) % 2 := by
  have h : (Real.digits u 2 i).val = cantorDyadicIndex u (i + 1) % 2 := by
    simp [Real.digits, cantorDyadicIndex, mul_comm]
  unfold Bool.toNat cantorDyadicBits
  rw [h]
  have hMod := Nat.mod_lt (cantorDyadicIndex u (i + 1)) (by decide : 0 < 2)
  by_cases hm : cantorDyadicIndex u (i + 1) % 2 = 1
  · simp [hm]
  · have hz : cantorDyadicIndex u (i + 1) % 2 = 0 := by omega
    simp [hz]

/-- The selected bit is exactly the new level index minus twice its parent.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem cantorDyadicIndex_succ (u : ℝ) (i : ℕ) :
    cantorDyadicIndex u (i + 1) =
      2 * cantorDyadicIndex u i + Bool.toNat (cantorDyadicBits u i) := by
  have hDiv : cantorDyadicIndex u (i + 1) / 2 = cantorDyadicIndex u i := by
    unfold cantorDyadicIndex
    rw [pow_succ, mul_right_comm, mul_comm ((2 : ℝ) ^ i * u)]
    exact Nat.cast_mul_floor_div_cancel (a := (2 : ℝ) ^ i * u) (by decide : 2 ≠ 0)
  rw [toNat_cantorDyadicBits, ← hDiv]
  exact (Nat.div_add_mod (cantorDyadicIndex u (i + 1)) 2).symm

/-- The map from a real parameter to its selected infinite bit sequence is Borel. -/
theorem measurable_cantorDyadicBits : Measurable cantorDyadicBits := by
  refine measurable_pi_lambda _ fun i => ?_
  have hEq (u : ℝ) : cantorDyadicBits u i =
      decide (cantorDyadicIndex u (i + 1) % 2 = 1) := by
    simp [cantorDyadicBits, Real.digits, cantorDyadicIndex, mul_comm]
  simp_rw [hEq]
  exact (measurable_of_countable (fun k : ℕ => decide (k % 2 = 1))).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

private def binaryPrefixValue (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * binaryPrefixValue f n + Bool.toNat (f n)

private theorem binaryPrefixValue_lt (f : ℕ → Bool) (n : ℕ) :
    binaryPrefixValue f n < 2 ^ n := by
  induction n with
  | zero => simp [binaryPrefixValue]
  | succ n ih =>
    rw [binaryPrefixValue, pow_succ]
    have h := bool_toNat_le_one (f n)
    omega

private theorem binaryPrefixValue_eq_iff {f g : ℕ → Bool} {n : ℕ} :
    binaryPrefixValue f n = binaryPrefixValue g n ↔ ∀ i < n, f i = g i := by
  induction n with
  | zero => simp [binaryPrefixValue]
  | succ n ih =>
    simp only [binaryPrefixValue]
    constructor
    · intro h
      have hf := bool_toNat_le_one (f n)
      have hg := bool_toNat_le_one (g n)
      have hParent : binaryPrefixValue f n = binaryPrefixValue g n := by omega
      have hDigit : Bool.toNat (f n) = Bool.toNat (g n) := by omega
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact ih.mp hParent _ hi'
      · exact bool_toNat_injective hDigit
    · intro h
      rw [ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem binaryPrefixValue_cantorDyadicBits {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (n : ℕ) : binaryPrefixValue (cantorDyadicBits u) n = cantorDyadicIndex u n := by
  induction n with
  | zero =>
    simp only [binaryPrefixValue, cantorDyadicIndex, pow_zero, one_mul]
    exact (Nat.floor_eq_zero.mpr hu.2).symm
  | succ n ih => rw [binaryPrefixValue, ih, cantorDyadicIndex_succ]

private def bitWordExtension (w : List Bool) (i : ℕ) : Bool := w[i]?.getD false

private theorem bitWordExtension_apply (w : List Bool) (i : Fin w.length) :
    bitWordExtension w i = w.get i := by
  simp [bitWordExtension, i.isLt]

/-- The integer represented by the finite binary word. -/
def dyadicWordCode (w : List Bool) : ℕ := binaryPrefixValue (bitWordExtension w) w.length

private theorem binaryPrefixValue_eq_sum (f : ℕ → Bool) (n : ℕ) :
    binaryPrefixValue f n =
      ∑ i ∈ Finset.range n, 2 ^ (n - 1 - i) * (f i).toNat := by
  induction n with
  | zero => simp [binaryPrefixValue]
  | succ n ih =>
    rw [binaryPrefixValue, ih, Finset.sum_range_succ, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil := Finset.mem_range.mp hi
    rw [show n - i = n - 1 - i + 1 by omega, pow_succ]
    ring

theorem dyadicWordCode_eq_sum (w : List Bool) :
    dyadicWordCode w =
      ∑ i ∈ Finset.range w.length, 2 ^ (w.length - 1 - i) * (w[i]?.getD false).toNat :=
  binaryPrefixValue_eq_sum (bitWordExtension w) w.length

/-- The half-open dyadic parameter interval whose binary prefix is the given word. -/
noncomputable def cantorDyadicWordInterval (w : List Bool) : Set ℝ :=
  Ico ((dyadicWordCode w : ℝ) / (2 : ℝ) ^ w.length)
    (((dyadicWordCode w : ℝ) + 1) / (2 : ℝ) ^ w.length)

private theorem cantorDyadicWordInterval_subset_unit (w : List Bool) :
    cantorDyadicWordInterval w ⊆ Ico (0 : ℝ) 1 := by
  intro u hu
  change (dyadicWordCode w : ℝ) / 2 ^ w.length ≤ u ∧
    u < ((dyadicWordCode w : ℝ) + 1) / 2 ^ w.length at hu
  have h := Nat.succ_le_of_lt (binaryPrefixValue_lt (bitWordExtension w) w.length)
  have h' : (dyadicWordCode w : ℝ) + 1 ≤ (2 : ℝ) ^ w.length := by
    exact_mod_cast h
  exact ⟨le_trans (by positivity) hu.1, hu.2.trans_le (div_le_one (by positivity) |>.mpr h')⟩

/-- On the half-open unit interval, the preimage of a prefix is precisely its dyadic interval.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem cantorDyadicBits_prefix_preimage (w : List Bool) :
    {u | ∀ i : Fin w.length, cantorDyadicBits u i = w.get i} ∩ Ico (0 : ℝ) 1 =
      cantorDyadicWordInterval w := by
  ext u
  have heq (hu : u ∈ Ico (0 : ℝ) 1) :
      (∀ i : Fin w.length, cantorDyadicBits u i = w.get i) ↔ u ∈ cantorDyadicWordInterval w := by
    have hPos : 0 < (2 : ℝ) ^ w.length := by positivity
    calc
      (∀ i : Fin w.length, cantorDyadicBits u i = w.get i) ↔
          ∀ i < w.length, cantorDyadicBits u i = bitWordExtension w i := by
        constructor
        · intro h i hi
          simpa only [bitWordExtension_apply w ⟨i, hi⟩] using h ⟨i, hi⟩
        · intro h i
          simpa only [bitWordExtension_apply w i] using h i i.isLt
      _ ↔ cantorDyadicIndex u w.length = dyadicWordCode w := by
        rw [← binaryPrefixValue_eq_iff, binaryPrefixValue_cantorDyadicBits hu]
        rfl
      _ ↔ u ∈ cantorDyadicWordInterval w := by
        unfold cantorDyadicIndex cantorDyadicWordInterval
        rw [Nat.floor_eq_iff (mul_nonneg hPos.le hu.1), mem_Ico,
          div_le_iff₀ hPos, lt_div_iff₀ hPos, mul_comm u]
  exact ⟨fun h => (heq h.2).1 h.1, fun h => ⟨(heq (cantorDyadicWordInterval_subset_unit w h)).2 h,
    cantorDyadicWordInterval_subset_unit w h⟩⟩

/-- The Lebesgue length of the half-open interval for a word of length n is 2 to the power -n.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem volume_cantorDyadicWordInterval (w : List Bool) :
    volume (cantorDyadicWordInterval w) = (1 / 2 : ℝ≥0∞) ^ w.length := by
  rw [cantorDyadicWordInterval, Real.volume_Ico, ← sub_div]
  simp only [add_sub_cancel_left]
  rw [one_div, ← inv_pow, ENNReal.ofReal_pow (by positivity)]
  have h : ENNReal.ofReal ((2 : ℝ)⁻¹) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num [one_div]
  rw [h]

end MathLibrary.GeometricMeasureTheory
