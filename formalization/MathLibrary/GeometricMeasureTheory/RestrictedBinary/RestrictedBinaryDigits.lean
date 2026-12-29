import Mathlib.Analysis.Real.OfDigits
import Mathlib.Order.Interval.Finset.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set
open scoped Topology

/-- Lean index i represents the positive position i+1. At a forbidden
position the actual binary digit is zero.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
def restrictedBinarySequences (S : Set ℕ) : Set (ℕ → Fin 2) :=
  {a | ∀ i : ℕ, i + 1 ∉ S → a i = 0}

/-- Reals represented by the allowed binary sequences.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
def restrictedBinarySet (S : Set ℕ) : Set ℝ :=
  Real.ofDigits '' restrictedBinarySequences S

/-- Membership uses the original weighted series over the positive digit
positions.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem mem_restrictedBinarySet_iff {S : Set ℕ} {x : ℝ} :
    x ∈ restrictedBinarySet S ↔
      ∃ a : ℕ → Fin 2, (∀ i : ℕ, i + 1 ∉ S → a i = 0) ∧
        x = ∑' i, ((a i).val : ℝ) / (2 : ℝ)^(i + 1) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp only [Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv, Nat.cast_ofNat]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp only [Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv, Nat.cast_ofNat]⟩

private theorem binary_ofDigits_lt_one_of_zero {a : ℕ → Fin 2} {j : ℕ} (hj : a j = 0) :
    Real.ofDigits a < 1 := by
  rw [← Real.ofDigits_const_last_eq_one 1]
  have hLe (i : ℕ) :
      Real.ofDigitsTerm a i ≤ Real.ofDigitsTerm (fun _ : ℕ => Fin.last 1) i := by
    have hDigit : (a i).val ≤ (Fin.last 1).val := by
      simp only [Fin.val_last]
      exact Nat.le_of_lt_succ (a i).isLt
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hDigit) (by positivity)
  have hLt : Real.ofDigitsTerm a j < Real.ofDigitsTerm (fun _ : ℕ => Fin.last 1) j := by
    have hDigit : (a j).val < (Fin.last 1).val := by simp [hj]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hDigit) (by positivity)
  exact Summable.tsum_lt_tsum hLe hLt Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm

private theorem restrictedBinary_shift_value_lt_one {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite)
    {a : ℕ → Fin 2} (ha : a ∈ restrictedBinarySequences S) (k : ℕ) :
    Real.ofDigits (fun i => a (i + k)) < 1 := by
  obtain ⟨j, hj, hkj⟩ := hS.exists_gt k
  let i := j - (k + 1)
  have hIdx : i + k + 1 = j := by dsimp only [i]; omega
  have hZero : (fun i => a (i + k)) i = 0 := ha _ (hIdx.symm ▸ hj.2)
  exact binary_ofDigits_lt_one_of_zero hZero

/-- An omitted positive position strictly beyond the prefix makes the
weighted series tail strictly smaller than the dyadic scale.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinary_tail_nonneg_lt {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite)
    {a : ℕ → Fin 2} (ha : a ∈ restrictedBinarySequences S) (k : ℕ) :
    0 ≤ (∑' i, Real.ofDigitsTerm a (i + k)) ∧
      (∑' i, Real.ofDigitsTerm a (i + k)) < ((2 : ℝ)^k)⁻¹ := by
  have hTail :
      (∑' i, Real.ofDigitsTerm a (i + k)) = ((2 : ℝ)^k)⁻¹ * Real.ofDigits (fun i => a (i + k)) := by
    have hSplit := Real.ofDigits_eq_sum_add_ofDigits a k
    exact add_left_cancel ((Real.summable_ofDigitsTerm (digits := a)).sum_add_tsum_nat_add k |>.trans hSplit)
  rw [hTail]
  have hPow : 0 < ((2 : ℝ)^k)⁻¹ := by positivity
  exact ⟨mul_nonneg hPow.le (Real.ofDigits_nonneg _), mul_lt_of_lt_one_right hPow
    (restrictedBinary_shift_value_lt_one hS ha k)⟩

/-- Zero belongs to the set and the entire set lies in the half-open unit
interval.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinarySet_nonempty_subset_Ico {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite) :
    (restrictedBinarySet S).Nonempty ∧ restrictedBinarySet S ⊆ Ico 0 1 := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    simp [Real.ofDigits, Real.ofDigitsTerm]
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨Real.ofDigits_nonneg _, ?_⟩
    simpa only [Nat.add_zero] using restrictedBinary_shift_value_lt_one hS ha 0

/-- Agreement of the first k digits controls the distance between the actual
real series.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinary_distance_le_of_prefix_eq {a b : ℕ → Fin 2} {k : ℕ}
    (h : ∀ i < k, a i = b i) : |Real.ofDigits a - Real.ofDigits b| ≤ ((2 : ℝ)^k)⁻¹ :=
  Real.abs_ofDigits_sub_ofDigits_le h

/-- The allowed digit sequences form a closed subset of the compact product
of two-point digit spaces, and the actual series map is continuous.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem isCompact_restrictedBinarySet (S : Set ℕ) : IsCompact (restrictedBinarySet S) := by
  have hEq : restrictedBinarySequences S =
      ⋂ i : {i : ℕ // i + 1 ∉ S}, {a : ℕ → Fin 2 | a i.val = 0} := by
    ext a
    simp only [restrictedBinarySequences, mem_setOf_eq, mem_iInter]
    constructor
    · intro h i
      exact h i.val i.property
    · intro h i hi
      exact h ⟨i, hi⟩
  have hClosed : IsClosed (restrictedBinarySequences S) := by
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.val)
  exact hClosed.isCompact.image Real.continuous_ofDigits

end MathLibrary.GeometricMeasureTheory
