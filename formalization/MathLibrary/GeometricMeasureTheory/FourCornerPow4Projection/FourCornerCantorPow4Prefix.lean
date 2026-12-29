import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorCode

/-! # Exact separation of the base-four prefix from the Cantor tail -/

open Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

private noncomputable def fourCornerPrefixValue (k : ℕ) (w : Fin k → Bool) : ℝ :=
  ∑ i : Fin k, (if w i then (3 : ℝ) else 0) * (4 : ℝ) ^ (k - 1 - (i : ℕ))

/-- The values of length-k base-four words with digits restricted to 0 and 3. -/
noncomputable def fourCornerPrefixValues (k : ℕ) : Set ℝ :=
  range (fourCornerPrefixValue k)

theorem four_corner_prefix_values_finite (k : ℕ) : (fourCornerPrefixValues k).Finite :=
  finite_range _

theorem four_corner_prefix_values_zero : fourCornerPrefixValues 0 = ({0} : Set ℝ) := by
  simp [fourCornerPrefixValues, fourCornerPrefixValue]

private theorem four_corner_code_scaled (k : ℕ) (bits : ℕ → Bool) :
    (4 : ℝ) ^ k * retentionCantorCode (1 / 4 : ℝ) bits =
      fourCornerPrefixValue k (fun i => bits i) +
        retentionCantorCode (1 / 4 : ℝ) (fun j => bits (j + k)) := by
  induction k generalizing bits with
  | zero => simp [fourCornerPrefixValue]
  | succ k ih =>
    have hDigit : (4 : ℝ) * cond (bits 0) (1 - (1 / 4 : ℝ)) 0 =
        if bits 0 then (3 : ℝ) else 0 := by
      cases bits 0 <;> norm_num
    have hPrefix : fourCornerPrefixValue (k + 1) (fun i => bits i) =
        (if bits 0 then (3 : ℝ) else 0) * (4 : ℝ) ^ k +
          fourCornerPrefixValue k (fun i => bits (i.val + 1)) := by
      unfold fourCornerPrefixValue
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hExp : k - (i.val + 1) = k - 1 - i.val := by omega
      exact congrArg (fun e : ℕ =>
        (if bits (i.val + 1) then (3 : ℝ) else 0) * (4 : ℝ) ^ e) hExp
    calc
      _ = (if bits 0 then (3 : ℝ) else 0) * (4 : ℝ) ^ k +
          (4 : ℝ) ^ k * retentionCantorCode (1 / 4 : ℝ) (fun j => bits (j + 1)) := by
        rw [retentionCantorCode_head (by norm_num) (by norm_num), pow_succ, ← hDigit]
        ring
      _ = _ := by
        rw [ih (fun j => bits (j + 1)), hPrefix]
        simp only [add_assoc]

/-- Scaling the literal base-four Cantor set by 4^k separates its finite
prefix and its full Cantor tail. Any prefix can be joined to any tail. -/
theorem four_corner_pow4_smul_eq_prefix_add (k : ℕ) :
    ((4 : ℝ) ^ k) • fourCornerCantorSet = fourCornerPrefixValues k + fourCornerCantorSet := by
  have hC : fourCornerCantorSet = range (retentionCantorCode (1 / 4 : ℝ)) :=
    four_corner_cantor_set_eq_retention.trans
      (range_retentionCantorCode_eq_retentionCantorSet (by norm_num) (by norm_num)).symm
  rw [hC]
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨bits, rfl⟩, rfl⟩ := mem_smul_set.mp hx
    refine Set.mem_add.mpr ⟨_, ⟨fun i => bits i, rfl⟩, _, ⟨fun j => bits (j + k), rfl⟩, ?_⟩
    simpa only [smul_eq_mul] using (four_corner_code_scaled k bits).symm
  · intro hx
    obtain ⟨_, ⟨word, rfl⟩, _, ⟨tail, rfl⟩, rfl⟩ := Set.mem_add.mp hx
    let bits (j : ℕ) : Bool := if hj : j < k then word ⟨j, hj⟩ else tail (j - k)
    have hWord : (fun i : Fin k => bits i) = word := by
      funext i
      simp only [bits, dif_pos i.isLt]
    have hTail : (fun j => bits (j + k)) = tail := by
      funext j
      have hNot : ¬ j + k < k := by omega
      simp only [bits, dif_neg hNot, Nat.add_sub_cancel]
    refine mem_smul_set.mpr ⟨_, ⟨bits, rfl⟩, ?_⟩
    rw [smul_eq_mul, four_corner_code_scaled k bits, hWord, hTail]

end MathLibrary.GeometricMeasureTheory
