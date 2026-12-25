import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The even flat cutoff

The cutoff uses the two unscaled arguments of `expNegInvGlue` in the source
formula. The plateau includes ±1/2, and the zero region includes ±1.
-/

namespace MathLibrary.Analysis

open Set

/-- The even cutoff with plateau `[-1/2, 1/2]` and zero values outside `(-1, 1)`. -/
noncomputable def smoothFlatCutoff (t : ℝ) : ℝ :=
  expNegInvGlue (1 - t ^ 2) /
    (expNegInvGlue (1 - t ^ 2) + expNegInvGlue (t ^ 2 - 1 / 4))

theorem smoothFlatCutoff_denom_pos (t : ℝ) :
    0 < expNegInvGlue (1 - t ^ 2) + expNegInvGlue (t ^ 2 - 1 / 4) := by
  rcases lt_or_ge 0 (1 - t ^ 2) with h | h
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos h) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))

theorem smoothFlatCutoff_even : Function.Even smoothFlatCutoff := by
  intro t
  simp only [smoothFlatCutoff, neg_sq]

theorem smoothFlatCutoff_eq_one_iff (t : ℝ) : smoothFlatCutoff t = 1 ↔ |t| ≤ 1 / 2 := by
  rw [smoothFlatCutoff, (div_eq_one_iff_eq (smoothFlatCutoff_denom_pos t).ne')]
  have hSquare : t ^ 2 ≤ (1 / 4 : ℝ) ↔ |t| ≤ 1 / 2 := by
    rw [← sq_abs t, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact sq_le_sq₀ (abs_nonneg t) (by norm_num)
  constructor
  · intro h
    have hz : expNegInvGlue (t ^ 2 - 1 / 4) = 0 := by linarith
    exact hSquare.mp (sub_nonpos.mp (expNegInvGlue.zero_iff_nonpos.mp hz))
  · intro h
    rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hSquare.mpr h)), add_zero]

theorem smoothFlatCutoff_eq_zero_iff (t : ℝ) : smoothFlatCutoff t = 0 ↔ 1 ≤ |t| := by
  simp only [smoothFlatCutoff, div_eq_zero_iff, (smoothFlatCutoff_denom_pos t).ne', or_false,
    expNegInvGlue.zero_iff_nonpos, sub_nonpos, one_le_sq_iff_one_le_abs]

theorem smoothFlatCutoff_contDiff {n : ℕ∞} : ContDiff ℝ n smoothFlatCutoff := by
  have hSquare : ContDiff ℝ n (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
  have hA : ContDiff ℝ n (fun t : ℝ => expNegInvGlue (1 - t ^ 2)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub hSquare)
  have hB : ContDiff ℝ n (fun t : ℝ => expNegInvGlue (t ^ 2 - 1 / 4)) :=
    expNegInvGlue.contDiff.comp (hSquare.sub contDiff_const)
  exact hA.div (hA.add hB) (fun t => (smoothFlatCutoff_denom_pos t).ne')

private theorem iteratedDeriv_cutoff_on_closure (n : ℕ) {s : Set ℝ} {c t : ℝ}
    (hs : IsOpen s) (h : EqOn smoothFlatCutoff (fun _ => c) s) (ht : t ∈ closure s) :
    iteratedDeriv n smoothFlatCutoff t = if n = 0 then c else 0 := by
  have hSmooth := smoothFlatCutoff_contDiff.continuous_iteratedDeriv' n
  have hConst : Continuous (iteratedDeriv n (fun _ : ℝ => c)) :=
    (contDiff_const : ContDiff ℝ n (fun _ : ℝ => c)).continuous_iteratedDeriv' n
  exact (((h.iteratedDeriv_of_isOpen hs n).closure hSmooth hConst) ht).trans iteratedDeriv_const

/-- Every positive-order derivative vanishes on the closed unit plateau. -/
theorem iteratedDeriv_smoothFlatCutoff_eq_zero_of_abs_le_half {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : |t| ≤ 1 / 2) : iteratedDeriv n smoothFlatCutoff t = 0 := by
  have hEq : EqOn smoothFlatCutoff (fun _ => 1) (Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) :=
    fun x hx => (smoothFlatCutoff_eq_one_iff x).mpr (abs_lt.mpr hx).le
  have htClosure : t ∈ closure (Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) := by
    rw [closure_Ioo (by norm_num)]
    exact abs_le.mp ht
  simpa only [if_neg hn.ne'] using iteratedDeriv_cutoff_on_closure n isOpen_Ioo hEq htClosure

/-- All derivatives, including order zero, vanish on the closed exterior. -/
theorem iteratedDeriv_smoothFlatCutoff_eq_zero_of_one_le_abs (n : ℕ) {t : ℝ}
    (ht : 1 ≤ |t|) : iteratedDeriv n smoothFlatCutoff t = 0 := by
  rcases le_total 0 t with h | h
  · have hEq : EqOn smoothFlatCutoff (fun _ => 0) (Ioi (1 : ℝ)) := by
      intro x hx
      exact (smoothFlatCutoff_eq_zero_iff x).mpr (hx.le.trans (le_abs_self x))
    have htClosure : t ∈ closure (Ioi (1 : ℝ)) := by
      rw [closure_Ioi]
      simpa only [abs_of_nonneg h] using ht
    simpa only [ite_self] using iteratedDeriv_cutoff_on_closure n isOpen_Ioi hEq htClosure
  · have hEq : EqOn smoothFlatCutoff (fun _ => 0) (Iio (-1 : ℝ)) := by
      intro x hx
      have hx' : x < -1 := hx
      exact (smoothFlatCutoff_eq_zero_iff x).mpr (by linarith [neg_le_abs x])
    have htClosure : t ∈ closure (Iio (-1 : ℝ)) := by
      rw [closure_Iio]
      rw [abs_of_nonpos h] at ht
      exact (le_neg.mp ht)
    simpa only [ite_self] using iteratedDeriv_cutoff_on_closure n isOpen_Iio hEq htClosure

end MathLibrary.Analysis
