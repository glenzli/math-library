import MathLibrary.ComplexAnalysis.WeierstrassElementaryFactors
import Mathlib.Analysis.Complex.ExponentialBounds

namespace MathLibrary.ComplexAnalysis
open Complex Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Math Workspace anchor: h-5e891ad61f00fb65 -/
def weierstrassLogTail (p : ℕ) (w : ℂ) : ℂ :=
  - ∑' n : ℕ, w^(n+(p+1)) / ((n+(p+1):ℕ):ℂ)

private theorem elementaryExponent_range (p : ℕ) (w : ℂ) :
    (∑ j ∈ Finset.range (p+1), w^j / (j:ℂ)) =
      weierstrassElementaryExponent p w := by
  induction p with
  | zero => simp [weierstrassElementaryExponent]
  | succ p ih =>
    rw [Finset.sum_range_succ,ih]
    unfold weierstrassElementaryExponent
    rw [Finset.sum_range_succ]
    simp [Nat.cast_succ]

private theorem logTaylor_neg_eq_elementaryExponent (p : ℕ) (w : ℂ) :
    Complex.logTaylor (p+1) (-w) = -weierstrassElementaryExponent p w := by
  unfold Complex.logTaylor
  rw [← elementaryExponent_range, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hs : (-1:ℂ)^(j+1) * (-w)^j = -w^j := by
    rw [neg_pow w, ← mul_assoc, ← pow_add]
    have he : j+1+j=2*j+1 := by omega
    rw [he,pow_add,pow_mul]
    norm_num
  rw [hs,neg_div]

/-- Math Workspace anchor: h-5e891ad61f00fb65 -/
theorem weierstrassLogTail_eq {p : ℕ} {w : ℂ} (hw : ‖w‖<1) :
    weierstrassLogTail p w = Complex.log (1-w) + weierstrassElementaryExponent p w := by
  have h := (hasSum_nat_add_iff' (p+1)).mpr (Complex.hasSum_taylorSeries_neg_log hw)
  have hsum : HasSum (fun n : ℕ => w^(n+(p+1))/((n+(p+1):ℕ):ℂ))
      (-Complex.log (1-w) - weierstrassElementaryExponent p w) := by
    simpa only [elementaryExponent_range] using h
  rw [weierstrassLogTail, hsum.tsum_eq]
  ring

/-- Math Workspace anchor: h-5e891ad61f00fb65 -/
theorem weierstrassElementaryFactor_exp_logTail {p : ℕ} {w : ℂ} (hw : ‖w‖<1) :
    weierstrassElementaryFactor p w = Complex.exp (weierstrassLogTail p w) := by
  rw [weierstrassLogTail_eq hw,Complex.exp_add,weierstrassElementaryFactor]
  have h : 1-w ≠ 0 := by
    have h := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
      (by simpa using hw : ‖-w‖<1))
    simpa [sub_eq_add_neg] using h
  rw [Complex.exp_log h]

/-- Math Workspace anchor: h-5e891ad61f00fb65 -/
theorem weierstrassLogTail_bound {p : ℕ} {w : ℂ} (hw : ‖w‖≤1/2) :
    ‖weierstrassLogTail p w‖ ≤ 2*‖w‖^(p+1)/(p+1:ℝ) := by
  have hw1 : ‖w‖<1 := hw.trans_lt (by norm_num)
  have hb := Complex.norm_log_sub_logTaylor_le p (z:=-w) (by simpa using hw1)
  rw [logTaylor_neg_eq_elementaryExponent,sub_neg_eq_add,← sub_eq_add_neg, norm_neg,
    ← weierstrassLogTail_eq hw1] at hb
  have hi : (1-‖w‖)⁻¹≤2 := by
    rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr hw1)]
    linarith
  exact hb.trans (by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hi (by positivity))

/-- Math Workspace anchor: h-5e891ad61f00fb65 -/
theorem weierstrassLogTail_norm_le_one {p : ℕ} {w : ℂ} (hw : ‖w‖≤1/2) :
    ‖weierstrassLogTail p w‖≤1 := by
  have hp : ‖w‖^(p+1) ≤ ‖w‖ := by
    rw [pow_succ]
    calc
      _ ≤ 1*‖w‖ := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (norm_nonneg w) (hw.trans (by norm_num))) (norm_nonneg w)
      _ = _ := one_mul _
  refine (weierstrassLogTail_bound hw).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hp0 : (0:ℝ)≤p := by positivity
  nlinarith

/-- Math Workspace anchor: h-5e891ad61f00fb65 -/
theorem weierstrassElementaryFactor_remainder_bound {p : ℕ} {w : ℂ} (hw : ‖w‖≤1/2) :
    ‖weierstrassElementaryFactor p w - 1‖ ≤
      (2*Real.exp 1)/(p+1:ℝ)*‖w‖^(p+1) := by
  rw [weierstrassElementaryFactor_exp_logTail (hw.trans_lt (by norm_num))]
  calc
    _ ≤ 2*‖weierstrassLogTail p w‖ :=
      Complex.norm_exp_sub_one_le (weierstrassLogTail_norm_le_one hw)
    _ ≤ Real.exp 1 * ‖weierstrassLogTail p w‖ :=
      mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (norm_nonneg _)
    _ ≤ Real.exp 1 * (2*‖w‖^(p+1)/(p+1:ℝ)) :=
      mul_le_mul_of_nonneg_left (weierstrassLogTail_bound hw) (Real.exp_pos _).le
    _ = _ := by ring

end
end MathLibrary.ComplexAnalysis
