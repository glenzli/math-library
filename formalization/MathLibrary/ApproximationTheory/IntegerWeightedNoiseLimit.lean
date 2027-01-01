import MathLibrary.ApproximationTheory.IntegerWeightedCountAsymptotic
import MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
import MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
import Mathlib.Analysis.Normed.Group.Tannery

namespace MathLibrary.ApproximationTheory.IntegerWeightedNoiseLimit
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedCountGrowth
open MathLibrary.ApproximationTheory.IntegerWeightedCountAsymptotic
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open Set Function Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

def iShiftB {d : ℕ} (w : Fin d → ℕ) (L t : ℕ) : ℝ :=
  if t ≤ L then iB w (L - t) / (L : ℝ) ^ (d - 1) else 0

def iLimit {d : ℕ} (w : Fin d → ℕ) : ℝ :=
  iK w * ∑' t : ℕ, |iCoeff w t|

theorem i_count_limit {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    Tendsto (fun L : ℕ => iB w L / (L : ℝ) ^ (d - 1)) atTop (𝓝 (iK w)) := by
  by_cases h : 2 ≤ d
  · exact i_B_asymptotic_limit h w hw hg
  · have he : d = 1 := by omega
    subst d
    exact i_dim_one_limit hw hg

theorem i_shift_ratio_limit (t : ℕ) :
    Tendsto (fun L : ℕ => ((L - t : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
  have H : Tendsto (fun L : ℕ => 1 - (t : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (t + 1)] with L hL
  have he : t ≤ L := by omega
  have hL0 : (L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < L by omega))
  rw [Nat.cast_sub he, sub_div, div_self hL0]

/-- Math Workspace anchor: h-9679aae9d9cc73d9 -/
theorem i_B_shift_limit {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) (t : ℕ) :
    Tendsto (fun L : ℕ => iB w (L - t) / (L : ℝ) ^ (d - 1)) atTop (𝓝 (iK w)) := by
  have h0 : Tendsto (fun L : ℕ => iB w (L - t) / ((L - t : ℕ) : ℝ) ^ (d - 1))
      atTop (𝓝 (iK w)) := (i_count_limit hd w hw hg).comp (tendsto_sub_atTop_nat t)
  have H : Tendsto (fun L : ℕ => iB w (L - t) / ((L - t : ℕ) : ℝ) ^ (d - 1) *
      (((L - t : ℕ) : ℝ) / (L : ℝ)) ^ (d - 1)) atTop (𝓝 (iK w)) := by
    simpa only [one_pow, mul_one] using h0.mul ((i_shift_ratio_limit t).pow (d - 1))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (t + 1)] with L hL
  have hL0 : ((L - t : ℕ) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < L - t by omega))
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ hL0)]

theorem i_shift_B_limit {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) (t : ℕ) :
    Tendsto (fun L : ℕ => iShiftB w L t) atTop (𝓝 (iK w)) := by
  apply (i_B_shift_limit hd w hw hg t).congr'
  filter_upwards [eventually_ge_atTop t] with L hL
  rw [iShiftB, if_pos hL]

theorem i_shift_B_nonneg {d : ℕ} (w : Fin d → ℕ) (L t : ℕ) : 0 ≤ iShiftB w L t := by
  unfold iShiftB
  split_ifs
  · exact div_nonneg (i_B_nonneg w (L - t)) (by positivity)
  · exact le_rfl

theorem i_shift_B_bound {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (L t : ℕ) (hL : 1 ≤ L) : iShiftB w L t ≤ (2 : ℝ) ^ (d - 1) := by
  unfold iShiftB
  split_ifs
  · have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    have hLpos : 0 < (L : ℝ) := by linarith
    apply (div_le_iff₀ (pow_pos hLpos _)).mpr
    have hs : ((L - t : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L t
    calc
      _ ≤ (((L - t : ℕ) : ℝ) + 1) ^ (d - 1) := i_B_growth_upper hd hw (L - t)
      _ ≤ (2 * (L : ℝ)) ^ (d - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by rw [mul_pow]
  · positivity

theorem i_coeff_abs_sum_ge_one {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    1 ≤ ∑' t : ℕ, |iCoeff w t| := by
  have H : ∑ t ∈ ({0} : Finset ℕ), |iCoeff w t| ≤ ∑' t : ℕ, |iCoeff w t| :=
    (i_abs_summable hd hw).sum_le_tsum _ (fun t _ => abs_nonneg _)
  simpa [i_coeff_zero hw] using H

theorem i_limit_positive {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    0 < iLimit w :=
  mul_pos (i_K_positive hw) (lt_of_lt_of_le zero_lt_one (i_coeff_abs_sum_ge_one hd hw))

theorem i_T_tsum {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (L : ℕ) :
    (∑' t : ℕ, iShiftB w L t * |iCoeff w t|) = iT w L / (L : ℝ) ^ (d - 1) := by
  rw [tsum_eq_sum (s := Finset.range (L + 1)) (fun t ht => by
    have h : ¬ t ≤ L := fun h => ht (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
    rw [iShiftB, if_neg h, zero_mul]), i_T_reverse hw, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [iShiftB, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  ring

/-- Math Workspace anchor: h-9679aae9d9cc73d9 -/
theorem i_T_limit {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    Tendsto (fun L : ℕ => iT w L / (L : ℝ) ^ (d - 1)) atTop (𝓝 (iLimit w)) := by
  have H := tendsto_tsum_of_dominated_convergence
    (f := fun L t : ℕ => iShiftB w L t * |iCoeff w t|)
    (g := fun t : ℕ => iK w * |iCoeff w t|)
    (bound := fun t : ℕ => (2 : ℝ) ^ (d - 1) * |iCoeff w t|)
    ((i_abs_summable hd hw).mul_left ((2 : ℝ) ^ (d - 1)))
    (fun t => (i_shift_B_limit hd w hw hg t).mul_const |iCoeff w t|)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (i_shift_B_nonneg w L t) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (i_shift_B_bound hd hw L t hL) (abs_nonneg _))
  have hsum : (∑' t : ℕ, iK w * |iCoeff w t|) = iLimit w := by rw [tsum_mul_left, iLimit]
  rw [hsum] at H
  exact H.congr' (Eventually.of_forall (i_T_tsum hw))

/-- Math Workspace anchor: h-9679aae9d9cc73d9 -/
theorem i_T_equiv {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    (fun L : ℕ => iT w L) ~[atTop] (fun L : ℕ => iLimit w * (L : ℝ) ^ (d - 1)) := by
  have hp := i_limit_positive hd hw
  have hz : ∀ᶠ L : ℕ in atTop, iLimit w * (L : ℝ) ^ (d - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact (mul_pos hp (pow_pos (by exact_mod_cast (show 0 < L by omega)) _)).ne'
  rw [isEquivalent_iff_tendsto_one hz]
  have H : Tendsto (fun L : ℕ => (iT w L / (L : ℝ) ^ (d - 1)) / iLimit w) atTop (𝓝 1) := by
    simpa [hp.ne'] using (i_T_limit hd w hw hg).div_const (iLimit w)
  exact H.congr' (Eventually.of_forall (fun L => by simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev]; ring))

/-- Math Workspace anchor: h-9679aae9d9cc73d9 -/
theorem integer_weighted_noise_limit_complete {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    (∀ L : ℕ, ∀ f : (Fin d → ℝ) → ℂ, ∀ δ : ℝ, 0 ≤ δ →
      (∀ x : Fin d → ℝ, |iRealNoise w L δ x| = δ) ∧
      ‖iRule w L (fun x => f x + (iRealNoise w L δ x : ℂ)) - iRule w L f‖ = δ * iT w L) ∧
    (∀ L : ℕ, iT w L = ∑ t ∈ Finset.range (L + 1), iB w (L - t) * |iCoeff w t|) ∧
    (∀ L t : ℕ, L < t → iShiftB w L t = 0) ∧
    (∀ L t : ℕ, 1 ≤ L → 0 ≤ iShiftB w L t ∧ iShiftB w L t ≤ (2 : ℝ) ^ (d - 1)) ∧
    (∀ t : ℕ, Tendsto (fun L : ℕ => iB w (L - t) / (L : ℝ) ^ (d - 1)) atTop (𝓝 (iK w))) ∧
    Summable (fun t : ℕ => (2 : ℝ) ^ (d - 1) * |iCoeff w t|) ∧
    (∀ L : ℕ, (∑' t : ℕ, iShiftB w L t * |iCoeff w t|) = iT w L / (L : ℝ) ^ (d - 1)) ∧
    iCoeff w 0 = 1 ∧
    1 ≤ (∑' t : ℕ, |iCoeff w t|) ∧
    0 < iLimit w ∧
    Tendsto (fun L : ℕ => iT w L / (L : ℝ) ^ (d - 1)) atTop (𝓝 (iK w * ∑' t : ℕ, |iCoeff w t|)) ∧
    ((fun L : ℕ => iT w L) ~[atTop] (fun L : ℕ => iLimit w * (L : ℝ) ^ (d - 1))) := by
  exact ⟨fun L f δ hδ => ⟨i_noise_sign w L hδ, i_noise_attained w L f hδ⟩,
    i_T_reverse hw, fun _ _ h => if_neg (not_le.mpr h),
    fun L t h => ⟨i_shift_B_nonneg w L t, i_shift_B_bound hd hw L t h⟩,
    i_B_shift_limit hd w hw hg,
    (i_abs_summable hd hw).mul_left _, i_T_tsum hw,
    i_coeff_zero hw, i_coeff_abs_sum_ge_one hd hw, i_limit_positive hd hw, i_T_limit hd w hw hg,
    i_T_equiv hd w hw hg⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedNoiseLimit
