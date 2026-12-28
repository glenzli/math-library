import MathLibrary.Analysis.TakagiCriticalModulus.TakagiModulus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

/-- The tail of the actual Takagi series after level `m` is an exactly scaled copy. -/
theorem takagi_eq_prefix_add_scaled_tail (m : ℕ) (x : ℝ) :
    takagi x = (∑ j ∈ Finset.range m, takagiTerm j x) +
      takagiDyadicStep m * takagi ((2 : ℝ) ^ m * x) := by
  have hTerm (j : ℕ) : takagiTerm (j + m) x =
      takagiDyadicStep m * takagiTerm j ((2 : ℝ)^m * x) := by
    simp only [takagiTerm, takagiDyadicStep, pow_add, mul_assoc]
    ring
  have hSum := ((summable_takagiTerm x).sum_add_tsum_nat_add m).symm
  change takagi x = (∑ j ∈ Finset.range m, takagiTerm j x) + (∑' j, takagiTerm (j + m) x) at hSum
  simp_rw [hTerm] at hSum
  rw [(summable_takagiTerm _).tsum_mul_left] at hSum
  exact hSum

private theorem takagiDyadicStep_mul_of_le {m n : ℕ} (h : m ≤ n) :
    takagiDyadicStep m * takagiDyadicStep (n - m) = takagiDyadicStep n := by
  rw [takagiDyadicStep, takagiDyadicStep, takagiDyadicStep, ← pow_add, Nat.add_sub_of_le h]

private theorem takagiDyadicStep_eq_div_pow (n : ℕ) : takagiDyadicStep n = 1 / (2 : ℝ)^n := by
  simp [takagiDyadicStep]

private theorem takagi_at_abs_eq_self (x : ℝ) : takagi |x| = takagi x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, takagi_neg]

private theorem takagi_dyadic_increment_ge_of_abs_step (k : ℤ) {m n : ℕ} (hmn : m ≤ n)
    {t : ℝ} (ht : |t| = takagiDyadicStep n) :
    let x := (k : ℝ) / (2 : ℝ)^m
    ((n : ℝ) - 2 * (m : ℝ)) * takagiDyadicStep n ≤ takagi (x + t) - takagi x := by
  let x := (k : ℝ) / (2 : ℝ)^m
  change ((n : ℝ) - 2 * (m : ℝ)) * takagiDyadicStep n ≤ takagi (x + t) - takagi x
  have hScaleX : (2 : ℝ)^m * x = (k : ℝ) := by
    change (2 : ℝ)^m * ((k : ℝ) / (2 : ℝ)^m) = (k : ℝ)
    rw [← mul_div_assoc, mul_comm ((2 : ℝ)^m), mul_div_cancel_right₀ _ (by positivity)]
  have hScaleStep : (2 : ℝ)^m * takagiDyadicStep m = 1 := by
    rw [takagiDyadicStep_eq_div_pow, mul_one_div_cancel (by positivity : (2 : ℝ)^m ≠ 0)]
  have hScaledAbs : |(2 : ℝ)^m * t| = takagiDyadicStep (n - m) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^m), ht, ← takagiDyadicStep_mul_of_le hmn,
      ← mul_assoc, hScaleStep, one_mul]
  have hScaledTakagi : takagi ((2 : ℝ)^m * (x + t)) = (↑(n - m) : ℝ) * takagiDyadicStep (n - m) := by
    rw [mul_add, hScaleX, add_comm (k : ℝ), takagi_add_intCast, ← takagi_at_abs_eq_self ((2 : ℝ)^m * t),
      hScaledAbs, takagi_dyadicStep]
  have hTail : takagiDyadicStep m * takagi ((2 : ℝ)^m * (x + t)) =
      ((n : ℝ) - (m : ℝ)) * takagiDyadicStep n := by
    rw [hScaledTakagi, Nat.cast_sub hmn, ← takagiDyadicStep_mul_of_le hmn]
    ring
  have hBase : takagi x = ∑ j ∈ Finset.range m, takagiTerm j x := takagi_eq_sum_range_of_dyadic k m
  have hHead : -(m : ℝ) * takagiDyadicStep n ≤
      (∑ j ∈ Finset.range m, takagiTerm j (x + t)) - (∑ j ∈ Finset.range m, takagiTerm j x) := by
    rw [← Finset.sum_sub_distrib]
    calc
      -(m : ℝ) * takagiDyadicStep n = ∑ _j ∈ Finset.range m, -takagiDyadicStep n := by simp [neg_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have h := abs_takagiTerm_sub_le j (x + t) x
        rw [add_sub_cancel_left, ht] at h
        exact (abs_le.1 h).1
  calc
    ((n : ℝ) - 2 * (m : ℝ)) * takagiDyadicStep n =
        -(m : ℝ) * takagiDyadicStep n + ((n : ℝ) - (m : ℝ)) * takagiDyadicStep n := by ring
    _ ≤ ((∑ j ∈ Finset.range m, takagiTerm j (x + t)) -
        (∑ j ∈ Finset.range m, takagiTerm j x)) + ((n : ℝ) - (m : ℝ)) * takagiDyadicStep n :=
      add_le_add_left hHead _
    _ = takagi (x + t) - takagi x := by
      rw [takagi_eq_prefix_add_scaled_tail m (x + t), hBase, hTail]
      ring

/-- At a dyadic rational both increments at the next finer distance have the exact
textbook lower bound. The actual Takagi series here is defined on the real line.

Math Workspace anchor: h-ff1bd9da11c9d5fe
-/
theorem takagi_dyadic_increments_ge (k : ℤ) {m n : ℕ} (hmn : m < n) :
    let x := (k : ℝ) / (2 : ℝ)^m
    let h := takagiDyadicStep n
    ((n : ℝ) - 2 * (m : ℝ)) * h ≤ takagi (x + h) - takagi x ∧
      ((n : ℝ) - 2 * (m : ℝ)) * h ≤ takagi (x - h) - takagi x := by
  have hAbs : |takagiDyadicStep n| = takagiDyadicStep n := abs_of_pos (takagiDyadicStep_pos n)
  exact ⟨takagi_dyadic_increment_ge_of_abs_step k hmn.le hAbs,
    by simpa only [sub_eq_add_neg] using
      takagi_dyadic_increment_ge_of_abs_step k hmn.le (by rw [abs_neg, hAbs])⟩

/-- The sides of a dyadic rational which exist in the unit domain stay in that domain
at every finer dyadic step. -/
theorem takagi_dyadic_samples_mem_Icc (k : ℤ) {m n : ℕ} (hmn : m ≤ n) :
    let x := (k : ℝ) / (2 : ℝ)^m
    (x ∈ Ico 0 1 → x + takagiDyadicStep n ∈ Icc 0 1) ∧
      (x ∈ Ioc 0 1 → x - takagiDyadicStep n ∈ Icc 0 1) := by
  let x := (k : ℝ) / (2 : ℝ)^m
  have hStep : takagiDyadicStep n ≤ takagiDyadicStep m := by
    rw [← takagiDyadicStep_mul_of_le hmn]
    exact mul_le_of_le_one_right (takagiDyadicStep_pos m).le (pow_le_one₀ (by norm_num) (by norm_num))
  have hPow : 0 < (2 : ℝ)^m := by positivity
  constructor
  · intro hx
    have hkReal : (k : ℝ) < (2 : ℝ)^m := by
      simpa only [one_mul] using (div_lt_iff₀ hPow).mp hx.2
    have hk : k < (2 : ℤ)^m := by exact_mod_cast hkReal
    have hGap : (k : ℝ) + 1 ≤ (2 : ℝ)^m := by
      exact_mod_cast (show k + 1 ≤ (2 : ℤ)^m by omega)
    have hCoarse : x + takagiDyadicStep m ≤ 1 := by
      change (k : ℝ) / (2 : ℝ)^m + takagiDyadicStep m ≤ 1
      rw [takagiDyadicStep_eq_div_pow, ← add_div, div_le_iff₀ hPow, one_mul]
      exact hGap
    exact ⟨add_nonneg hx.1 (takagiDyadicStep_pos n).le,
      (add_le_add_right hStep x).trans hCoarse⟩
  · intro hx
    have hkReal : (0 : ℝ) < k := by simpa only [zero_mul] using (lt_div_iff₀ hPow).mp hx.1
    have hk : 0 < k := by exact_mod_cast hkReal
    have hGap : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hCoarse : takagiDyadicStep m ≤ x := by
      rw [takagiDyadicStep_eq_div_pow]
      exact div_le_div_of_nonneg_right hGap hPow.le
    exact ⟨sub_nonneg.mpr (hStep.trans hCoarse),
      (sub_le_self _ (takagiDyadicStep_pos n).le).trans hx.2⟩

/-- The ordinary difference quotients of the actual Takagi series diverge along
right and left dyadic steps to `+∞` and `-∞`, respectively.

Math Workspace anchor: h-ff1bd9da11c9d5fe
-/
theorem takagi_dyadic_differenceQuotients_tendsto (k : ℤ) (m : ℕ) :
    let x := (k : ℝ) / (2 : ℝ)^m
    Tendsto (fun n => (takagi (x + takagiDyadicStep n) - takagi x) / takagiDyadicStep n) atTop atTop ∧
    Tendsto (fun n => (takagi (x - takagiDyadicStep n) - takagi x) / (-takagiDyadicStep n)) atTop atBot := by
  let x := (k : ℝ) / (2 : ℝ)^m
  have hLinear : Tendsto (fun n : ℕ => (n : ℝ) - 2 * (m : ℝ)) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(2 * (m : ℝ)))
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLeft : Tendsto (fun n => (takagi (x - takagiDyadicStep n) - takagi x) / takagiDyadicStep n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hLinear
    filter_upwards [eventually_gt_atTop m] with n hn
    exact (le_div_iff₀ (takagiDyadicStep_pos n)).mpr (takagi_dyadic_increments_ge k hn).2
  refine ⟨?_, ?_⟩
  · apply tendsto_atTop_mono' atTop _ hLinear
    filter_upwards [eventually_gt_atTop m] with n hn
    exact (le_div_iff₀ (takagiDyadicStep_pos n)).mpr (takagi_dyadic_increments_ge k hn).1
  · simpa only [Function.comp_def, div_neg] using tendsto_neg_atTop_atBot.comp hLeft

/-- At every dyadic rational with a right side in the unit interval, that side
admits no finite derivative. -/
theorem not_differentiableWithinAt_takagi_dyadic_right (k : ℤ) (m : ℕ)
    (hx : (k : ℝ) / (2 : ℝ)^m ∈ Ico 0 1) :
    let x := (k : ℝ) / (2 : ℝ)^m
    ¬ DifferentiableWithinAt ℝ takagi (Icc x 1) x := by
  let x := (k : ℝ) / (2 : ℝ)^m
  change ¬ DifferentiableWithinAt ℝ takagi (Icc x 1) x
  intro h
  have hT : Tendsto (fun n => x + takagiDyadicStep n) atTop (𝓝[Icc x 1 \ {x}] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [add_zero] using tendsto_const_nhds.add tendsto_takagiDyadicStep_zero, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    have hSample := (takagi_dyadic_samples_mem_Icc k hn).1 hx
    have hPos : x < x + takagiDyadicStep n := lt_add_of_pos_right _ (takagiDyadicStep_pos n)
    exact ⟨⟨hPos.le, hSample.2⟩, by simpa only [mem_singleton_iff] using hPos.ne'⟩
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope.mp h.hasDerivWithinAt).comp hT
  have hQuot : Tendsto (fun n => (takagi (x + takagiDyadicStep n) - takagi x) / takagiDyadicStep n)
      atTop (𝓝 (derivWithin takagi (Icc x 1) x)) := by
    simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using hSlope
  exact not_tendsto_nhds_of_tendsto_atTop (takagi_dyadic_differenceQuotients_tendsto k m).1 _ hQuot

/-- At every dyadic rational with a left side in the unit interval, that side
admits no finite derivative. -/
theorem not_differentiableWithinAt_takagi_dyadic_left (k : ℤ) (m : ℕ)
    (hx : (k : ℝ) / (2 : ℝ)^m ∈ Ioc 0 1) :
    let x := (k : ℝ) / (2 : ℝ)^m
    ¬ DifferentiableWithinAt ℝ takagi (Icc 0 x) x := by
  let x := (k : ℝ) / (2 : ℝ)^m
  change ¬ DifferentiableWithinAt ℝ takagi (Icc 0 x) x
  intro h
  have hT : Tendsto (fun n => x - takagiDyadicStep n) atTop (𝓝[Icc 0 x \ {x}] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_takagiDyadicStep_zero, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    have hSample := (takagi_dyadic_samples_mem_Icc k hn).2 hx
    have hLt : x - takagiDyadicStep n < x := sub_lt_self _ (takagiDyadicStep_pos n)
    exact ⟨⟨hSample.1, hLt.le⟩, by simpa only [mem_singleton_iff] using hLt.ne⟩
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope.mp h.hasDerivWithinAt).comp hT
  have hDen (n : ℕ) : x - takagiDyadicStep n - x = -takagiDyadicStep n := by ring
  have hQuot : Tendsto (fun n => (takagi (x - takagiDyadicStep n) - takagi x) / (-takagiDyadicStep n))
      atTop (𝓝 (derivWithin takagi (Icc 0 x) x)) := by
    simpa only [Function.comp_def, slope_def_field, hDen] using hSlope
  exact not_tendsto_nhds_of_tendsto_atBot (takagi_dyadic_differenceQuotients_tendsto k m).2 _ hQuot

/-- The Takagi function on the unit interval has no finite derivative at any dyadic
rational, including either endpoint.

Math Workspace anchor: h-ff1bd9da11c9d5fe
-/
theorem not_differentiableWithinAt_takagi_dyadic (k : ℤ) (m : ℕ)
    (hx : (k : ℝ) / (2 : ℝ)^m ∈ Icc 0 1) :
    ¬ DifferentiableWithinAt ℝ takagi (Icc 0 1) ((k : ℝ) / (2 : ℝ)^m) := by
  intro h
  rcases lt_or_eq_of_le hx.2 with hInterior | hEnd
  · exact not_differentiableWithinAt_takagi_dyadic_right k m ⟨hx.1, hInterior⟩
      (h.mono (Icc_subset_Icc hx.1 le_rfl))
  · have hPos : 0 < (k : ℝ) / (2 : ℝ)^m := hEnd ▸ zero_lt_one
    exact not_differentiableWithinAt_takagi_dyadic_left k m ⟨hPos, hx.2⟩
      (h.mono (Icc_subset_Icc le_rfl hx.2))

/-- The two endpoint derivatives fail on their permitted one-sided rays.

Math Workspace anchor: h-ff1bd9da11c9d5fe
-/
theorem takagi_no_finite_one_sided_derivatives_at_endpoints :
    (¬ DifferentiableWithinAt ℝ takagi (Ici 0) 0) ∧ ¬ DifferentiableWithinAt ℝ takagi (Iic 1) 1 := by
  constructor
  · intro h
    have h0 := not_differentiableWithinAt_takagi_dyadic 0 0 (by norm_num)
    simp only [Int.cast_zero, pow_zero, div_one] at h0
    exact h0 (h.mono Icc_subset_Ici_self)
  · intro h
    have h1 := not_differentiableWithinAt_takagi_dyadic 1 0 (by norm_num)
    simp only [Int.cast_one, pow_zero, div_one] at h1
    exact h1 (h.mono Icc_subset_Iic_self)

end MathLibrary.Analysis
