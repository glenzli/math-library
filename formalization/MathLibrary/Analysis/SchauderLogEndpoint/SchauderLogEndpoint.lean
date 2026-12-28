import MathLibrary.Analysis.FaberSchauderHolder.DyadicLayerLipschitz
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace MathLibrary.Analysis

open Set
open scoped BigOperators

private def unitIntervalModulusValues (f : ℝ → ℝ) (h : ℝ) : Set ℝ :=
  {r | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ h ∧ r = |f x - f y|}

/-- The modulus on the closed unit interval, taken over all distances at most the argument. -/
noncomputable def unitIntervalContinuityModulus (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup (unitIntervalModulusValues f h)

private theorem dyadic_critical_affine_prefix_le (f : ℝ → ℝ) {A : ℝ}
    (hMax : ∀ j, dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * (1 / 2 : ℝ)^j)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (N : ℕ) :
    |dyadicLinearInterp f N x - dyadicLinearInterp f N y| ≤
      |f 1 - f 0| * |x - y| + 2 * A * (N : ℝ) * |x - y| := by
  induction N with
  | zero =>
    simp only [dyadicLinearInterp, dyadicPartial, Finset.range_zero, Finset.sum_empty,
      add_zero, Nat.cast_zero, mul_zero, zero_mul]
    rw [show dyadicBlend (f 0) (f 1) x - dyadicBlend (f 0) (f 1) y =
      (f 1 - f 0) * (x - y) by unfold dyadicBlend; ring, abs_mul]
  | succ N ih =>
    let L := dyadicLayer (dyadicMidpointCoeff f) N
    have hStep (t : ℝ) : dyadicLinearInterp f (N + 1) t = dyadicLinearInterp f N t + L t :=
      dyadicPartial_succ (f 0) (f 1) (dyadicMidpointCoeff f) N t
    have hLayer : |L x - L y| ≤ 2 * A * |x - y| := by
      have hPow : ((1 / 2 : ℝ)^N) * (2 : ℝ)^N = 1 := by rw [← mul_pow]; norm_num
      calc
        |L x - L y| ≤ 2 * dyadicMaxCoeff (dyadicMidpointCoeff f) N * (2 : ℝ)^N * |x - y| :=
          abs_dyadicLayer_sub_le_maxCoeff (dyadicMidpointCoeff f) N hx hy
        _ ≤ 2 * (A * (1 / 2 : ℝ)^N) * (2 : ℝ)^N * |x - y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMax N) (by norm_num))
              (by positivity)) (abs_nonneg _)
        _ = 2 * A * |x - y| := by
          calc
            _ = 2 * A * |x - y| * (((1 / 2 : ℝ)^N) * (2 : ℝ)^N) := by ring
            _ = _ := by rw [hPow, mul_one]
    rw [hStep x, hStep y, add_sub_add_comm]
    calc
      _ ≤ (|f 1 - f 0| * |x - y| + 2 * A * (N : ℝ) * |x - y|) + 2 * A * |x - y| :=
        (abs_add_le _ _).trans (add_le_add ih hLayer)
      _ = _ := by rw [Nat.cast_succ]; ring

private theorem dyadic_critical_tail_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {A : ℝ} (hMax : ∀ j, dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * (1 / 2 : ℝ)^j)
    (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |f x - dyadicLinearInterp f N x| ≤ 2 * A * (1 / 2 : ℝ)^N := by
  let q : ℝ := 1 / 2
  have hGeom : Summable (fun i : ℕ => A * q^(i + N)) := by
    have hEq (i : ℕ) : A * q^(i + N) = (A * q^N) * q^i := by rw [pow_add]; ring
    simp_rw [hEq]
    exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ q) (by norm_num : q < 1)).mul_left _
  have hSum : Summable (fun i : ℕ => dyadicMaxCoeff (dyadicMidpointCoeff f) (i + N)) :=
    Summable.of_nonneg_of_le (fun _ => NNReal.coe_nonneg _) (fun i => hMax (i + N)) hGeom
  refine (abs_sub_dyadicLinearInterp_le_tail hf N hSum hx).trans ?_
  refine (hSum.tsum_le_tsum (fun i => hMax (i + N)) hGeom).trans_eq ?_
  change (∑' i : ℕ, A * (1 / 2 : ℝ)^(i + N)) = _
  have hTerm (i : ℕ) : A * (1 / 2 : ℝ)^(i + N) = (A * (1 / 2 : ℝ)^N) * (1 / 2 : ℝ)^i := by
    rw [pow_add]
    ring
  simp_rw [hTerm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  ring

/-- The coarse and fine estimates separately at a prescribed cutoff level.

Math Workspace anchor: h-9d0422fafaa2f821
-/
theorem abs_sub_le_dyadic_critical_at_scale {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {A : ℝ} (hCoeff : ∀ j k, k < 2^j → |dyadicMidpointCoeff f j k| ≤ A * (1 / 2 : ℝ)^j)
    (N : ℕ) {x y h : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : |x - y| ≤ h) :
    |f x - f y| ≤ |f 1 - f 0| * h + 2 * A * (N : ℝ) * h + 4 * A * (1 / 2 : ℝ)^N := by
  have hA : 0 ≤ A := by simpa only [pow_zero, mul_one] using
    (abs_nonneg (dyadicMidpointCoeff f 0 0)).trans (hCoeff 0 0 (by norm_num))
  have hMax (j : ℕ) : dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * (1 / 2 : ℝ)^j := by
    obtain ⟨k, hk, hEq⟩ := exists_dyadicMaxCoeff (dyadicMidpointCoeff f) j
    rw [hEq]
    exact hCoeff j k hk
  have hPrefix : |dyadicLinearInterp f N x - dyadicLinearInterp f N y| ≤
      |f 1 - f 0| * h + 2 * A * (N : ℝ) * h :=
    (dyadic_critical_affine_prefix_le f hMax hx hy N).trans
      (add_le_add (mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hxy (by positivity)))
  have hX := dyadic_critical_tail_le hf hMax N hx
  have hY := dyadic_critical_tail_le hf hMax N hy
  have hTriangle : |f x - f y| ≤ |dyadicLinearInterp f N x - dyadicLinearInterp f N y| +
      (|f x - dyadicLinearInterp f N x| + |f y - dyadicLinearInterp f N y|) := by
    rw [show f x - f y =
      (dyadicLinearInterp f N x - dyadicLinearInterp f N y) +
        ((f x - dyadicLinearInterp f N x) - (f y - dyadicLinearInterp f N y)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  exact (hTriangle.trans (add_le_add hPrefix (add_le_add hX hY))).trans_eq (by ring)

/-- On `(0,1]`, the true modulus at the critical coefficient decay has the
original logarithmic and linear terms, with the stated constants.

Math Workspace anchor: h-9d0422fafaa2f821
-/
theorem unitIntervalContinuityModulus_le_dyadic_critical {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {A : ℝ}
    (hCoeff : ∀ j k, k < 2^j → |dyadicMidpointCoeff f j k| ≤ A * (1 / 2 : ℝ)^j)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    unitIntervalContinuityModulus f h ≤
      |f 1 - f 0| * h + 2 * A * h * Real.logb 2 (1 / h) + 8 * A * h := by
  have hA : 0 ≤ A := by simpa only [pow_zero, mul_one] using
    (abs_nonneg (dyadicMidpointCoeff f 0 0)).trans (hCoeff 0 0 (by norm_num))
  obtain ⟨N, hNlow, hNhigh⟩ :=
    exists_nat_pow_near_of_lt_one hh hh1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hNlog : (N : ℝ) ≤ Real.logb 2 (1 / h) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity),
      Real.rpow_natCast, one_div]
    apply (le_inv_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ)^N) hh).2
    rwa [← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hNtail : (1 / 2 : ℝ)^N ≤ 2 * h := by
    rw [pow_succ] at hNlow
    linarith only [hNlow]
  have hNonempty : (unitIntervalModulusValues f h).Nonempty := by
    have hZero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
    exact ⟨0, 0, hZero, 0, hZero, by simpa using hh.le, by simp⟩
  refine csSup_le hNonempty ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hCrit := abs_sub_le_dyadic_critical_at_scale hf hCoeff N hx hy hxy
  have hCoarse : 2 * A * (N : ℝ) * h ≤ 2 * A * h * Real.logb 2 (1 / h) := by
    rw [show 2 * A * (N : ℝ) * h = 2 * A * h * (N : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left hNlog (by positivity)
  have hFine : 4 * A * (1 / 2 : ℝ)^N ≤ 8 * A * h := by
    simpa only [show 4 * A * (2 * h) = 8 * A * h by ring] using
      mul_le_mul_of_nonneg_left hNtail (by positivity : 0 ≤ 4 * A)
  exact hCrit.trans (add_le_add (add_le_add le_rfl hCoarse) hFine)

end MathLibrary.Analysis
