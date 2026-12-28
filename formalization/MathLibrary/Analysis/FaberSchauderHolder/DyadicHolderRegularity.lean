import MathLibrary.Analysis.FaberSchauderHolder.DyadicHolderCoefficients
import MathLibrary.Analysis.FaberSchauderHolder.DyadicLayerLipschitz
import Mathlib.Algebra.Field.GeomSum

namespace MathLibrary.Analysis

open Set
open scoped BigOperators

private theorem dyadic_growth_pow (n : ℕ) (α : ℝ) :
    (2 : ℝ)^n * ((1 / 2 : ℝ)^α)^n = ((2 : ℝ)^(1 - α))^n := by
  rw [← mul_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ← Real.rpow_neg_eq_inv_rpow]
  have h : (2 : ℝ) * (2 : ℝ)^(-α) = (2 : ℝ)^(1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [h]

private theorem dyadic_coarse_sum_le {α A d : ℝ} (hα : α < 1) (hA : 0 ≤ A)
    (hd : 0 < d) {N : ℕ} (hN : d ≤ (1 / 2 : ℝ)^N) :
    (∑ j ∈ Finset.range N, 2 * A * d * ((2 : ℝ)^(1 - α))^j) ≤
      (2 * A / ((2 : ℝ)^(1 - α) - 1)) * d^α := by
  let r := (2 : ℝ)^(1 - α)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα)
  have hInv : (2 : ℝ)^N ≤ d⁻¹ := by
    apply (le_inv_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ)^N) hd).2
    rwa [← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hPow : r^N ≤ (d⁻¹)^(1 - α) := by
    change ((2 : ℝ)^(1 - α))^N ≤ _
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (1 - α) (N : ℝ), Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) hInv (sub_nonneg.mpr hα.le)
  have hScale : d * r^N ≤ d^α := by
    calc
      d * r^N ≤ d * (d⁻¹)^(1 - α) := mul_le_mul_of_nonneg_left hPow hd.le
      _ = d^((1 : ℝ) + -(1 - α)) := by
        rw [Real.rpow_add hd, Real.rpow_one, Real.rpow_neg_eq_inv_rpow]
      _ = d^α := by congr 1; ring
  change (∑ j ∈ Finset.range N, 2 * A * d * r^j) ≤ 2 * A / (r - 1) * d^α
  rw [← Finset.mul_sum, geom_sum_eq hr.ne']
  calc
    2 * A * d * ((r^N - 1) / (r - 1)) ≤ 2 * A * d * (r^N / (r - 1)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hr.le)) (by positivity)
    _ = 2 * A / (r - 1) * (d * r^N) := by ring
    _ ≤ 2 * A / (r - 1) * d^α :=
      mul_le_mul_of_nonneg_left hScale (div_nonneg (by positivity) (sub_nonneg.mpr hr.le))

private theorem dyadic_fine_sum_le {α A d : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (hd : 0 < d) {N : ℕ} (hN : (1 / 2 : ℝ)^(N + 1) < d) :
    A * ((1 / 2 : ℝ)^α)^N / (1 - (1 / 2 : ℝ)^α) ≤
      (A * (2 : ℝ)^α / (1 - (1 / 2 : ℝ)^α)) * d^α := by
  have hq : (1 / 2 : ℝ)^α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hUpper : (1 / 2 : ℝ)^N ≤ (2 : ℝ) * d := by
    rw [pow_succ] at hN
    linarith only [hN]
  have hPow : ((1 / 2 : ℝ)^α)^N ≤ (2 : ℝ)^α * d^α := by
    rw [← dyadic_decay_pow, ← dyadic_half_pow_rpow, ← Real.mul_rpow (by norm_num) hd.le]
    exact Real.rpow_le_rpow (by positivity) hUpper hα.le
  calc
    A * ((1 / 2 : ℝ)^α)^N / (1 - (1 / 2 : ℝ)^α) ≤
        A * ((2 : ℝ)^α * d^α) / (1 - (1 / 2 : ℝ)^α) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hA) (sub_nonneg.mpr hq.le)
    _ = (A * (2 : ℝ)^α / (1 - (1 / 2 : ℝ)^α)) * d^α := by ring

private theorem dyadicLinearInterp_difference_le (f : ℝ → ℝ) {α A : ℝ}
    (hCoeff : ∀ j, dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * ((1 / 2 : ℝ)^α)^j)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (N : ℕ) :
    |dyadicLinearInterp f N x - dyadicLinearInterp f N y| ≤
      |f 1 - f 0| * |x - y| +
        ∑ j ∈ Finset.range N, 2 * A * |x - y| * ((2 : ℝ)^(1 - α))^j := by
  induction N with
  | zero =>
    simp only [dyadicLinearInterp, dyadicPartial, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [show dyadicBlend (f 0) (f 1) x - dyadicBlend (f 0) (f 1) y =
      (f 1 - f 0) * (x - y) by unfold dyadicBlend; ring, abs_mul]
  | succ N ih =>
    let U := dyadicLayer (dyadicMidpointCoeff f) N
    have hStep (t : ℝ) : dyadicLinearInterp f (N + 1) t = dyadicLinearInterp f N t + U t :=
      dyadicPartial_succ (f 0) (f 1) (dyadicMidpointCoeff f) N t
    have hLayer : |U x - U y| ≤ 2 * A * |x - y| * ((2 : ℝ)^(1 - α))^N := by
      calc
        |U x - U y| ≤ 2 * dyadicMaxCoeff (dyadicMidpointCoeff f) N * (2 : ℝ)^N * |x - y| :=
          abs_dyadicLayer_sub_le_maxCoeff (dyadicMidpointCoeff f) N hx hy
        _ ≤ 2 * (A * ((1 / 2 : ℝ)^α)^N) * (2 : ℝ)^N * |x - y| := by
          gcongr
          exact hCoeff N
        _ = 2 * A * |x - y| * ((2 : ℝ)^(1 - α))^N := by rw [← dyadic_growth_pow]; ring
    rw [hStep x, hStep y,
      show (dyadicLinearInterp f N x + U x) - (dyadicLinearInterp f N y + U y) =
        (dyadicLinearInterp f N x - dyadicLinearInterp f N y) + (U x - U y) by ring,
      Finset.sum_range_succ, ← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ih hLayer)

private theorem dyadicInterpolation_error_le_geometric {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {α A : ℝ} (hα : 0 < α)
    (hCoeff : ∀ j, dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * ((1 / 2 : ℝ)^α)^j)
    (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |f x - dyadicLinearInterp f N x| ≤ A * ((1 / 2 : ℝ)^α)^N / (1 - (1 / 2 : ℝ)^α) := by
  let q := (1 / 2 : ℝ)^α
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hEq (i : ℕ) : A * q^(i + N) = (A * q^N) * q^i := by rw [pow_add]; ring
  have hGeo : Summable (fun i : ℕ => A * q^(i + N)) := by
    simp_rw [hEq]
    exact (summable_geometric_of_lt_one hq0 hq).mul_left _
  have hSum : Summable (fun i : ℕ => dyadicMaxCoeff (dyadicMidpointCoeff f) (i + N)) :=
    Summable.of_nonneg_of_le (fun _ => NNReal.coe_nonneg _) (fun i => hCoeff (i + N)) hGeo
  refine (abs_sub_dyadicLinearInterp_le_tail hf N hSum hx).trans ?_
  refine (hSum.tsum_le_tsum (fun i => hCoeff (i + N)) hGeo).trans_eq ?_
  change (∑' i : ℕ, A * q^(i + N)) = A * q^N / (1 - q)
  simp_rw [hEq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]

/-- The converse Hölder estimate with the coarse and fine constants from
the geometric split at a scale comparable to the point distance.

Math Workspace anchor: h-a8d0ce25efd55ddc
-/
theorem abs_sub_le_holder_of_dyadic_coeff {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {α A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hA : 0 ≤ A)
    (hCoeff : ∀ j, dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * (2 : ℝ)^(-α * (j : ℝ)))
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |f x - f y| ≤
      (|f 1 - f 0| + 2 * A / ((2 : ℝ)^(1 - α) - 1) +
        2 * (A * (2 : ℝ)^α / (1 - (1 / 2 : ℝ)^α))) * |x - y|^α := by
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hα.ne']
  let d := |x - y|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hd1 : d ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hdPow := Real.self_le_rpow_of_le_one hd.le hd1 hα1.le
  obtain ⟨N, hFine, hCoarse⟩ :=
    exists_nat_pow_near_of_lt_one hd hd1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hDecay (j : ℕ) :
      dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * ((1 / 2 : ℝ)^α)^j := by
    rw [← dyadic_decay_pow]
    exact hCoeff j
  have hPartial := dyadicLinearInterp_difference_le f hDecay hx hy N
  have hCoarseSum := dyadic_coarse_sum_le hα1 hA hd hCoarse
  have hFineSum := dyadic_fine_sum_le hα hA hd hFine
  have hX := (dyadicInterpolation_error_le_geometric hf hα hDecay N hx).trans hFineSum
  have hY := (dyadicInterpolation_error_le_geometric hf hα hDecay N hy).trans hFineSum
  have hTriangle :
      |f x - f y| ≤ |dyadicLinearInterp f N x - dyadicLinearInterp f N y| +
        (|f x - dyadicLinearInterp f N x| + |f y - dyadicLinearInterp f N y|) := by
    rw [show f x - f y =
      (dyadicLinearInterp f N x - dyadicLinearInterp f N y) +
        ((f x - dyadicLinearInterp f N x) - (f y - dyadicLinearInterp f N y)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  have hCoarseEstimate :
      |dyadicLinearInterp f N x - dyadicLinearInterp f N y| ≤
        |f 1 - f 0| * d^α + (2 * A / ((2 : ℝ)^(1 - α) - 1)) * d^α :=
    hPartial.trans (add_le_add (mul_le_mul_of_nonneg_left hdPow (abs_nonneg _)) hCoarseSum)
  refine (hTriangle.trans (add_le_add hCoarseEstimate (add_le_add hX hY))).trans_eq ?_
  change |f 1 - f 0| * d^α + (2 * A / ((2 : ℝ)^(1 - α) - 1)) * d^α +
    ((A * (2 : ℝ)^α / (1 - (1 / 2 : ℝ)^α)) * d^α +
      (A * (2 : ℝ)^α / (1 - (1 / 2 : ℝ)^α)) * d^α) = _
  ring

/-- The dyadic coefficient criterion for Hölder regularity on the unit interval.

Math Workspace anchor: h-a8d0ce25efd55ddc
-/
theorem holderOn_iff_dyadicCoeff_decay {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ K * |x - y|^α) ↔
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ j : ℕ, dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ A * (2 : ℝ)^(-α * (j : ℝ)) := by
  constructor
  · rintro ⟨K, hK, hBound⟩
    refine ⟨K, hK, fun j => (dyadicMaxCoeff_le_of_holder hBound j).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hK
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hα]
  · rintro ⟨A, hA, hCoeff⟩
    let K := |f 1 - f 0| + 2 * A / ((2 : ℝ)^(1 - α) - 1) +
      2 * (A * (2 : ℝ)^α / (1 - (1 / 2 : ℝ)^α))
    have hg : 0 ≤ ((2 : ℝ)^(1 - α) - 1) :=
      sub_nonneg.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα1)).le
    have hq : 0 ≤ 1 - (1 / 2 : ℝ)^α :=
      sub_nonneg.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα).le
    refine ⟨K, ?_, ?_⟩
    · dsimp [K]
      positivity
    · intro x hx y hy
      exact abs_sub_le_holder_of_dyadic_coeff hf hα hα1 hA hCoeff hx hy

end MathLibrary.Analysis
