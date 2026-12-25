import MathLibrary.Analysis.Series
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Radii and endpoints of explicit real power series

The coefficient is indexed by its actual exponent. In the series beginning
at degree one the zeroth coefficient is zero.
-/

open Filter Finset
open scoped Topology BigOperators NNReal ENNReal Classical

namespace MathLibrary.Analysis

private theorem nat_cast_rpow_div_tendsto_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
  tendsto_rpow_div.comp tendsto_natCast_atTop_atTop

private theorem pow_rpow_swap_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (t : ℝ) :
    (x ^ m) ^ t = (x ^ t) ^ m := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

private theorem coefficient_root_ofReal (a : ℕ → ℝ) (n : ℕ) :
    (↑(‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (|a n| ^ (1 / (n : ℝ))) := by
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, coe_nnnorm, Real.norm_eq_abs]

private theorem radius_of_real_root_limit (a : ℕ → ℝ) {r : ℝ}
    (h : Tendsto (fun n : ℕ ↦ |a n| ^ (1 / (n : ℝ))) atTop (𝓝 r)) :
    (FormalMultilinearSeries.ofScalars ℝ a).radius = (ENNReal.ofReal r)⁻¹ := by
  have hlim := (ENNReal.tendsto_ofReal h).limsup_eq
  simp_rw [← coefficient_root_ofReal a] at hlim
  rw [← inv_inv (FormalMultilinearSeries.ofScalars ℝ a).radius,
    FormalMultilinearSeries.radius_inv_eq_limsup]
  have hn (n : ℕ) : ‖FormalMultilinearSeries.ofScalars ℝ a n‖₊ = ‖a n‖₊ :=
    NNReal.eq (FormalMultilinearSeries.ofScalars_norm ℝ a n)
  simp_rw [hn, hlim]

private theorem tendsto_terms_of_ordered_sum {a : ℕ → ℝ} {S : ℝ}
    (h : Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 S)) : Tendsto a atTop (𝓝 0) := by
  have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] using ht

/-- The coefficient of degree `n` in the series with reciprocal powers `n⁻ᵖ`
and initial degree one. -/
noncomputable def reciprocal_power_series_coeff (p n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (n : ℝ) ^ p

/-- All the reciprocal-power coefficient series have radius one. -/
theorem reciprocal_power_series_radius (p : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ (reciprocal_power_series_coeff p)).radius = 1 := by
  have h : Tendsto (fun n : ℕ ↦ |reciprocal_power_series_coeff p n| ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) ^ (1 / (n : ℝ))) ^ p) atTop (𝓝 1) := by
      simpa only [one_pow, one_div, inv_one] using (nat_cast_rpow_div_tendsto_one.pow p).inv₀ (by simp)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : n ≠ 0 := by omega
    rw [reciprocal_power_series_coeff, if_neg hn', abs_of_nonneg (by positivity),
      Real.div_rpow zero_le_one (pow_nonneg (Nat.cast_nonneg n) _), Real.one_rpow,
      pow_rpow_swap_nonneg (Nat.cast_nonneg n)]
  simpa using radius_of_real_root_limit (reciprocal_power_series_coeff p) h

/-- At either endpoint of the geometric series starting at degree one,
the ordered partial sums have no finite limit. -/
theorem geometric_degree_one_boundary_diverges {x : ℝ} (hx : |x| = 1) :
    ¬ ∃ S : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, reciprocal_power_series_coeff 0 n * x ^ n) atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have h₀ : Tendsto (fun n ↦ |reciprocal_power_series_coeff 0 n * x ^ n|) atTop (𝓝 0) :=
    by simpa only [abs_zero] using (tendsto_terms_of_ordered_sum hS).abs
  have h₁ : Tendsto (fun n ↦ |reciprocal_power_series_coeff 0 n * x ^ n|) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [reciprocal_power_series_coeff, show n ≠ 0 by omega, abs_pow, hx]
  exact zero_ne_one (tendsto_nhds_unique h₀ h₁)

/-- The reciprocal-linear series diverges at `1` and converges conditionally
at `-1` in its original order. -/
theorem reciprocal_linear_series_boundary :
    Tendsto (fun N ↦ ∑ n ∈ range N, reciprocal_power_series_coeff 1 n * (1 : ℝ) ^ n) atTop atTop ∧
    (∃ S : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, reciprocal_power_series_coeff 1 n * (-1 : ℝ) ^ n)
      atTop (𝓝 S)) ∧
    ¬ Summable (fun n ↦ |reciprocal_power_series_coeff 1 n * (-1 : ℝ) ^ n|) := by
  have hcoeff (n : ℕ) : reciprocal_power_series_coeff 1 (n + 1) = 1 / ((n : ℝ) + 1) := by
    simp [reciprocal_power_series_coeff]
  have hzero : reciprocal_power_series_coeff 1 0 = 0 := by simp [reciprocal_power_series_coeff]
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [sum_range_succ', hzero, hcoeff, one_pow, mul_one, add_zero] using
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  · obtain ⟨S, hS, habs, _, _⟩ := alternating_harmonic_conditional_truncation
    let a (n : ℕ) := (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1))
    let f (n : ℕ) := reciprocal_power_series_coeff 1 n * (-1 : ℝ) ^ n
    change Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 S) at hS
    change ¬ Summable (fun n ↦ |a n|) at habs
    have hf₀ : f 0 = 0 := by simp [f, hzero]
    have hf (n : ℕ) : f (n + 1) = -a n := by
      dsimp only [f, a]
      rw [hcoeff, pow_succ]
      ring
    refine ⟨⟨-S, ?_⟩, ?_⟩
    · change Tendsto (fun N ↦ ∑ n ∈ range N, f n) atTop (𝓝 (-S))
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [sum_range_succ', hf₀, add_zero, hf, sum_neg_distrib] using hS.neg
    · intro h
      apply habs
      have hshift := (summable_nat_add_iff (f := fun n ↦ |f n|) 1).mpr h
      simpa only [hf, abs_neg] using hshift

/-- At both endpoints, the reciprocal-square series converges absolutely. -/
theorem reciprocal_square_series_boundary_abs {x : ℝ} (hx : |x| = 1) :
    Summable (fun n ↦ |reciprocal_power_series_coeff 2 n * x ^ n|) := by
  have h : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by decide)
  apply h.congr
  intro n
  by_cases hn : n = 0
  · simp [hn, reciprocal_power_series_coeff]
  · rw [reciprocal_power_series_coeff, if_neg hn, abs_mul, abs_pow, hx, one_pow, mul_one,
      abs_of_nonneg (by positivity)]

/-- The polynomially scaled coefficients in the power series with terms `n² (x/3)^n`. -/
noncomputable def quadratic_over_three_coeff (n : ℕ) : ℝ := (n : ℝ) ^ 2 / (3 : ℝ) ^ n

/-- The coefficient roots for `n²/3ⁿ` tend to `1/3`, giving radius `3`. -/
theorem quadratic_over_three_root_and_radius :
    Tendsto (fun n : ℕ ↦ |quadratic_over_three_coeff n| ^ (1 / (n : ℝ))) atTop (𝓝 (1 / 3)) ∧
      (FormalMultilinearSeries.ofScalars ℝ quadratic_over_three_coeff).radius = 3 := by
  have h : Tendsto (fun n : ℕ ↦ |quadratic_over_three_coeff n| ^ (1 / (n : ℝ))) atTop (𝓝 (1 / 3)) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (n : ℝ))) ^ 2 / 3) atTop (𝓝 (1 / 3)) := by
      simpa only [one_pow] using (nat_cast_rpow_div_tendsto_one.pow 2).div_const (3 : ℝ)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : n ≠ 0 := by omega
    rw [quadratic_over_three_coeff, abs_of_nonneg (by positivity),
      Real.div_rpow (pow_nonneg (Nat.cast_nonneg n) _) (by positivity),
      pow_rpow_swap_nonneg (Nat.cast_nonneg n), one_div (n : ℝ),
      Real.pow_rpow_inv_natCast (by norm_num : 0 ≤ (3 : ℝ)) hn']
  exact ⟨h, by simpa using radius_of_real_root_limit quadratic_over_three_coeff h⟩

/-- At `3` and `-3` the absolute terms of the quadratic-coefficient series
are `n²`, so neither endpoint has a finite ordinary sum. -/
theorem quadratic_over_three_boundary {x : ℝ} (hx : x = 3 ∨ x = -3) :
    (∀ n : ℕ, |quadratic_over_three_coeff n * x ^ n| = (n : ℝ) ^ 2) ∧
      ¬ ∃ S : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, quadratic_over_three_coeff n * x ^ n) atTop (𝓝 S) := by
  have hxabs : |x| = 3 := by rcases hx with rfl | rfl <;> norm_num
  have hterm (n : ℕ) : |quadratic_over_three_coeff n * x ^ n| = (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_pow, hxabs, quadratic_over_three_coeff, abs_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))
  refine ⟨hterm, ?_⟩
  rintro ⟨S, hS⟩
  have h₀ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop (𝓝 0) :=
    by simpa only [hterm, abs_zero] using (tendsto_terms_of_ordered_sum hS).abs
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (Filter.tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds h₀ htop

/-- The coefficient of degree `n` in the sparse series supported on `2^k`
for positive integers `k`. At a supported degree its value is that degree. -/
noncomputable def sparse_dyadic_coeff (n : ℕ) : ℝ :=
  if ∃ k : ℕ, 0 < k ∧ n = 2 ^ k then (n : ℝ) else 0

/-- Positive-degree roots vanish off the sparse support. On it they are the
corresponding roots of the degree itself. -/
theorem sparse_dyadic_coeff_root (n : ℕ) (hn : 0 < n) :
    |sparse_dyadic_coeff n| ^ (1 / (n : ℝ)) =
      if ∃ k : ℕ, 0 < k ∧ n = 2 ^ k then (n : ℝ) ^ (1 / (n : ℝ)) else 0 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold sparse_dyadic_coeff
  split_ifs with h
  · rw [abs_of_nonneg hn'.le]
  · rw [abs_zero, Real.zero_rpow (by positivity : (1 : ℝ) / (n : ℝ) ≠ 0)]

private theorem dyadic_support_tendsto_atTop : Tendsto (fun j : ℕ ↦ 2 ^ (j + 1)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  change j ≤ 2 ^ (j + 1)
  exact (Nat.le_succ j).trans (Nat.lt_two_pow_self (n := j + 1)).le

/-- The full sparse root sequence has limsup one, obtained by comparison
with `n^(1/n)` and restriction to its cofinal support. -/
theorem sparse_dyadic_limsup_and_radius :
    limsup (fun n : ℕ ↦ (↑(‖sparse_dyadic_coeff n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop = 1 ∧
      (FormalMultilinearSeries.ofScalars ℝ sparse_dyadic_coeff).radius = 1 := by
  let f (n : ℕ) := (↑(‖sparse_dyadic_coeff n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)
  let g (n : ℕ) := ENNReal.ofReal ((n : ℝ) ^ (1 / (n : ℝ)))
  let v (j : ℕ) := 2 ^ (j + 1)
  have hg : Tendsto g atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal nat_cast_rpow_div_tendsto_one
  have hle : f ≤ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change (↑(‖sparse_dyadic_coeff n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞) ≤ g n
    rw [coefficient_root_ofReal, sparse_dyadic_coeff_root n (by omega)]
    split_ifs with h
    · rfl
    · simp [g]
  have hv : Tendsto v atTop atTop := dyadic_support_tendsto_atTop
  have hsub : Tendsto (f ∘ v) atTop (𝓝 1) := by
    apply (hg.comp hv).congr'
    apply Eventually.of_forall
    intro j
    have hs : ∃ k : ℕ, 0 < k ∧ v j = 2 ^ k := ⟨j + 1, by omega, rfl⟩
    change g (v j) = f (v j)
    dsimp [f, g]
    rw [coefficient_root_ofReal, sparse_dyadic_coeff_root _ (by dsimp [v]; positivity), if_pos hs]
  have hls : limsup f atTop = 1 := le_antisymm
    ((limsup_le_limsup hle).trans hg.limsup_eq.le) (by
      rw [← hsub.limsup_eq, limsup_comp]
      exact limsup_le_limsup_of_le hv)
  refine ⟨hls, ?_⟩
  rw [← inv_inv (FormalMultilinearSeries.ofScalars ℝ sparse_dyadic_coeff).radius,
    FormalMultilinearSeries.radius_inv_eq_limsup]
  have hn (n : ℕ) : ‖FormalMultilinearSeries.ofScalars ℝ sparse_dyadic_coeff n‖₊ = ‖sparse_dyadic_coeff n‖₊ :=
    NNReal.eq (FormalMultilinearSeries.ofScalars_norm ℝ sparse_dyadic_coeff n)
  simp_rw [hn]
  change (limsup f atTop)⁻¹ = 1
  rw [hls, inv_one]

/-- At each of the two unit endpoints the sparse series retains its positive
values along the dyadic support, which precludes an ordinary sum. -/
theorem sparse_dyadic_boundary {x : ℝ} (hx : x = 1 ∨ x = -1) :
    (∀ k : ℕ, 0 < k → sparse_dyadic_coeff (2 ^ k) * x ^ (2 ^ k) = (2 : ℝ) ^ k) ∧
      ¬ ∃ S : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, sparse_dyadic_coeff n * x ^ n) atTop (𝓝 S) := by
  have hterm (k : ℕ) (hk : 0 < k) : sparse_dyadic_coeff (2 ^ k) * x ^ (2 ^ k) = (2 : ℝ) ^ k := by
    have hc : sparse_dyadic_coeff (2 ^ k) = (2 : ℝ) ^ k := by
      rw [sparse_dyadic_coeff, if_pos ⟨k, hk, rfl⟩]
      norm_cast
    have he : Even (2 ^ k) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [pow_succ]
      exact even_two.mul_left _
    rcases hx with rfl | rfl
    · simpa only [one_pow, mul_one] using hc
    · rw [hc, he.neg_pow, one_pow, mul_one]
  refine ⟨hterm, ?_⟩
  rintro ⟨S, hS⟩
  have ht : Tendsto (fun n : ℕ ↦ sparse_dyadic_coeff n * x ^ n) atTop (𝓝 0) :=
    tendsto_terms_of_ordered_sum hS
  have hv : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (j + 1)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp dyadic_support_tendsto_atTop
  have hzero : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, fun j ↦ hterm (j + 1) (Nat.succ_pos j)] using ht.comp dyadic_support_tendsto_atTop
  exact not_tendsto_atTop_of_tendsto_nhds hzero hv

end MathLibrary.Analysis
