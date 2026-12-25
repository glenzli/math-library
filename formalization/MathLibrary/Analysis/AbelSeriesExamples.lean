import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# Arithmetic coefficients in Abel series

Term index `n` represents the coefficient at position `n+1`. In the radial
series its weight is `r^n`, and the finite weighted sum below uses `r^(n+1)`.
-/

open Filter Finset
open scoped Topology BigOperators

namespace MathLibrary.Analysis

/-- The original alternating arithmetic series starts with `1, -2, 3, -4`. -/
noncomputable def alternating_arithmetic_term (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((n : ℝ) + 1)

/-- The even and odd ordered partial sums of the alternating arithmetic series. -/
theorem alternating_arithmetic_partial_sums (m : ℕ) :
    (∑ n ∈ range (2 * m), alternating_arithmetic_term n) = -(m : ℝ) ∧
      (∑ n ∈ range (2 * m + 1), alternating_arithmetic_term n) = (m : ℝ) + 1 := by
  let P (N : ℕ) := ∑ n ∈ range N, alternating_arithmetic_term n
  have hstep (N : ℕ) : P (N + 1) = P N + alternating_arithmetic_term N := sum_range_succ _ _
  have he (j : ℕ) : alternating_arithmetic_term (2 * j) = 2 * (j : ℝ) + 1 := by
    have hsgn : (-1 : ℝ) ^ (2 * j) = 1 := by simp
    simp [alternating_arithmetic_term, hsgn]
  have ho (j : ℕ) : alternating_arithmetic_term (2 * j + 1) = -(2 * (j : ℝ) + 2) := by
    have hsgn : (-1 : ℝ) ^ (2 * j + 1) = -1 := by simp [pow_succ]
    simp [alternating_arithmetic_term, hsgn, add_assoc]
    ring
  have hp (j : ℕ) : P (2 * j) = -(j : ℝ) := by
    induction j with
    | zero => simp [P]
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, hstep, hstep, he, ho, ih]
      push_cast
      ring
  change P (2 * m) = -(m : ℝ) ∧ P (2 * m + 1) = (m : ℝ) + 1
  exact ⟨hp m, by rw [hstep, hp, he]; ring⟩

/-- The alternating arithmetic terms fail the term test, and the ordinary
ordered series has no finite sum. -/
theorem alternating_arithmetic_ordinary_divergence :
    ¬ Tendsto alternating_arithmetic_term atTop (𝓝 0) ∧
      ¬ ∃ S : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, alternating_arithmetic_term n) atTop (𝓝 S) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcoef : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (by norm_num)) hnat
  refine ⟨?_, ?_⟩
  · intro h
    have habs (n : ℕ) : |alternating_arithmetic_term n| = (n : ℝ) + 1 := by
      rw [alternating_arithmetic_term, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
    have hzero : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop (𝓝 0) := by simpa only [habs, abs_zero] using h.abs
    exact not_tendsto_atTop_of_tendsto_nhds hzero hcoef
  · rintro ⟨S, hS⟩
    have hsub : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by change n ≤ 2 * n + 1; omega) tendsto_id
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop (𝓝 S) := by
      simpa only [Function.comp_def, fun n ↦ (alternating_arithmetic_partial_sums n).2] using hS.comp hsub
    exact not_tendsto_atTop_of_tendsto_nhds hlim hcoef

/-- The positive arithmetic partial sums are the triangular numbers and
tend to positive infinity. -/
theorem positive_arithmetic_ordinary_divergence :
    (∀ N : ℕ, (∑ n ∈ range N, ((n : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2) ∧
      (¬ Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, ((n : ℝ) + 1)) atTop atTop ∧
      ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, ((n : ℝ) + 1)) atTop (𝓝 S) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcoef : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (by norm_num)) hnat
  have hP : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, ((n : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ ?_) hnat
    calc
      (N : ℝ) = ∑ n ∈ range N, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun n _ ↦ le_add_of_nonneg_left (Nat.cast_nonneg n)
  refine ⟨?_, fun h ↦ not_tendsto_atTop_of_tendsto_nhds h hcoef, hP, ?_⟩
  · intro N
    have hnat_sum : (∑ i ∈ range (N + 1), i) * 2 = (N + 1) * N := by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (N + 1)
    have hreal : (∑ i ∈ range (N + 1), (i : ℝ)) * 2 = ((N : ℝ) + 1) * (N : ℝ) := by
      have hcast := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat_sum
      push_cast at hcast
      exact hcast
    rw [Finset.sum_range_succ'] at hreal
    norm_num [Nat.cast_succ] at hreal
    linarith only [hreal]
  · rintro ⟨S, hS⟩
    exact not_tendsto_atTop_of_tendsto_nhds hS hP

/-- The alternating arithmetic radial series has sum `1/(1+r)^2` for
`0 ≤ r < 1` and Abel sum `1/4`. -/
theorem alternating_arithmetic_abel_sum :
    (∀ r ∈ Set.Ico (0 : ℝ) 1, HasSum (fun n ↦ alternating_arithmetic_term n * r ^ n)
      (1 / (1 + r) ^ 2)) ∧
      Tendsto (fun r : ℝ ↦ ∑' n, alternating_arithmetic_term n * r ^ n) (𝓝[<] 1) (𝓝 (1 / 4)) := by
  have hsum (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
      HasSum (fun n ↦ alternating_arithmetic_term n * r ^ n) (1 / (1 + r) ^ 2) := by
    have hnorm : ‖-r‖ < 1 := by simpa only [norm_neg, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
    have h := hasSum_choose_mul_geometric_of_norm_lt_one (r := -r) 1 hnorm
    convert h using 1
    · funext n
      rw [show -r = (-1 : ℝ) * r by ring, mul_pow]
      simp [alternating_arithmetic_term]
      ring
    · simp [one_div]
  refine ⟨hsum, ?_⟩
  have hc : ContinuousAt (fun r : ℝ ↦ 1 / (1 + r) ^ 2) (1 : ℝ) :=
    continuousAt_const.div ((continuous_const.add continuous_id).pow 2).continuousAt (by norm_num)
  have hlim : Tendsto (fun r : ℝ ↦ 1 / (1 + r) ^ 2) (𝓝[<] 1) (𝓝 (1 / 4)) := by
    have hvalue : (1 : ℝ) / (1 + 1) ^ 2 = 1 / 4 := by norm_num
    simpa only [hvalue] using hc.tendsto.mono_left
      (show (𝓝[<] (1 : ℝ)) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show 0 < (1 : ℝ) by norm_num)] with r hr
  exact (hsum r ⟨hr.1.le, hr.2⟩).tsum_eq.symm

/-- The positive arithmetic radial series has sum `1/(1-r)^2` inside the
unit interval and diverges to positive infinity as `r` tends to `1` from below. -/
theorem positive_arithmetic_abel_divergence :
    (∀ r ∈ Set.Ico (0 : ℝ) 1, HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2)) ∧
      Tendsto (fun r : ℝ ↦ ∑' n : ℕ, ((n : ℝ) + 1) * r ^ n) (𝓝[<] 1) atTop ∧
      ¬ ∃ S : ℝ, Tendsto (fun r : ℝ ↦ ∑' n : ℕ, ((n : ℝ) + 1) * r ^ n) (𝓝[<] 1) (𝓝 S) := by
  have hsum (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
    have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
    simpa [one_div, inv_pow] using hasSum_choose_mul_geometric_of_norm_lt_one (r := r) 1 hnorm
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
      simpa only [sub_self] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Set.Iio (1 : ℝ))] with r hr
      exact sub_pos.mpr (Set.mem_Iio.mp hr)
  have hlim : Tendsto (fun r : ℝ ↦ 1 / (1 - r) ^ 2) (𝓝[<] 1) atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.comp hsub
    have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    simpa only [Function.comp_def, one_div, inv_pow] using hpow.comp hinv
  have hrad : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, ((n : ℝ) + 1) * r ^ n) (𝓝[<] 1) atTop := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show 0 < (1 : ℝ) by norm_num)] with r hr
    exact (hsum r ⟨hr.1.le, hr.2⟩).tsum_eq.symm
  refine ⟨hsum, hrad, ?_⟩
  rintro ⟨S, hS⟩
  exact not_tendsto_atTop_of_tendsto_nhds hS hrad

/-- Adjacent terms of the finite weighted geometric sum cancel, leaving the
ordinary geometric sum and the last shifted term. -/
theorem one_sub_mul_finite_weighted_geometric_sum (N : ℕ) (r : ℝ) :
    (1 - r) * (∑ n ∈ range N, ((n : ℝ) + 1) * r ^ (n + 1)) =
      (∑ n ∈ range N, r ^ (n + 1)) - (N : ℝ) * r ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    push_cast
    rw [show r ^ (N + 1 + 1) = r ^ (N + 1) * r by rw [pow_succ]]
    ring

/-- The finite weighted geometric sum has the stated quotient formula away
from `1` and has the triangular number as its value and limit there. -/
theorem finite_weighted_geometric_sum_closed_and_boundary (N : ℕ) :
    (∀ r : ℝ, r ≠ 1 → (∑ n ∈ range N, ((n : ℝ) + 1) * r ^ (n + 1)) =
      (r - ((N : ℝ) + 1) * r ^ (N + 1) + (N : ℝ) * r ^ (N + 2)) / (1 - r) ^ 2) ∧
      (∑ n ∈ range N, ((n : ℝ) + 1) * (1 : ℝ) ^ (n + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 ∧
      Tendsto (fun r : ℝ ↦ (r - ((N : ℝ) + 1) * r ^ (N + 1) + (N : ℝ) * r ^ (N + 2)) / (1 - r) ^ 2)
        (𝓝[≠] 1) (𝓝 ((N : ℝ) * ((N : ℝ) + 1) / 2)) := by
  let U (r : ℝ) := ∑ n ∈ range N, ((n : ℝ) + 1) * r ^ (n + 1)
  let Q (r : ℝ) := (r - ((N : ℝ) + 1) * r ^ (N + 1) + (N : ℝ) * r ^ (N + 2)) / (1 - r) ^ 2
  have hformula (r : ℝ) (hr : r ≠ 1) : U r = Q r := by
    have hd : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
    have hgeom : (1 - r) * (∑ n ∈ range N, r ^ (n + 1)) = r * (1 - r ^ N) := by
      simp_rw [pow_succ r]
      rw [← sum_mul]
      calc
        _ = r * ((∑ n ∈ range N, r ^ n) * (1 - r)) := by ring
        _ = _ := by rw [geom_sum_mul_neg]
    change U r = _ / (1 - r) ^ 2
    apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
    calc
      _ = (1 - r) * ((1 - r) * U r) := by ring
      _ = (1 - r) * ((∑ n ∈ range N, r ^ (n + 1)) - (N : ℝ) * r ^ (N + 1)) := by
        rw [one_sub_mul_finite_weighted_geometric_sum]
      _ = _ := by rw [mul_sub, hgeom]; simp_rw [pow_succ r]; ring
  have h₁ : U 1 = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    simpa only [U, one_pow, mul_one] using positive_arithmetic_ordinary_divergence.1 N
  have hC : Continuous U := continuous_finset_sum _ fun n _ ↦ continuous_const.mul (continuous_id.pow _)
  have hlim : Tendsto U (𝓝[≠] 1) (𝓝 ((N : ℝ) * ((N : ℝ) + 1) / 2)) := by
    rw [← h₁]
    exact (hC.tendsto 1).mono_left nhdsWithin_le_nhds
  refine ⟨hformula, h₁, hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := ({1} : Set ℝ)ᶜ)] with r hr
  exact hformula r hr

end MathLibrary.Analysis
