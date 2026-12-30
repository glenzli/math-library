import MathLibrary.ClassicalNumberTheory.PrimeDivisorMomentComparison
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # Central moments of the finite independent model -/

namespace MathLibrary.ClassicalNumberTheory

open Finset Filter Real
open scoped BigOperators Topology Nat

noncomputable section

/-- The centered coordinate sum for a finite product of Bernoulli variables.
Math Workspace anchor: h-ad715bf381d8cfce -/
def centeredBernoulliSubsetSum (P : Finset ℕ) (q : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (bernoulliSubsetIndicator p A - q p)

/-- The sum of the Bernoulli coordinate variances.
Math Workspace anchor: h-ad715bf381d8cfce -/
def bernoulliVarianceSum (P : Finset ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, q p * (1 - q p)

/-- The exact central moment of one Bernoulli coordinate.
Math Workspace anchor: h-ad715bf381d8cfce -/
def bernoulliCoordinateCentralMoment (q : ℝ) (m : ℕ) : ℝ :=
  (1 - q) * (-q) ^ m + q * (1 - q) ^ m

/-- The central moment of the finite sum in the product model.
Math Workspace anchor: h-ad715bf381d8cfce -/
def bernoulliSubsetCenteredMoment (P : Finset ℕ) (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  bernoulliSubsetMean P q (fun A => centeredBernoulliSubsetSum P q A ^ m)

/-- An absent coordinate contributes minus its success probability.
Math Workspace anchor: h-18e675e75c4ebff4 -/
theorem bernoulliSum_insert_absent {P A : Finset ℕ} {p : ℕ} (hp : p ∉ P)
    (hA : p ∉ A) (q : ℕ → ℝ) :
    centeredBernoulliSubsetSum (insert p P) q A = -q p + centeredBernoulliSubsetSum P q A := by
  simp [centeredBernoulliSubsetSum, sum_insert hp, bernoulliSubsetIndicator,
    hA]

/-- A present coordinate contributes one minus its success probability.
Math Workspace anchor: h-18e675e75c4ebff4 -/
theorem bernoulliSum_insert_present {P A : Finset ℕ} {p : ℕ} (hp : p ∉ P)
    (q : ℕ → ℝ) :
    centeredBernoulliSubsetSum (insert p P) q (insert p A) =
      (1 - q p) + centeredBernoulliSubsetSum P q A := by
  simp only [centeredBernoulliSubsetSum, sum_insert hp, bernoulliSubsetIndicator,
    mem_insert_self, if_true]
  congr 1
  exact sum_congr rfl fun i hi => by simp [mem_insert, show i ≠ p from fun h => hp (h ▸ hi)]

private theorem bernoulliSubsetCenteredMoment_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P)
    (q : ℕ → ℝ) (m : ℕ) :
    bernoulliSubsetCenteredMoment (insert p P) q m = ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * bernoulliCoordinateCentralMoment (q p) j *
        bernoulliSubsetCenteredMoment P q (m - j) := by
  unfold bernoulliSubsetCenteredMoment
  rw [BernoulliSubsetMean.split_coordinate hp]
  have ha : bernoulliSubsetMean P q (fun A => centeredBernoulliSubsetSum (insert p P) q A ^ m) =
      bernoulliSubsetMean P q (fun A => (-q p + centeredBernoulliSubsetSum P q A) ^ m) :=
    BernoulliSubsetMean.congr fun A hA => congrArg (· ^ m) (bernoulliSum_insert_absent hp (fun h => hp (hA h)) q)
  have hb :
      bernoulliSubsetMean P q (fun A => centeredBernoulliSubsetSum (insert p P) q (insert p A) ^ m) =
        bernoulliSubsetMean P q (fun A => ((1 - q p) + centeredBernoulliSubsetSum P q A) ^ m) :=
    BernoulliSubsetMean.congr fun _ _ => congrArg (· ^ m) (bernoulliSum_insert_present hp q)
  rw [ha, hb]
  simp_rw [add_pow, BernoulliSubsetMean.sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he (c : ℝ) (A : Finset ℕ) :
      c ^ j * centeredBernoulliSubsetSum P q A ^ (m - j) * (m.choose j : ℝ) =
        (c ^ j * (m.choose j : ℝ)) * centeredBernoulliSubsetSum P q A ^ (m - j) := by ring
  simp_rw [he, BernoulliSubsetMean.const_mul, bernoulliCoordinateCentralMoment]
  ring

/-- The zeroth independent moment is one.
Math Workspace anchor: h-18e675e75c4ebff4 -/
@[simp] theorem bernoulliSubsetCenteredMoment_zero (P : Finset ℕ) (q : ℕ → ℝ) :
    bernoulliSubsetCenteredMoment P q 0 = 1 := by
  simp only [bernoulliSubsetCenteredMoment, pow_zero, BernoulliSubsetMean.const]

private theorem bernoulliSubsetCenteredMoment_empty (q : ℕ → ℝ) (m : ℕ) :
    bernoulliSubsetCenteredMoment ∅ q m = (0 : ℝ) ^ m := by
  simp only [bernoulliSubsetCenteredMoment, centeredBernoulliSubsetSum, sum_empty,
    BernoulliSubsetMean.const]

@[simp] private theorem bernoulliCoordinateCentralMoment_zero (q : ℝ) :
    bernoulliCoordinateCentralMoment q 0 = 1 := by simp [bernoulliCoordinateCentralMoment]

@[simp] private theorem bernoulliCoordinateCentralMoment_one (q : ℝ) :
    bernoulliCoordinateCentralMoment q 1 = 0 := by
  unfold bernoulliCoordinateCentralMoment
  ring

@[simp] private theorem bernoulliCoordinateCentralMoment_two (q : ℝ) :
    bernoulliCoordinateCentralMoment q 2 = q * (1 - q) := by
  unfold bernoulliCoordinateCentralMoment
  ring

@[simp] private theorem bernoulliCoordinateCentralMoment_three (q : ℝ) :
    bernoulliCoordinateCentralMoment q 3 = q * (1 - q) * (1 - 2 * q) := by
  unfold bernoulliCoordinateCentralMoment
  ring

/-- The centered independent sum has mean zero.
Math Workspace anchor: h-ad715bf381d8cfce -/
@[simp] theorem bernoulliSubsetCenteredMoment_one (P : Finset ℕ) (q : ℕ → ℝ) :
    bernoulliSubsetCenteredMoment P q 1 = 0 := by
  induction P using Finset.induction_on with
  | empty => simp [bernoulliSubsetCenteredMoment_empty]
  | @insert p P hp ih =>
    rw [bernoulliSubsetCenteredMoment_insert hp]
    norm_num [Finset.sum_range_succ, ih]

/-- The second central moment is the sum of the coordinate variances.
Math Workspace anchor: h-ad715bf381d8cfce -/
@[simp] theorem bernoulliSubsetCenteredMoment_two (P : Finset ℕ) (q : ℕ → ℝ) :
    bernoulliSubsetCenteredMoment P q 2 = bernoulliVarianceSum P q := by
  induction P using Finset.induction_on with
  | empty => simp [bernoulliSubsetCenteredMoment_empty, bernoulliVarianceSum]
  | @insert p P hp ih =>
    rw [bernoulliSubsetCenteredMoment_insert hp]
    norm_num [Finset.sum_range_succ, ih, bernoulliVarianceSum, sum_insert hp, add_comm]

/-- Exercise 10.1. The exact third central moment of the independent sum.
Math Workspace anchor: h-17c21852aeafc1b4 -/
theorem bernoulliSubsetCenteredMoment_three (P : Finset ℕ) (q : ℕ → ℝ) :
    bernoulliSubsetCenteredMoment P q 3 = ∑ p ∈ P, q p * (1 - q p) * (1 - 2 * q p) := by
  induction P using Finset.induction_on with
  | empty => simp [bernoulliSubsetCenteredMoment_empty]
  | @insert p P hp ih =>
    rw [bernoulliSubsetCenteredMoment_insert hp]
    norm_num [Finset.sum_range_succ, ih, sum_insert hp, add_comm]

/-- The fourth central moment obtained by expanding the fourth power at each insertion.
Math Workspace anchor: h-327481c631e81870 -/
theorem bernoulliSubsetCenteredMoment_four (P : Finset ℕ) (q : ℕ → ℝ) :
    bernoulliSubsetCenteredMoment P q 4 =
      3 * bernoulliVarianceSum P q ^ 2 +
        ∑ p ∈ P, (bernoulliCoordinateCentralMoment (q p) 4 - 3 * (q p * (1 - q p)) ^ 2) := by
  induction P using Finset.induction_on with
  | empty => simp [bernoulliSubsetCenteredMoment_empty, bernoulliVarianceSum]
  | @insert p P hp ih =>
    rw [bernoulliSubsetCenteredMoment_insert hp]
    norm_num [Finset.sum_range_succ, ih, bernoulliVarianceSum, sum_insert hp, Nat.choose]
    ring

private theorem sum_sq_eq_sum_diagonal_add_pairs (P : Finset ℕ) (v : ℕ → ℝ) :
    (∑ p ∈ P, v p) ^ 2 =
      (∑ p ∈ P, v p ^ 2) + 2 * ∑ p ∈ P, ∑ r ∈ P.filter (p < ·), v p * v r := by
  have hsplit (p r : ℕ) : v p * v r =
      ((if r = p then v p ^ 2 else 0) + (if p < r then v p * v r else 0)) +
        (if r < p then v p * v r else 0) := by
    rcases lt_trichotomy p r with h | rfl | h
    · simp [h, h.ne', h.not_gt]
    · simp [sq]
    · simp [h, h.ne, h.not_gt]
  have hdiag (p : ℕ) (hp : p ∈ P) :
      (∑ r ∈ P, if r = p then v p ^ 2 else 0) = v p ^ 2 := by simp [hp]
  have hsym :
      (∑ p ∈ P, ∑ r ∈ P, if r < p then v p * v r else 0) =
        ∑ p ∈ P, ∑ r ∈ P, if p < r then v p * v r else 0 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by rw [mul_comm (v p) (v r)]
  have hsum :
      (∑ p ∈ P, ∑ r ∈ P, v p * v r) =
        ∑ p ∈ P, ∑ r ∈ P, (((if r = p then v p ^ 2 else 0) +
          (if p < r then v p * v r else 0)) + (if r < p then v p * v r else 0)) :=
    sum_congr rfl fun p _ => sum_congr rfl fun r _ => hsplit p r
  rw [pow_two, Finset.sum_mul_sum, hsum]
  simp_rw [sum_add_distrib]
  rw [hsym]
  have hD : (∑ p ∈ P, ∑ r ∈ P, if r = p then v p ^ 2 else 0) =
      ∑ p ∈ P, v p ^ 2 := sum_congr rfl hdiag
  rw [hD]
  simp_rw [← sum_filter]
  ring

/-- Exercise 10.2. The direct fourth-moment expansion counts each pair six times.
Math Workspace anchor: h-327481c631e81870 -/
theorem bernoulliSubsetCenteredMoment_four_pairs (P : Finset ℕ) (q : ℕ → ℝ) :
    bernoulliSubsetCenteredMoment P q 4 =
      (∑ p ∈ P, bernoulliCoordinateCentralMoment (q p) 4) +
        6 * ∑ p ∈ P, ∑ r ∈ P.filter (p < ·), (q p * (1 - q p)) * (q r * (1 - q r)) := by
  rw [bernoulliSubsetCenteredMoment_four, bernoulliVarianceSum, sum_sq_eq_sum_diagonal_add_pairs,
    sum_sub_distrib, ← mul_sum]
  ring

/-- Every higher moment of one centered Bernoulli coordinate is bounded by its variance.
Math Workspace anchor: h-ad715bf381d8cfce -/
theorem bernoulliCoordinateCentralMoment_abs_le {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 2 ≤ m) : |bernoulliCoordinateCentralMoment q m| ≤ q * (1 - q) := by
  have hq0 : 0 ≤ q := hq.1
  have hq1 : q ≤ 1 := hq.2
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hq'1 : 1 - q ≤ 1 := by linarith
  calc
    _ ≤ (1 - q) * q ^ m + q * (1 - q) ^ m := by
      unfold bernoulliCoordinateCentralMoment
      simpa only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hq0, abs_of_nonneg hq'] using
        abs_add_le ((1 - q) * (-q) ^ m) (q * (1 - q) ^ m)
    _ ≤ (1 - q) * q ^ 2 + q * (1 - q) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 hm) hq')
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq' hq'1 hm) hq0)
    _ = _ := by ring

private theorem variance_term_mem_Icc {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q * (1 - q) ∈ Set.Icc (0 : ℝ) 1 := by
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  exact ⟨mul_nonneg hq.1 hq', (mul_le_of_le_one_right hq.1 (by linarith [hq.1])).trans hq.2⟩

/-- The third central moment has absolute value at most the variance.
Math Workspace anchor: h-17c21852aeafc1b4 -/
theorem bernoulliSubsetCenteredMoment_three_abs_le {P : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ p ∈ P, q p ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliSubsetCenteredMoment P q 3| ≤ bernoulliVarianceSum P q := by
  rw [bernoulliSubsetCenteredMoment_three]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  simpa only [bernoulliCoordinateCentralMoment_three] using
    bernoulliCoordinateCentralMoment_abs_le (hq p hp) (by decide : 2 ≤ 3)

/-- Exercise 10.1. The standardized third moment is at most the reciprocal standard deviation.
Math Workspace anchor: h-17c21852aeafc1b4 -/
theorem bernoulliSubsetCenteredMoment_three_scaled {P : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ p ∈ P, q p ∈ Set.Icc (0 : ℝ) 1) (hv : 0 < bernoulliVarianceSum P q) :
    |bernoulliSubsetMean P q (fun A =>
      (centeredBernoulliSubsetSum P q A / √(bernoulliVarianceSum P q)) ^ 3)| ≤
      1 / √(bernoulliVarianceSum P q) := by
  have hs : 0 < √(bernoulliVarianceSum P q) := sqrt_pos.mpr hv
  simp_rw [div_pow, div_eq_inv_mul, BernoulliSubsetMean.const_mul]
  rw [abs_mul, abs_inv, abs_pow, abs_of_pos hs]
  calc
    _ ≤ (√(bernoulliVarianceSum P q) ^ 3)⁻¹ * bernoulliVarianceSum P q :=
      mul_le_mul_of_nonneg_left (bernoulliSubsetCenteredMoment_three_abs_le hq) (by positivity)
    _ = _ := by
      nth_rw 2 [← sq_sqrt hv.le]
      field_simp

/-- Exercise 10.2. The direct fourth-moment error is at most four times the variance.
Math Workspace anchor: h-327481c631e81870 -/
theorem bernoulliSubsetCenteredMoment_four_abs_error {P : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ p ∈ P, q p ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliSubsetCenteredMoment P q 4 - 3 * bernoulliVarianceSum P q ^ 2| ≤
      4 * bernoulliVarianceSum P q := by
  rw [bernoulliSubsetCenteredMoment_four, add_sub_cancel_left, bernoulliVarianceSum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  let v := q p * (1 - q p)
  have hv := variance_term_mem_Icc (hq p hp)
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 := hv.2
  have hv2 : v ^ 2 ≤ v := by simpa only [pow_one] using pow_le_pow_of_le_one hv0 hv1 (by decide : 1 ≤ 2)
  calc
    _ ≤ |bernoulliCoordinateCentralMoment (q p) 4| + |-(3 * v ^ 2)| := by
      simpa only [sub_eq_add_neg] using abs_add_le (bernoulliCoordinateCentralMoment (q p) 4) (-(3 * v ^ 2))
    _ ≤ v + 3 * v := by
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 3 * v ^ 2)]
      exact add_le_add (bernoulliCoordinateCentralMoment_abs_le (hq p hp) (by decide))
        (mul_le_mul_of_nonneg_left hv2 (by norm_num))
    _ = _ := by ring

end

end MathLibrary.ClassicalNumberTheory
