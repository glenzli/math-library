import MathLibrary.ClassicalNumberTheory.BernoulliPrimeDivisorMoments
import MathLibrary.ClassicalNumberTheory.PrimeDivisorCutoff
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian moments of the truncated prime-divisor count -/

namespace MathLibrary.ClassicalNumberTheory

open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Nat

noncomputable section

private theorem bernoulli_centered_coordinate_mul {P : Finset ℕ} {p : ℕ} (hp : p ∈ P)
    (q : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    bernoulliSubsetMean P q (fun A => (bernoulliSubsetIndicator p A - q p) * f A) =
      q p * (1 - q p) * bernoulliSubsetMean P q (fun A => f (insert p A) - f (A.erase p)) := by
  let Q := P.erase p
  have hQ : p ∉ Q := notMem_erase _ _
  have hPQ : insert p Q = P := insert_erase hp
  have hA0 : bernoulliSubsetMean Q q (fun A => (bernoulliSubsetIndicator p A - q p) * f A) =
      bernoulliSubsetMean Q q (fun A => -q p * f A) :=
    BernoulliSubsetMean.congr fun A hA => by
      simp [bernoulliSubsetIndicator, show p ∉ A from fun h => hQ (hA h)]
  have hA1 : bernoulliSubsetMean Q q (fun A =>
      (bernoulliSubsetIndicator p (insert p A) - q p) * f (insert p A)) =
        bernoulliSubsetMean Q q (fun A => (1 - q p) * f (insert p A)) :=
    BernoulliSubsetMean.congr fun A _ => by simp [bernoulliSubsetIndicator]
  have hd0 : bernoulliSubsetMean Q q (fun A => f (insert p A) - f (A.erase p)) =
      bernoulliSubsetMean Q q (fun A => f (insert p A) - f A) :=
    BernoulliSubsetMean.congr fun A hA => by rw [erase_eq_of_notMem (fun h => hQ (hA h))]
  have hd1 : bernoulliSubsetMean Q q
      (fun A => f (insert p (insert p A)) - f ((insert p A).erase p)) =
        bernoulliSubsetMean Q q (fun A => f (insert p A) - f A) :=
    BernoulliSubsetMean.congr fun A hA => by simp [erase_insert (fun h => hQ (hA h))]
  rw [← hPQ, BernoulliSubsetMean.split_coordinate hQ, BernoulliSubsetMean.split_coordinate hQ,
    hA0, hA1, hd0, hd1]
  simp_rw [BernoulliSubsetMean.const_mul, BernoulliSubsetMean.sub]
  ring

private theorem bernoulli_centered_sum_increment {P : Finset ℕ} {p : ℕ} (hp : p ∈ P)
    (q : ℕ → ℝ) (A : Finset ℕ) :
    centeredBernoulliSubsetSum P q (insert p A) =
      centeredBernoulliSubsetSum P q (A.erase p) + 1 := by
  have hp0 : p ∉ A.erase p := notMem_erase _ _
  have h : insert p (A.erase p) = insert p A := by
    ext i
    simp only [mem_insert, mem_erase]
    tauto
  conv_lhs => rw [← h, ← insert_erase hp, bernoulliSum_insert_present (notMem_erase _ _)]
  conv_rhs => rw [← insert_erase hp, bernoulliSum_insert_absent (notMem_erase _ _) hp0 q]
  ring

private theorem abs_pow_le_one_add_abs_pow (x : ℝ) {j m : ℕ} (hjm : j ≤ m) :
    |x| ^ j ≤ 1 + |x| ^ m := by
  by_cases hx : |x| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ (le_of_not_ge hx) hjm).trans (by linarith [pow_nonneg (abs_nonneg x) m])

private theorem pow_increment_error (x d : ℝ) (m : ℕ) (hd : |d| ≤ 1) :
    |(x + d) ^ (m + 1) - x ^ (m + 1) - (m + 1 : ℕ) * d * x ^ m| ≤
      (2 : ℝ) ^ (m + 1) * (|d| ^ 2 * (1 + |x| ^ m)) := by
  let T := range (m + 2) \ ({0, 1} : Finset ℕ)
  let f (j : ℕ) := d ^ j * x ^ (m + 1 - j) * ((m + 1).choose j : ℝ)
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (m + 2) := by
    intro j hj
    simp at hj
    rcases hj with rfl | rfl <;> simp
  have hadd : (x + d) ^ (m + 1) =
      (∑ j ∈ T, f j) + (x ^ (m + 1) + (m + 1 : ℕ) * d * x ^ m) := by
    have he := sum_sdiff (f := f) hsub
    have hp : (∑ j ∈ ({0, 1} : Finset ℕ), f j) =
        x ^ (m + 1) + (m + 1 : ℕ) * d * x ^ m := by
      simp [f, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      ring
    rw [← hp]
    calc
      _ = ∑ j ∈ range (m + 2), f j := by
        rw [add_comm x d, add_pow]
      _ = _ := he.symm
  have he : (x + d) ^ (m + 1) - x ^ (m + 1) - (m + 1 : ℕ) * d * x ^ m =
      ∑ j ∈ T, f j := by
    rw [hadd]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ T, ((m + 1).choose j : ℝ) * (|d| ^ 2 * (1 + |x| ^ m)) := by
      refine sum_le_sum fun j hj => ?_
      have hj0 := mem_sdiff.mp hj
      have hj2 : 2 ≤ j := by
        simp only [mem_insert, mem_singleton, not_or] at hj0
        omega
      have hjm : m + 1 - j ≤ m := by omega
      dsimp only [f]
      rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, mul_comm _ ((m + 1).choose j : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hd hj2) (abs_pow_le_one_add_abs_pow x hjm)
          (by positivity) (by positivity)) (by positivity)
    _ ≤ ∑ j ∈ range (m + 2), ((m + 1).choose j : ℝ) * (|d| ^ 2 * (1 + |x| ^ m)) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]

private theorem pow_secant_error (x r : ℝ) (m : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |x ^ (m + 1) - (x - r) ^ (m + 1) - (m + 1 : ℕ) * r * x ^ m| ≤
      (2 : ℝ) ^ (m + 1) * (r ^ 2 * (1 + |x| ^ m)) := by
  have h := pow_increment_error x (-r) m (by simpa only [abs_neg, abs_of_nonneg hr0] using hr1)
  rw [abs_neg, abs_of_nonneg hr0, ← sub_eq_add_neg] at h
  have he : (x - r) ^ (m + 1) - x ^ (m + 1) - (m + 1 : ℕ) * (-r) * x ^ m =
      -(x ^ (m + 1) - (x - r) ^ (m + 1) - (m + 1 : ℕ) * r * x ^ m) := by ring
  simpa only [he, abs_neg] using h

/-- A standardized centered count in the independent product model.
Math Workspace anchor: h-18e675e75c4ebff4 -/
def standardizedBernoulliSubsetSum (P : Finset ℕ) (q : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  (√(bernoulliVarianceSum P q))⁻¹ * centeredBernoulliSubsetSum P q A

private theorem standardized_bernoulli_moment_recurrence {P : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ p ∈ P, q p ∈ Set.Icc (0 : ℝ) 1) (hV : 1 ≤ bernoulliVarianceSum P q) (m : ℕ) :
    let X := standardizedBernoulliSubsetSum P q
    let r := (√(bernoulliVarianceSum P q))⁻¹
    |bernoulliSubsetMean P q (fun A => X A ^ (m + 2)) -
      (m + 1 : ℕ) * bernoulliSubsetMean P q (fun A => X A ^ m)| ≤
      (2 : ℝ) ^ (m + 1) * r * (1 + bernoulliSubsetMean P q (fun A => |X A| ^ m)) := by
  let X := standardizedBernoulliSubsetSum P q
  let V := bernoulliVarianceSum P q
  let r := (√V)⁻¹
  let v (p : ℕ) := q p * (1 - q p)
  let E := bernoulliSubsetMean P q
  let d (p : ℕ) (A : Finset ℕ) := X (insert p A) ^ (m + 1) - X (A.erase p) ^ (m + 1)
  let e (p : ℕ) (A : Finset ℕ) := d p A - (m + 1 : ℕ) * r * X A ^ m
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hs : 0 < √V := sqrt_pos.mpr hV0
  have hr0 : 0 ≤ r := inv_nonneg.mpr hs.le
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt hV)
  have hrv : r * r * V = 1 := by
    calc
      _ = (√V)⁻¹ * (√V)⁻¹ * (√V) ^ 2 := by rw [sq_sqrt hV0.le]
      _ = 1 := by field_simp
  have hv (p : ℕ) (hp : p ∈ P) : 0 ≤ v p := mul_nonneg (hq p hp).1 (sub_nonneg.mpr (hq p hp).2)
  have hd (p : ℕ) (hp : p ∈ P) (A : Finset ℕ) :
      |e p A| ≤ (2 : ℝ) ^ (m + 1) * (r ^ 2 * (1 + |X A| ^ m)) := by
    have hstep : X (insert p A) = X (A.erase p) + r := by
      change r * centeredBernoulliSubsetSum P q (insert p A) = _
      rw [bernoulli_centered_sum_increment hp, mul_add, mul_one]
      rfl
    by_cases hA : p ∈ A
    · have hs' : X (A.erase p) = X A - r := by
        rw [insert_eq_of_mem hA] at hstep
        linarith
      simpa only [e, d, insert_eq_of_mem hA, hs'] using pow_secant_error (X A) r m hr0 hr1
    · have hs' : X (insert p A) = X A + r := by simpa only [erase_eq_of_notMem hA] using hstep
      simpa only [e, d, hs', erase_eq_of_notMem hA, abs_of_nonneg hr0] using
        pow_increment_error (X A) r m (by rwa [abs_of_nonneg hr0])
  have hm : E (fun A => X A ^ (m + 2)) = r * ∑ p ∈ P, v p * E (d p) := by
    have hf (A : Finset ℕ) : X A ^ (m + 2) =
        r * ∑ p ∈ P, ((bernoulliSubsetIndicator p A - q p) * X A ^ (m + 1)) := by
      rw [← sum_mul, ← mul_assoc]
      change X A ^ (m + 2) = X A * X A ^ (m + 1)
      exact pow_succ' _ _
    simp_rw [hf, E, BernoulliSubsetMean.const_mul, BernoulliSubsetMean.sum]
    congr 1
    exact sum_congr rfl fun p hp => bernoulli_centered_coordinate_mul hp q _
  have he :
      E (fun A => X A ^ (m + 2)) - (m + 1 : ℕ) * E (fun A => X A ^ m) =
        r * ∑ p ∈ P, v p * E (e p) := by
    rw [hm]
    have hs' : (∑ p ∈ P, v p * E (e p)) =
        (∑ p ∈ P, v p * E (d p)) -
          V * ((m + 1 : ℕ) * r * E (fun A => X A ^ m)) := by
      simp_rw [e, E, BernoulliSubsetMean.sub, BernoulliSubsetMean.const_mul, mul_sub,
        sum_sub_distrib, ← sum_mul]
      rfl
    rw [hs']
    have h' : r * (V * ((m + 1 : ℕ) * r * E (fun A => X A ^ m))) =
        (m + 1 : ℕ) * E (fun A => X A ^ m) := by
      calc
        _ = (r * r * V) * ((m + 1 : ℕ) * E (fun A => X A ^ m)) := by ring
        _ = _ := by rw [hrv, one_mul]
    rw [mul_sub, h']
  change |E (fun A => X A ^ (m + 2)) - (m + 1 : ℕ) * E (fun A => X A ^ m)| ≤ _
  rw [he, abs_mul, abs_of_nonneg hr0]
  have hp (p : ℕ) (hp : p ∈ P) :
      |E (e p)| ≤ (2 : ℝ) ^ (m + 1) * (r ^ 2 * (1 + E (fun A => |X A| ^ m))) := by
    refine (BernoulliSubsetMean.abs_le hq (e p)).trans ?_
    have Hb := BernoulliSubsetMean.mono hq (fun A _ => hd p hp A)
    exact Hb.trans_eq (by
      simp only [BernoulliSubsetMean.const_mul, BernoulliSubsetMean.add, BernoulliSubsetMean.const, E])
  refine mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr0 |>.trans ?_
  calc
    _ ≤ r * ∑ p ∈ P, v p * ((2 : ℝ) ^ (m + 1) * (r ^ 2 * (1 + E (fun A => |X A| ^ m)))) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp' => ?_) hr0
      rw [abs_mul, abs_of_nonneg (hv p hp')]
      exact mul_le_mul_of_nonneg_left (hp p hp') (hv p hp')
    _ = _ := by
      rw [← sum_mul]
      change r * (V * _) = _
      calc
        _ = (r * r * V) * ((2 : ℝ) ^ (m + 1) * r * (1 + E (fun A => |X A| ^ m))) := by ring
        _ = _ := by rw [hrv, one_mul]


/-- The raw moment of the standard normal probability measure.
Math Workspace anchor: h-18e675e75c4ebff4 -/
def standardNormalMoment (m : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ m ∂gaussianReal 0 1

/-- The zeroth standard normal moment is one.
Math Workspace anchor: h-18e675e75c4ebff4 -/
@[simp] theorem standardNormalMoment_zero : standardNormalMoment 0 = 1 := by
  simp [standardNormalMoment]

/-- The standard normal distribution has mean zero.
Math Workspace anchor: h-18e675e75c4ebff4 -/
@[simp] theorem standardNormalMoment_one : standardNormalMoment 1 = 0 := by
  simp [standardNormalMoment]

private theorem standardNormalMoment_derivative (m : ℕ) :
    standardNormalMoment m = iteratedDeriv m (fun t : ℝ => exp (t ^ 2 / 2)) 0 := by
  have h := iteratedDeriv_mgf_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x) (by simp) m
  rw [mgf_fun_id_gaussianReal] at h
  simpa only [zero_mul, zero_add, NNReal.coe_one, one_mul] using h.symm

/-- Differentiating the standard normal moment-generating function gives its moment recurrence.
Math Workspace anchor: h-18e675e75c4ebff4 -/
theorem standardNormalMoment_step (m : ℕ) :
    standardNormalMoment (m + 2) = (m + 1 : ℕ) * standardNormalMoment m := by
  let f (t : ℝ) := exp (t ^ 2 / 2)
  have hf : ContDiff ℝ (m + 1) f := by dsimp [f]; fun_prop
  have hder : deriv f = fun t => t * f t := by
    ext t
    have h : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      convert ((hasDerivAt_id t).pow 2).div_const (2 : ℝ) using 1; simp
    simpa only [f, mul_comm] using (h.exp).deriv
  rw [standardNormalMoment_derivative, standardNormalMoment_derivative]
  change iteratedDeriv (m + 1 + 1) f 0 = _
  rw [iteratedDeriv_succ', hder]
  have hprod := iteratedDeriv_fun_mul (n := m + 1) (x := (0 : ℝ))
    (f := fun t : ℝ => t) (g := f) (by fun_prop) hf.contDiffAt
  rw [hprod]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega)) (fun j _ hj => by
    simp [iteratedDeriv_fun_id_zero, hj])]
  simp [iteratedDeriv_fun_id_zero, f]

/-- The odd moments of the standard normal measure vanish.
Math Workspace anchor: h-18e675e75c4ebff4 -/
theorem standardNormalMoment_odd (k : ℕ) : standardNormalMoment (2 * k + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, standardNormalMoment_step, ih, mul_zero]

/-- The even moments are the odd double factorials, with the zeroth moment equal to one.
Math Workspace anchor: h-18e675e75c4ebff4 -/
theorem standardNormalMoment_even (k : ℕ) :
    standardNormalMoment (2 * k) = ((2 * k - 1)‼ : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, standardNormalMoment_step, ih]
    cases k with
    | zero => norm_num
    | succ k =>
      rw [show 2 * (k + 1) + 2 - 1 = (2 * (k + 1) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two, Nat.cast_mul]
      congr 1

/-- The standardized independent model has convergent moments whenever its variance diverges.
Math Workspace anchor: h-18e675e75c4ebff4 -/
theorem standardizedBernoulliSubset_moment_tendsto {P : ℕ → Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ N p, p ∈ P N → q p ∈ Set.Icc (0 : ℝ) 1)
    (hv : Tendsto (fun N => bernoulliVarianceSum (P N) q) atTop atTop) (m : ℕ) :
    Tendsto (fun N => bernoulliSubsetMean (P N) q
      (fun A => standardizedBernoulliSubsetSum (P N) q A ^ m)) atTop (𝓝 (standardNormalMoment m)) := by
  let X N := standardizedBernoulliSubsetSum (P N) q
  let E N := bernoulliSubsetMean (P N) q
  let M (j : ℕ) (N : ℕ) := E N (fun A => X N A ^ j)
  let r (N : ℕ) := (√(bernoulliVarianceSum (P N) q))⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, sqrt_eq_rpow] using
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hv).inv_tendsto_atTop
  change Tendsto (M m) atTop (𝓝 (standardNormalMoment m))
  induction m using Nat.twoStepInduction with
  | zero =>
    simpa only [M, E, pow_zero, BernoulliSubsetMean.const, standardNormalMoment_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  | one =>
    have h1 (N : ℕ) : M 1 N = 0 := by
      simp only [M, E, X, pow_one, standardizedBernoulliSubsetSum, BernoulliSubsetMean.const_mul]
      have he : bernoulliSubsetMean (P N) q (centeredBernoulliSubsetSum (P N) q) = 0 := by
        simpa only [bernoulliSubsetCenteredMoment, pow_one] using bernoulliSubsetCenteredMoment_one (P N) q
      simp [he]
    rw [funext h1, standardNormalMoment_one]
    exact tendsto_const_nhds
  | more m ih ih' =>
    let u := if Even m then m else m + 1
    have hmu : m ≤ u := by dsimp only [u]; split_ifs <;> omega
    have hu : Even u := by
      dsimp only [u]
      split_ifs with he
      · exact he
      · exact Nat.even_add_one.mpr he
    have hU : Tendsto (M u) atTop (𝓝 (standardNormalMoment u)) := by
      dsimp only [u]
      split_ifs
      · exact ih
      · exact ih'
    let C := |standardNormalMoment u| + 2
    have ht : ∀ᶠ N in atTop, E N (fun A => |X N A| ^ m) ≤ C := by
      have hb : standardNormalMoment u < |standardNormalMoment u| + 1 := by
        linarith [le_abs_self (standardNormalMoment u)]
      filter_upwards [hU.eventually (gt_mem_nhds hb)] with N hN
      have hw := BernoulliSubsetMean.mono (hq N) (f := fun A => |X N A| ^ m)
        (g := fun A => 1 + X N A ^ u) (fun A _ => by
          change |X N A| ^ m ≤ 1 + X N A ^ u
          rw [← hu.pow_abs]
          exact abs_pow_le_one_add_abs_pow (X N A) hmu)
      simp only [BernoulliSubsetMean.add, BernoulliSubsetMean.const] at hw
      change E N (fun A => |X N A| ^ m) ≤ 1 + M u N at hw
      exact hw.trans (by dsimp only [C]; linarith)
    have hR : Tendsto (fun N => M (m + 2) N - (m + 1 : ℕ) * M m N) atTop (𝓝 0) := by
      have hB := hr.const_mul ((2 : ℝ) ^ (m + 1)) |>.mul_const (1 + C)
      apply squeeze_zero_norm' ?_ (by simpa only [mul_zero, zero_mul] using hB)
      filter_upwards [hv.eventually_ge_atTop 1, ht] with N hVN hN
      rw [Real.norm_eq_abs]
      refine (standardized_bernoulli_moment_recurrence (hq N) hVN m).trans ?_
      change (2 : ℝ) ^ (m + 1) * r N * (1 + E N (fun A => |X N A| ^ m)) ≤ _
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hN) (by
        dsimp only [r]
        positivity)
    have hsum := hR.add (ih.const_mul ((m + 1 : ℕ) : ℝ))
    simpa only [sub_add_cancel, zero_add, ← standardNormalMoment_step m] using hsum

/-- The standardized truncated arithmetic count in Proposition 10.1.
Math Workspace anchor: h-629d3a7e806c8287 -/
def standardizedTruncatedPrimeDivisorCount (β : ℝ) (N n : ℕ) : ℝ :=
  let z := logPowerPrimeDivisorCutoff β N
  (√(truncatedPrimeDivisorVariance z))⁻¹ *
    (truncatedPrimeDivisorCount z n - primeReciprocalPrefix z)

/-- Proposition 10.1: all fixed moments converge to the authentic standard normal moments.
Math Workspace anchor: h-18e675e75c4ebff4 -/
theorem standardizedTruncatedPrimeDivisor_moment_tendsto {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Tendsto (fun N => uniformNatMean N
      (fun n => standardizedTruncatedPrimeDivisorCount β N n ^ m))
      atTop (𝓝 (standardNormalMoment m)) := by
  let P (N : ℕ) := primesUpToReal (logPowerPrimeDivisorCutoff β N)
  let q (p : ℕ) := 1 / (p : ℝ)
  let V (N : ℕ) := truncatedPrimeDivisorVariance (logPowerPrimeDivisorCutoff β N)
  let r (N : ℕ) := (√(V N))⁻¹
  let S := standardizedTruncatedPrimeDivisorCount β
  let X (N : ℕ) := standardizedBernoulliSubsetSum (P N) q
  have hq (N p : ℕ) (hp : p ∈ P N) : q p ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by dsimp only [q]; positivity,
      (reciprocal_prime_le_half (mem_primesUpToReal.mp hp).1).trans (by norm_num)⟩
  have hv := logPowerPrimeDivisorVariance_tendsto β
  have hi := standardizedBernoulliSubset_moment_tendsto hq hv m
  have he : Tendsto (fun N => uniformNatMean N (fun n => S N n ^ m) -
      bernoulliSubsetMean (P N) q (fun A => X N A ^ m)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (logPowerPrimeDivisor_moment_error_tendsto hβ m)
    filter_upwards [eventually_gt_atTop (0 : ℕ), hv.eventually_ge_atTop 1] with N hN hvN
    let z := logPowerPrimeDivisorCutoff β N
    have hz : 0 ≤ z := rpow_nonneg (Nat.cast_nonneg N) _
    have hr0 : 0 ≤ r N := by dsimp only [r]; positivity
    have hr1 : r N ≤ 1 := inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt hvN)
    change |uniformNatMean N (fun n => (r N * (truncatedPrimeDivisorCount z n -
      primeReciprocalPrefix z)) ^ m) - bernoulliSubsetMean (P N) q
        (fun A => (r N * centeredBernoulliPrimeDivisorCount z A) ^ m)| ≤ _
    simp_rw [mul_pow, UniformNatMean.const_mul, BernoulliSubsetMean.const_mul, ← mul_sub, abs_mul,
      abs_pow, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0 hr1)).trans
      (truncatedPrimeDivisor_moment_comparison hN hz m)
  change Tendsto (fun N => bernoulliSubsetMean (P N) q (fun A => X N A ^ m))
    atTop (𝓝 (standardNormalMoment m)) at hi
  simpa only [sub_add_cancel, zero_add, S] using he.add hi

end

end MathLibrary.ClassicalNumberTheory
