import MathLibrary.ClassicalNumberTheory.PolynomialTorusOrbits
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Leading decimal digits of `2^(n^2)` -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset Real UnitAddTorus
open scoped BigOperators Topology

noncomputable section

private theorem ten_gt_one : (1 : ℝ) < 10 := by norm_num

/-- A decimal integer starts with the two-digit prefix `d` when it lies in one of these intervals.
Math Workspace anchor: h-8576194e289e3b76 -/
def leadingTwoDecimalDigits (d x : ℕ) : Prop :=
  ∃ k : ℕ, d * 10 ^ k ≤ x ∧ x < (d + 1) * 10 ^ k

private def prefixLower (d : ℕ) : ℝ := logb 10 ((d : ℝ) / 10)

private def prefixUpper (d : ℕ) : ℝ := logb 10 (((d : ℝ) + 1) / 10)

private theorem prefix_bounds {d : ℕ} (hd : 10 ≤ d) (hd' : d < 100) :
    0 ≤ prefixLower d ∧ prefixLower d ≤ prefixUpper d ∧ prefixUpper d ≤ 1 := by
  have hlow : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hhigh : (d : ℝ) + 1 ≤ 100 := by exact_mod_cast (show d + 1 ≤ 100 by omega)
  refine ⟨logb_nonneg ten_gt_one (by linarith),
    logb_le_logb_of_le ten_gt_one (by linarith) (by linarith), ?_⟩
  rw [← logb_self_eq_one ten_gt_one]
  exact logb_le_logb_of_le ten_gt_one (by linarith) (by linarith)

private theorem logb_prefix_endpoint {y : ℝ} (hy : 0 < y) (k : ℕ) :
    logb 10 (y * 10 ^ k) = logb 10 (y / 10) + ((k : ℝ) + 1) := by
  rw [logb_mul hy.ne' (by positivity), logb_pow, logb_div hy.ne' (by norm_num),
    logb_self_eq_one ten_gt_one]
  ring

/-- The first two digits of an integer of at least two digits are specified by a
half-open interval in its fractional decimal logarithm.
Math Workspace anchor: h-8576194e289e3b76 -/
theorem leadingTwoDecimalDigits_iff_fract_logb {d x : ℕ}
    (hd : 10 ≤ d) (hd' : d < 100) (hx : 10 ≤ x) :
    leadingTwoDecimalDigits d x ↔
      Int.fract (logb 10 (x : ℝ)) ∈
        Set.Ico (logb 10 ((d : ℝ) / 10)) (logb 10 (((d : ℝ) + 1) / 10)) := by
  let t := logb 10 (x : ℝ)
  change leadingTwoDecimalDigits d x ↔ Int.fract t ∈ Set.Ico (prefixLower d) (prefixUpper d)
  have hdR : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hxR : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < (x : ℝ) := by linarith
  have hd₀ : (0 : ℝ) < (d : ℝ) := by linarith
  have hscaled (k : ℕ) :
      (d * 10 ^ k ≤ x ∧ x < (d + 1) * 10 ^ k) ↔
        t - ((k : ℝ) + 1) ∈ Set.Ico (prefixLower d) (prefixUpper d) := by
    rw [Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add]
    change (d * 10 ^ k ≤ x ∧ x < (d + 1) * 10 ^ k) ↔
      logb 10 ((d : ℝ) / 10) + ((k : ℝ) + 1) ≤ logb 10 (x : ℝ) ∧
      logb 10 (x : ℝ) < logb 10 (((d : ℝ) + 1) / 10) + ((k : ℝ) + 1)
    rw [← logb_prefix_endpoint hd₀ k, ← logb_prefix_endpoint (by positivity) k,
      logb_le_logb ten_gt_one (by positivity) hx₀, logb_lt_logb_iff ten_gt_one hx₀ (by positivity)]
    norm_cast
  constructor
  · rintro ⟨k, hk⟩
    have hmem := (hscaled k).mp hk
    obtain ⟨hlo, _, hhi⟩ := prefix_bounds hd hd'
    have hunit : t - ((k : ℝ) + 1) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨hlo.trans hmem.1, hmem.2.trans_le hhi⟩
    have hfrac : Int.fract t = t - ((k : ℝ) + 1) := by
      have he := Int.fract_eq_self.mpr hunit
      rw [← Nat.cast_succ, Int.fract_sub_natCast] at he
      simpa only [Nat.cast_succ] using he
    rw [hfrac]
    exact hmem
  · intro h
    have ht : 1 ≤ t := by
      rw [← logb_self_eq_one ten_gt_one]
      exact logb_le_logb_of_le ten_gt_one (by norm_num) hxR
    have htFloor : 0 < ⌊t⌋ := Int.floor_pos.mpr ht
    let k := (⌊t⌋ - 1).toNat
    have hcast : (k : ℝ) + 1 = (⌊t⌋ : ℝ) := by
      have hk : (k : ℤ) = ⌊t⌋ - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast (show (k : ℤ) + 1 = ⌊t⌋ by omega)
    refine ⟨k, (hscaled k).mpr ?_⟩
    rw [hcast]
    exact h

/-- The same prefix criterion in terms of the decimal mantissa.
Math Workspace anchor: h-8576194e289e3b76 -/
theorem leadingTwoDecimalDigits_iff_mantissa {d x : ℕ}
    (hd : 10 ≤ d) (hd' : d < 100) (hx : 10 ≤ x) :
    leadingTwoDecimalDigits d x ↔
      (10 : ℝ) ^ Int.fract (logb 10 (x : ℝ)) ∈ Set.Ico ((d : ℝ) / 10) (((d : ℝ) + 1) / 10) := by
  have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [leadingTwoDecimalDigits_iff_fract_logb hd hd' hx, Set.mem_Ico, Set.mem_Ico,
    ← logb_le_iff_le_rpow ten_gt_one (by positivity),
    ← lt_logb_iff_rpow_lt ten_gt_one (by positivity)]

/-- The logarithm controlling the powers-of-two sequence is irrational.
Math Workspace anchor: h-8576194e289e3b76 -/
theorem irrational_logb_ten_two : Irrational (logb 10 (2 : ℝ)) := by
  rintro ⟨r, hr⟩
  have hden : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hnum : logb 10 (2 : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
    rw [← hr]
    exact_mod_cast r.mul_den_eq_num
  have hnum_pos : (0 : ℝ) < (r.num : ℝ) :=
    hnum ▸ mul_pos (logb_pos ten_gt_one (by norm_num)) hden
  have hnum_int : 0 < r.num := by exact_mod_cast hnum_pos
  let m := r.num.toNat
  have hm : (m : ℤ) = r.num := Int.toNat_of_nonneg hnum_int.le
  have hm_pos : 0 < m := by omega
  have hm_real : (m : ℝ) = (r.num : ℝ) := by exact_mod_cast hm
  have he : (2 : ℝ) ^ r.den = (10 : ℝ) ^ m := by
    apply logb_injOn_pos ten_gt_one (by change 0 < (2 : ℝ) ^ r.den; positivity)
      (by change 0 < (10 : ℝ) ^ m; positivity)
    rw [logb_pow, logb_pow, logb_self_eq_one ten_gt_one, mul_one, hm_real, mul_comm]
    exact hnum
  have he_nat : (2 : ℕ) ^ r.den = 10 ^ m := by exact_mod_cast he
  have hfive : 5 ∣ (10 : ℕ) ^ m := dvd_pow (by decide : 5 ∣ 10) hm_pos.ne'
  rw [← he_nat] at hfive
  have hbad : 5 ∣ (2 : ℕ) := (by decide : Nat.Prime 5).dvd_of_dvd_pow hfive
  norm_num at hbad

/-- The decimal logarithm of `2^(n^2)`, viewed as a point on the circle.
Math Workspace anchor: h-8576194e289e3b76 -/
def powersTwoLogOrbit (n : ℕ) : UnitAddTorus Unit :=
  fun _ => (logb 10 ((2 ^ (n ^ 2) : ℕ) : ℝ) : UnitAddCircle)

/-- The squared-time powers of two have uniformly distributed fractional decimal logarithms.
Math Workspace anchor: h-8576194e289e3b76 -/
theorem powersTwoLogOrbit_uniform : TorusUniformlyDistributed powersTwoLogOrbit := by
  refine (torus_weyl_criterion _).mpr fun k hk => ?_
  have hk₀ : k () ≠ 0 := fun h => hk (funext fun i => by cases i; exact h)
  have hmode (n : ℕ) : mFourier k (powersTwoLogOrbit n) =
      weylExp (((k () : ℤ) : ℝ) * logb 10 (2 : ℝ) * (n : ℝ) ^ 2) := by
    change mFourier k (fun _ => (logb 10 ((2 ^ (n ^ 2) : ℕ) : ℝ) : UnitAddCircle)) = _
    rw [torusFourier_apply_coe, Fintype.sum_unique]
    push_cast
    rw [logb_pow]
    push_cast
    congr 1
    ring
  change Tendsto (fun N => torusFourierMean powersTwoLogOrbit k N) atTop (𝓝 0)
  simpa only [torusFourierMean, hmode, zero_mul, add_zero] using
    irrational_quadratic_weyl_mean (irrational_logb_ten_two.intCast_mul hk₀) 0 0

private theorem unitCircleRepresentative_fract (x : ℝ) :
    unitCircleRepresentative (x : UnitAddCircle) = Int.fract x := by
  have hzero : ((↑⌊x⌋ : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊x⌋, by simp⟩
  have hcoe : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [Int.fract, AddCircle.coe_sub, hzero, sub_zero]
  rw [← hcoe]
  exact unitCircleRepresentative_coe ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem two_fract_logb : Int.fract (logb 10 (2 : ℝ)) = logb 10 (2 : ℝ) := by
  apply Int.fract_eq_self.mpr
  have h₀ := logb_nonneg ten_gt_one (show (1 : ℝ) ≤ 2 by norm_num)
  have h₁ := logb_lt_logb ten_gt_one (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) < 10 by norm_num)
  exact ⟨h₀, by rwa [logb_self_eq_one ten_gt_one] at h₁⟩

private theorem leading_prefix_powersTwo_iff {d : ℕ} (hd : 10 ≤ d) (hd' : d < 100)
    (hinit : logb 10 (2 : ℝ) ∉ Set.Ico (prefixLower d) (prefixUpper d)) (n : ℕ) :
    leadingTwoDecimalDigits d (2 ^ ((n + 1) ^ 2)) ↔
      powersTwoLogOrbit (n + 1) ∈
        torusHalfOpenBox (fun _ => prefixLower d) (fun _ => prefixUpper d) := by
  rw [torusHalfOpenBox, Set.mem_pi]
  simp only [Set.mem_univ, true_implies]
  change leadingTwoDecimalDigits d (2 ^ ((n + 1) ^ 2)) ↔ ∀ i : Unit,
    unitCircleRepresentative (powersTwoLogOrbit (n + 1) i) ∈
      Set.Ico (prefixLower d) (prefixUpper d)
  have hforall (Y : Prop) : (∀ _ : Unit, Y) ↔ Y := ⟨fun h => h (), fun h _ => h⟩
  simp only [powersTwoLogOrbit, unitCircleRepresentative_fract, hforall]
  cases n with
  | zero =>
    change leadingTwoDecimalDigits d 2 ↔
      Int.fract (logb 10 (2 : ℝ)) ∈ Set.Ico (prefixLower d) (prefixUpper d)
    rw [two_fract_logb]
    refine ⟨?_, fun h => (hinit h).elim⟩
    rintro ⟨j, hj, _⟩
    have hpow : 1 ≤ (10 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have hle : d ≤ d * 10 ^ j := by simpa using Nat.mul_le_mul_left d hpow
    omega
  | succ n =>
    have he : 4 ≤ (n.succ + 1) ^ 2 := by
      calc
        4 = (2 : ℕ) ^ 2 := rfl
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
    have hx : 10 ≤ (2 : ℕ) ^ ((n.succ + 1) ^ 2) :=
      (by decide : 10 ≤ (2 : ℕ) ^ 4).trans (Nat.pow_le_pow_right (by decide) he)
    exact leadingTwoDecimalDigits_iff_fract_logb hd hd' hx

/-- The proportion of `2^(n^2)` starting with a given two-digit prefix, for `1 ≤ n ≤ N`.
Math Workspace anchor: h-8576194e289e3b76 -/
def powersTwoPrefixFrequency (d N : ℕ) : ℝ := by
  classical
  exact (((range N).filter (fun n => leadingTwoDecimalDigits d (2 ^ ((n + 1) ^ 2)))).card : ℝ) / (N : ℝ)

private theorem powersTwoPrefixFrequency_tendsto {d : ℕ} (hd : 10 ≤ d) (hd' : d < 100)
    (hinit : logb 10 (2 : ℝ) ∉ Set.Ico (prefixLower d) (prefixUpper d)) :
    Tendsto (powersTwoPrefixFrequency d) atTop (𝓝 (logb 10 (((d : ℝ) + 1) / (d : ℝ)))) := by
  classical
  obtain ⟨ha, hab, hb⟩ := prefix_bounds hd hd'
  have ht := powersTwoLogOrbit_uniform (fun _ => prefixLower d) (fun _ => prefixUpper d)
    (fun _ => ha) (fun _ => hab) (fun _ => hb)
  have heq (N : ℕ) :
      torusBoxFrequency powersTwoLogOrbit (fun _ => prefixLower d) (fun _ => prefixUpper d) N =
        powersTwoPrefixFrequency d N := by
    unfold powersTwoPrefixFrequency torusBoxFrequency
    have hfilter :
        (range N).filter (fun n => powersTwoLogOrbit (n + 1) ∈
          torusHalfOpenBox (fun _ => prefixLower d) (fun _ => prefixUpper d)) =
        (range N).filter (fun n => leadingTwoDecimalDigits d (2 ^ ((n + 1) ^ 2))) := by
      ext n
      simp only [mem_filter]
      exact and_congr_right fun _ => (leading_prefix_powersTwo_iff hd hd' hinit n).symm
    rw [hfilter]
  have hlength : prefixUpper d - prefixLower d = logb 10 (((d : ℝ) + 1) / (d : ℝ)) := by
    have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    unfold prefixLower prefixUpper
    rw [logb_div (by positivity) (by norm_num), logb_div hd₀.ne' (by norm_num),
      logb_div (by positivity) hd₀.ne']
    ring
  simpa only [Fintype.prod_unique, hlength] using ht.congr heq

/-- Exercise 12.4. The asymptotic frequency of the prefix twelve.
Math Workspace anchor: h-8576194e289e3b76 -/
theorem powersTwoPrefixFrequency_twelve :
    Tendsto (powersTwoPrefixFrequency 12) atTop (𝓝 (logb 10 (13 / 12))) := by
  have hinit : logb 10 (2 : ℝ) ∉ Set.Ico (prefixLower 12) (prefixUpper 12) := by
    intro h
    have hlt : logb 10 (2 : ℝ) < logb 10 (13 / 10) := by
      simpa only [prefixUpper, Nat.cast_ofNat, show (12 : ℝ) + 1 = 13 by norm_num] using h.2
    have hbad := (logb_lt_logb_iff ten_gt_one (by norm_num) (by norm_num)).mp hlt
    norm_num at hbad
  simpa [show (12 : ℝ) + 1 = 13 by norm_num] using
    (powersTwoPrefixFrequency_tendsto (d := 12) (by decide) (by decide) hinit)

/-- Exercise 12.4. The asymptotic frequency of the prefix ninety.
Math Workspace anchor: h-8576194e289e3b76 -/
theorem powersTwoPrefixFrequency_ninety :
    Tendsto (powersTwoPrefixFrequency 90) atTop (𝓝 (logb 10 (91 / 90))) := by
  have hinit : logb 10 (2 : ℝ) ∉ Set.Ico (prefixLower 90) (prefixUpper 90) := by
    intro h
    have hle : logb 10 (9 : ℝ) ≤ logb 10 (2 : ℝ) := by
      simpa [prefixLower, show (90 : ℝ) / 10 = 9 by norm_num] using h.1
    have hbad := (logb_le_logb ten_gt_one (by norm_num) (by norm_num)).mp hle
    norm_num at hbad
  simpa [show (90 : ℝ) + 1 = 91 by norm_num] using
    (powersTwoPrefixFrequency_tendsto (d := 90) (by decide) (by decide) hinit)

/-- The prefix twelve occurs more often than the prefix ninety.
Math Workspace anchor: h-8576194e289e3b76 -/
theorem powersTwoPrefixFrequency_comparison :
    logb 10 (91 / 90 : ℝ) < logb 10 (13 / 12 : ℝ) :=
  logb_lt_logb ten_gt_one (by norm_num) (by norm_num)

/-! ## First significant decimal digits -/

/-- A number's first significant decimal digit is specified by an integer power of ten.
Math Workspace anchor: h-39749bc2051745f5 -/
def leadingDecimalDigit (d : ℕ) (x : ℝ) : Prop :=
  ∃ k : ℤ, (d : ℝ) * (10 : ℝ) ^ k ≤ x ∧ x < ((d : ℝ) + 1) * (10 : ℝ) ^ k

/-- Separating the floor and fractional part of the decimal logarithm gives the decimal scale
and the significand.
Math Workspace anchor: h-39749bc2051745f5 -/
theorem decimalLog_decomposition {x : ℝ} (hx : 0 < x) :
    x = (10 : ℝ) ^ ⌊logb 10 x⌋ * (10 : ℝ) ^ Int.fract (logb 10 x) := by
  have h₁ : (10 : ℝ) ≠ 1 := by norm_num
  calc
    x = (10 : ℝ) ^ logb 10 x := (rpow_logb (by norm_num) h₁ hx).symm
    _ = _ := by
      rw [← rpow_intCast, ← rpow_add (by norm_num : (0 : ℝ) < 10), add_comm,
        Int.fract_add_floor]

private theorem first_digit_logb_bounds {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    0 ≤ logb 10 (d : ℝ) ∧ logb 10 (d : ℝ) ≤ logb 10 ((d : ℝ) + 1) ∧
      logb 10 ((d : ℝ) + 1) ≤ 1 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdR' : (d : ℝ) + 1 ≤ 10 := by exact_mod_cast (show d + 1 ≤ 10 by omega)
  refine ⟨logb_nonneg ten_gt_one hdR,
    logb_le_logb_of_le ten_gt_one (by linarith) (by linarith), ?_⟩
  calc
    _ ≤ logb 10 (10 : ℝ) := logb_le_logb_of_le ten_gt_one (by linarith) hdR'
    _ = 1 := logb_self_eq_one ten_gt_one

/-- A first significant decimal digit is specified by a half-open interval of the
fractional decimal logarithm.
Math Workspace anchor: h-39749bc2051745f5 -/
theorem leadingDecimalDigit_iff_fract_logb {d : ℕ} {x : ℝ}
    (hx : 0 < x) (hd : 1 ≤ d) (hd' : d ≤ 9) :
    leadingDecimalDigit d x ↔
      Int.fract (logb 10 x) ∈ Set.Ico (logb 10 (d : ℝ)) (logb 10 ((d : ℝ) + 1)) := by
  let t := logb 10 x
  have hten : (0 : ℝ) < 10 := by norm_num
  have hten₁ : (10 : ℝ) ≠ 1 := by norm_num
  have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hnext : 0 < (d : ℝ) + 1 := by positivity
  have hscale (k : ℤ) :
      ((d : ℝ) * (10 : ℝ) ^ k ≤ x ∧ x < ((d : ℝ) + 1) * (10 : ℝ) ^ k) ↔
        t - (k : ℝ) ∈ Set.Ico (logb 10 (d : ℝ)) (logb 10 ((d : ℝ) + 1)) := by
    have hpow : (0 : ℝ) < (10 : ℝ) ^ k := zpow_pos hten _
    have hlogpow : logb 10 ((10 : ℝ) ^ k) = (k : ℝ) := by
      rw [← rpow_intCast, logb_rpow hten hten₁]
    rw [Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add, ← hlogpow,
      ← logb_mul hd₀.ne' hpow.ne', ← logb_mul hnext.ne' hpow.ne']
    change _ ↔ logb 10 ((d : ℝ) * (10 : ℝ) ^ k) ≤ logb 10 x ∧
      logb 10 x < logb 10 (((d : ℝ) + 1) * (10 : ℝ) ^ k)
    rw [logb_le_logb ten_gt_one (mul_pos hd₀ hpow) hx,
      logb_lt_logb_iff ten_gt_one hx (mul_pos hnext hpow)]
  constructor
  · rintro ⟨k, hk⟩
    have hmem := (hscale k).mp hk
    obtain ⟨ha, _, hb⟩ := first_digit_logb_bounds hd hd'
    have hunit : t - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨ha.trans hmem.1, hmem.2.trans_le hb⟩
    have hfrac : Int.fract t = t - (k : ℝ) := by
      simpa only [Int.fract_sub_intCast] using Int.fract_eq_self.mpr hunit
    change Int.fract t ∈ _
    rw [hfrac]
    exact hmem
  · intro h
    exact ⟨⌊t⌋, (hscale ⌊t⌋).mpr h⟩

/-- The decimal logarithms of a real sequence, projected to the circle.
Math Workspace anchor: h-b674f97e04147e0c -/
def decimalLogOrbit (x : ℕ → ℝ) (n : ℕ) : UnitAddTorus Unit :=
  fun _ => (logb 10 (x n) : UnitAddCircle)

/-- The proportion of the first `N` positive indices with the given first digit.
Math Workspace anchor: h-b674f97e04147e0c -/
def leadingDecimalDigitFrequency (x : ℕ → ℝ) (d N : ℕ) : ℝ := by
  classical
  exact (((range N).filter (fun n => leadingDecimalDigit d (x (n + 1)))).card : ℝ) / (N : ℝ)

/-- Uniform fractional decimal logarithms give the logarithmic first-digit law.
Math Workspace anchor: h-b674f97e04147e0c -/
theorem leadingDecimalDigitFrequency_of_log_uniform {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (h : TorusUniformlyDistributed (decimalLogOrbit x)) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    Tendsto (leadingDecimalDigitFrequency x d) atTop (𝓝 (logb 10 (1 + 1 / (d : ℝ)))) := by
  classical
  let a : Unit → ℝ := fun _ => logb 10 (d : ℝ)
  let b : Unit → ℝ := fun _ => logb 10 ((d : ℝ) + 1)
  obtain ⟨ha, hab, hb⟩ := first_digit_logb_bounds hd hd'
  have ht := h a b (fun _ => ha) (fun _ => hab) (fun _ => hb)
  have hmem (n : ℕ) :
      decimalLogOrbit x n ∈ torusHalfOpenBox a b ↔ leadingDecimalDigit d (x n) := by
    rw [torusHalfOpenBox, Set.mem_pi, leadingDecimalDigit_iff_fract_logb (hx n) hd hd']
    simp only [Set.mem_univ, true_implies]
    change (∀ _ : Unit, unitCircleRepresentative (logb 10 (x n) : UnitAddCircle) ∈
      Set.Ico (a ()) (b ())) ↔ _
    simp only [a, b, unitCircleRepresentative_fract]
    exact ⟨fun h => h (), fun h _ => h⟩
  have heq (N : ℕ) :
      torusBoxFrequency (decimalLogOrbit x) a b N = leadingDecimalDigitFrequency x d N := by
    unfold torusBoxFrequency leadingDecimalDigitFrequency
    simp only [hmem]
  have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlength : b () - a () = logb 10 (1 + 1 / (d : ℝ)) := by
    dsimp [a, b]
    rw [← logb_div (by positivity) hd₀.ne']
    congr 1
    field_simp
  simpa only [Fintype.prod_unique, hlength] using ht.congr heq

/-- The powers `2^(n^2)` follow the logarithmic first-digit law for every digit from one to nine.
Math Workspace anchor: h-b674f97e04147e0c -/
theorem powersTwo_firstDigitFrequency {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    Tendsto (leadingDecimalDigitFrequency (fun n => ((2 ^ (n ^ 2) : ℕ) : ℝ)) d)
      atTop (𝓝 (logb 10 (1 + 1 / (d : ℝ)))) :=
  leadingDecimalDigitFrequency_of_log_uniform (fun n => by positivity)
    powersTwoLogOrbit_uniform hd hd'

end

end MathLibrary.ClassicalNumberTheory
