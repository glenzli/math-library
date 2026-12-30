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

end

end MathLibrary.ClassicalNumberTheory
