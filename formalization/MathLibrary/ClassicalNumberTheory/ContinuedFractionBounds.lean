import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A continued-fraction cylinder and Fibonacci bounds for convergents -/

namespace MathLibrary.ClassicalNumberTheory

open GenContFract Real

noncomputable section

/-- The finite continued fraction `[0; 2, 1]`.
Math Workspace anchor: h-aabf73852a6da478 -/
def zeroTwoOneFraction : GenContFract ℚ :=
  ⟨0, Stream'.Seq.ofList [⟨1, 2⟩, ⟨1, 1⟩]⟩

/-- The continuants of the finite prefix, starting at index zero.
Math Workspace anchor: h-aabf73852a6da478 -/
theorem zeroTwoOne_continuants :
    zeroTwoOneFraction.conts 0 = ⟨0, 1⟩ ∧ zeroTwoOneFraction.conts 1 = ⟨1, 2⟩ ∧
      zeroTwoOneFraction.conts 2 = ⟨1, 3⟩ := by
  have h₀ : zeroTwoOneFraction.s.get? 0 = some ⟨1, 2⟩ := rfl
  have h₁ : zeroTwoOneFraction.s.get? 1 = some ⟨1, 1⟩ := rfl
  have hh : zeroTwoOneFraction.h = 0 := rfl
  have c₀ : zeroTwoOneFraction.conts 0 = ⟨0, 1⟩ := by
    rw [zeroth_cont_eq_h_one, hh]
  have c₁ : zeroTwoOneFraction.conts 1 = ⟨1, 2⟩ := by
    rw [first_cont_eq h₀, hh]
    norm_num
  have c₂ : zeroTwoOneFraction.conts 2 = ⟨1, 3⟩ := by
    have hc := conts_recurrence (n := 0) h₁ c₀ c₁
    norm_num at hc
    exact hc
  exact ⟨c₀, c₁, c₂⟩

/-- The endpoint formulas for the prefix yield one third and two fifths, at distance one fifteenth.
Math Workspace anchor: h-aabf73852a6da478 -/
theorem zeroTwoOne_endpoints :
    zeroTwoOneFraction.convs 2 = 1 / 3 ∧
      (zeroTwoOneFraction.nums 2 + zeroTwoOneFraction.nums 1) /
        (zeroTwoOneFraction.dens 2 + zeroTwoOneFraction.dens 1) = 2 / 5 ∧
      (2 / 5 : ℝ) - 1 / 3 = 1 / 15 := by
  obtain ⟨_, c₁, c₂⟩ := zeroTwoOne_continuants
  norm_num [GenContFract.convs, num_eq_conts_a, den_eq_conts_b, c₁, c₂]

/-- The continued-fraction computation starts with `[0; 2, 1]`.
Math Workspace anchor: h-aabf73852a6da478 -/
def hasZeroTwoOnePrefix (x : ℝ) : Prop :=
  (GenContFract.of x).h = 0 ∧ (GenContFract.of x).s.get? 0 = some ⟨1, 2⟩ ∧
    (GenContFract.of x).s.get? 1 = some ⟨1, 1⟩

private theorem irrational_fract {x : ℝ} (hx : Irrational x) : Irrational (Int.fract x) :=
  hx.sub_intCast ⌊x⌋

private theorem zeroTwoOne_iff_floors {x : ℝ} (hx : Irrational x) :
    hasZeroTwoOnePrefix x ↔ ⌊x⌋ = 0 ∧ ⌊(Int.fract x)⁻¹⌋ = 2 ∧
      ⌊(Int.fract ((Int.fract x)⁻¹))⁻¹⌋ = 1 := by
  rw [hasZeroTwoOnePrefix, of_h_eq_floor, of_s_succ x 0]
  change ((⌊x⌋ : ℝ) = 0 ∧
      (GenContFract.of x).s.head = some ⟨1, 2⟩ ∧
      (GenContFract.of ((Int.fract x)⁻¹)).s.head = some ⟨1, 1⟩) ↔ _
  rw [of_s_head (irrational_fract hx).ne_zero,
    of_s_head (irrational_fract (irrational_fract hx).inv).ne_zero]
  simp only [Option.some.injEq, GenContFract.Pair.mk.injEq, true_and]
  norm_cast

/-- Exercise 13.3. The irrational points with prefix `[0; 2, 1]` form the claimed open interval.
Math Workspace anchor: h-aabf73852a6da478 -/
theorem zeroTwoOnePrefix_iff {x : ℝ} (hx : Irrational x) :
    hasZeroTwoOnePrefix x ↔ x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 5) := by
  rw [zeroTwoOne_iff_floors hx]
  let y := (Int.fract x)⁻¹
  let z := (Int.fract y)⁻¹
  change (⌊x⌋ = 0 ∧ ⌊y⌋ = 2 ∧ ⌊z⌋ = 1) ↔ _
  have hfx : 0 < Int.fract x :=
    lt_of_le_of_ne (Int.fract_nonneg x) (irrational_fract hx).ne_zero.symm
  have hfy : 0 < Int.fract y :=
    lt_of_le_of_ne (Int.fract_nonneg y) (irrational_fract (irrational_fract hx).inv).ne_zero.symm
  have hyinv (h₀ : ⌊x⌋ = 0) : y = 1 / x := by
    simp [y, Int.fract, h₀, one_div]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    have hxpos : 0 < x := by simpa [Int.fract, h₀] using hfx
    have hyhi : y < 3 := by
      have h := (Int.floor_eq_iff.mp h₁).2
      norm_num at h
      exact h
    have hzhi : z < 2 := by
      have h := (Int.floor_eq_iff.mp h₂).2
      norm_num at h
      exact h
    have hhalf : (1 : ℝ) / 2 < Int.fract y := by
      have hi : 1 / Int.fract y < 2 := by simpa only [z, one_div] using hzhi
      linarith [(div_lt_iff₀ hfy).mp hi]
    have hylo : (5 : ℝ) / 2 < y := by
      rw [Int.fract, h₁] at hhalf
      push_cast at hhalf
      linarith
    rw [hyinv h₀] at hyhi hylo
    exact ⟨by linarith [(div_lt_iff₀ hxpos).mp hyhi], by linarith [(lt_div_iff₀ hxpos).mp hylo]⟩
  · rintro ⟨hxlo, hxhi⟩
    have hxpos : 0 < x := by linarith
    have h₀ : ⌊x⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨hxpos.le, by linarith⟩
    have hylo : (5 : ℝ) / 2 < y := by
      rw [hyinv h₀]
      exact (lt_div_iff₀ hxpos).mpr (by linarith)
    have hyhi : y < 3 := by
      rw [hyinv h₀]
      exact (div_lt_iff₀ hxpos).mpr (by linarith)
    have h₁ : ⌊y⌋ = 2 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      exact ⟨by linarith, hyhi⟩
    have hhalf : (1 : ℝ) / 2 < Int.fract y := by
      rw [Int.fract, h₁]
      push_cast
      linarith
    have hzlo : 1 ≤ z := by
      change 1 ≤ (Int.fract y)⁻¹
      rw [← one_div]
      exact (le_div_iff₀ hfy).mpr (by simpa using (Int.fract_lt_one y).le)
    have hzhi : z < 2 := by
      change (Int.fract y)⁻¹ < 2
      rw [← one_div]
      exact (div_lt_iff₀ hfy).mpr (by linarith)
    refine ⟨h₀, h₁, Int.floor_eq_iff.mpr ?_⟩
    norm_num
    exact ⟨hzlo, hzhi⟩

/-- The concrete input of Exercise 13.3 lies in the prefix interval.
Math Workspace anchor: h-aabf73852a6da478 -/
theorem sqrtTwoDivFour_hasZeroTwoOnePrefix : hasZeroTwoOnePrefix (√(2 : ℝ) / 4) := by
  have hi : Irrational (√(2 : ℝ) / 4) := by
    apply Irrational.of_mul_natCast 4
    convert irrational_sqrt_two using 1
    push_cast
    ring
  apply (zeroTwoOnePrefix_iff hi).mpr
  have hlo : (4 / 3 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : √(2 : ℝ) < 8 / 5 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

private theorem irrational_cf_not_terminatedAt {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬ (GenContFract.of x).TerminatedAt n := by
  intro hn
  obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat x).mp ⟨n, hn⟩
  exact hx.ne_rat q hq

/-- Exercise 13.4. The denominator at index `n` is at least Fibonacci number `n + 1`.
Math Workspace anchor: h-f4455b9abec1e325 -/
theorem irrational_cf_fib_le_den {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) ≤ (GenContFract.of x).dens n :=
  succ_nth_fib_le_of_nth_den (Or.inr (irrational_cf_not_terminatedAt hx (n - 1)))

private theorem irrational_cf_den_pos {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < (GenContFract.of x).dens n := by
  exact lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos) (irrational_cf_fib_le_den hx n)

/-- The first denominator equals the zeroth precisely when the first positive-index
partial quotient is one.
Math Workspace anchor: h-f4455b9abec1e325 -/
theorem cf_first_den_eq_zeroth_iff {x a : ℝ}
    (ha : (GenContFract.of x).s.get? 0 = some ⟨1, a⟩) :
    (GenContFract.of x).dens 1 = (GenContFract.of x).dens 0 ↔ a = 1 := by
  rw [first_den_eq ha, zeroth_den_eq_one]

/-- Starting at index one, every denominator of an irrational input is strictly
less than its successor.
Math Workspace anchor: h-f4455b9abec1e325 -/
theorem irrational_cf_den_strict_after_first {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).dens (n + 1) < (GenContFract.of x).dens (n + 2) := by
  let g := GenContFract.of x
  have hne : g.s.get? (n + 1) ≠ none := irrational_cf_not_terminatedAt hx (n + 1)
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hne
  have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hgp)
  have hb : 1 ≤ gp.b := of_one_le_get?_partDen (partDen_eq_s_b hgp)
  have hrec := dens_recurrence hgp (rfl : g.dens n = g.dens n)
    (rfl : g.dens (n + 1) = g.dens (n + 1))
  rw [ha, one_mul] at hrec
  change g.dens (n + 1) < g.dens (n + 2)
  rw [hrec]
  have hmul : g.dens (n + 1) ≤ gp.b * g.dens (n + 1) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (irrational_cf_den_pos hx (n + 1)).le
  exact lt_add_of_le_of_pos hmul (irrational_cf_den_pos hx n)

/-- Exercise 13.4. The convergent error is strictly bounded by the reciprocal
of the two consecutive Fibonacci lower bounds.
Math Workspace anchor: h-f4455b9abec1e325 -/
theorem irrational_cf_error_lt_fib_bound {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - (GenContFract.of x).convs n| <
      1 / ((Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ)) := by
  let g := GenContFract.of x
  let R : ℚ := 1 / ((Nat.fib (n + 1) : ℚ) * (Nat.fib (n + 2) : ℚ))
  have hR : (R : ℝ) = 1 / ((Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ)) := by
    simp only [R, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
  have h₁ : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr n.succ_pos
  have h₂ : (0 : ℝ) < (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (show 0 < n + 2 by omega)
  have hden : (Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ) ≤
      g.dens n * g.dens (n + 1) :=
    mul_le_mul (irrational_cf_fib_le_den hx n) (irrational_cf_fib_le_den hx (n + 1))
      h₂.le (irrational_cf_den_pos hx n).le
  have hle : |x - g.convs n| ≤ (R : ℝ) := by
    rw [hR]
    exact (abs_sub_convs_le (irrational_cf_not_terminatedAt hx n)).trans
      (one_div_le_one_div_of_le (mul_pos h₁ h₂) hden)
  obtain ⟨r, hr⟩ := exists_rat_eq_nth_conv (v := x) (n := n)
  have hirr : Irrational |x - g.convs n| := by
    change Irrational |x - (GenContFract.of x).convs n|
    rw [hr]
    have hs : Irrational (x - (r : ℝ)) := hx.sub_ratCast r
    by_cases hp : 0 ≤ x - (r : ℝ)
    · rw [abs_of_nonneg hp]
      exact hs
    · rw [abs_of_neg (lt_of_not_ge hp)]
      exact hs.neg
  rw [← hR]
  exact lt_of_le_of_ne hle (hirr.ne_rat R)

end

end MathLibrary.ClassicalNumberTheory
