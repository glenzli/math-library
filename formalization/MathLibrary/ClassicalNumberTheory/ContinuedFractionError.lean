import MathLibrary.ClassicalNumberTheory.ContinuedFractionBounds
import MathLibrary.ClassicalNumberTheory.ContinuedFractionExamples
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.RingTheory.Coprime.Basic

/-! # Signed convergent errors and the continued fraction of negative square root of two -/

namespace MathLibrary.ClassicalNumberTheory

open Filter GenContFract Real
open scoped Topology

noncomputable section

/-- The complete quotients in the textbook's indexing, with index zero the original input.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
def cfCompleteQuotient (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (Int.fract (cfCompleteQuotient x n))⁻¹

/-- For irrational input all the complete quotients are irrational.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cfCompleteQuotient_irrational {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Irrational (cfCompleteQuotient x n) := by
  induction n with
  | zero => exact hx
  | succ n hn => exact (hn.sub_intCast ⌊cfCompleteQuotient x n⌋).inv

private theorem cf_fract_pos {x : ℝ} (hx : Irrational x) : 0 < Int.fract x :=
  lt_of_le_of_ne (Int.fract_nonneg x) (hx.sub_intCast ⌊x⌋).ne_zero.symm

/-- Every complete quotient at a positive index is greater than one.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cfCompleteQuotient_succ_gt_one {x : ℝ} (hx : Irrational x) (n : ℕ) :
    1 < cfCompleteQuotient x (n + 1) := by
  change 1 < (Int.fract (cfCompleteQuotient x n))⁻¹
  rw [← one_div]
  exact (lt_div_iff₀ (cf_fract_pos (cfCompleteQuotient_irrational hx n))).mpr (by
    simpa only [one_mul] using Int.fract_lt_one (cfCompleteQuotient x n))

/-- The complete quotients recover the integer and fractional parts in Mathlib's stream.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cfCompleteQuotient_stream {x : ℝ} (hx : Irrational x) (n : ℕ) :
    IntFractPair.stream x n = some (IntFractPair.of (cfCompleteQuotient x n)) := by
  induction n with
  | zero => exact IntFractPair.stream_zero x
  | succ n hn =>
    exact IntFractPair.stream_succ_of_some hn
      (cf_fract_pos (cfCompleteQuotient_irrational hx n)).ne'

private theorem cf_part_quotient {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).s.get? n = some ⟨1, (⌊cfCompleteQuotient x (n + 1)⌋ : ℝ)⟩ :=
  get?_of_eq_some_of_succ_get?_intFractPair_stream (cfCompleteQuotient_stream hx (n + 1))

/-- The exact value obtained by substituting the complete quotient after the convergent.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cf_tail_value {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    let t := cfCompleteQuotient x (n + 1)
    x = (g.nums n * t + (g.contsAux n).a) / (g.dens n * t + (g.contsAux n).b) := by
  have hfr := (cf_fract_pos (cfCompleteQuotient_irrational hx n)).ne'
  simpa only [GenContFract.compExactValue, IntFractPair.of, if_neg hfr,
    GenContFract.nextConts, GenContFract.nextNum, GenContFract.nextDen,
    one_mul, mul_one, num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux,
    cfCompleteQuotient, mul_comm] using
    compExactValue_correctness_of_stream_eq_some (cfCompleteQuotient_stream hx n)

/-- The signed difference in equation (13.3), with the previous denominator taken from
`contsAux` so that it is zero at index zero.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cf_signed_convergent_error {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    let t := cfCompleteQuotient x (n + 1)
    x - g.convs n = (-1 : ℝ) ^ n / (g.dens n * (g.dens n * t + (g.contsAux n).b)) := by
  have hfr := (cf_fract_pos (cfCompleteQuotient_irrational hx n)).ne'
  simpa only [IntFractPair.of, if_neg hfr, den_eq_conts_b, nth_cont_eq_succ_nth_contAux,
    cfCompleteQuotient, mul_comm] using sub_convs_eq (cfCompleteQuotient_stream hx n)

private theorem cf_den_pos {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < (GenContFract.of x).dens n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos)
    (irrational_cf_fib_le_den hx n)

private theorem cf_error_den_pos {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    0 < g.dens n *
      (g.dens n * cfCompleteQuotient x (n + 1) + (g.contsAux n).b) :=
  mul_pos (cf_den_pos hx n)
    (add_pos_of_pos_of_nonneg
      (mul_pos (cf_den_pos hx n) (zero_lt_one.trans (cfCompleteQuotient_succ_gt_one hx n)))
      zero_le_of_contsAux_b)

/-- The two strict reciprocal bounds in equation (13.4).
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cf_convergent_error_bounds {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    1 / (g.dens n * (g.dens (n + 1) + g.dens n)) < |x - g.convs n| ∧
      |x - g.convs n| < 1 / (g.dens n * g.dens (n + 1)) := by
  let g := GenContFract.of x
  let t := cfCompleteQuotient x (n + 1)
  let b := g.dens n
  let next := g.dens (n + 1)
  let prev := (g.contsAux n).b
  have hb : 0 < b := cf_den_pos hx n
  have hn : 0 < next := cf_den_pos hx (n + 1)
  have hrec : next = (⌊t⌋ : ℝ) * b + prev := by
    have step := contsAux_recurrence (cf_part_quotient hx n)
      (rfl : g.contsAux n = g.contsAux n) (rfl : g.contsAux (n + 1) = g.contsAux (n + 1))
    simpa only [g, t, b, next, prev, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, one_mul]
      using congrArg GenContFract.Pair.b step
  have htlo : (⌊t⌋ : ℝ) < t :=
    lt_of_le_of_ne (Int.floor_le t) ((cfCompleteQuotient_irrational hx (n + 1)).ne_int ⌊t⌋).symm
  have hlo : next < b * t + prev := by
    rw [hrec, mul_comm (⌊t⌋ : ℝ)]
    simpa only [add_comm prev] using add_lt_add_right (mul_lt_mul_of_pos_left htlo hb) prev
  have hhi : b * t + prev < next + b := by
    calc
      _ < b * ((⌊t⌋ : ℝ) + 1) + prev :=
        by simpa only [add_comm prev] using
          add_lt_add_right (mul_lt_mul_of_pos_left (Int.lt_floor_add_one t) hb) prev
      _ = _ := by rw [hrec]; ring
  have hvalue : x - g.convs n = (-1 : ℝ) ^ n / (b * (b * t + prev)) :=
    cf_signed_convergent_error hx n
  change 1 / (b * (next + b)) < |x - g.convs n| ∧ |x - g.convs n| < 1 / (b * next)
  rw [hvalue, abs_div, abs_neg_one_pow, abs_of_pos (cf_error_den_pos hx n)]
  exact ⟨one_div_lt_one_div_of_lt (mul_pos hb (hn.trans hlo)) (mul_lt_mul_of_pos_left hhi hb),
    one_div_lt_one_div_of_lt (mul_pos hb hn) (mul_lt_mul_of_pos_left hlo hb)⟩

/-- Even convergents lie below any irrational input and odd convergents lie above it.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cf_convergents_alternate {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).convs (2 * n) < x ∧
      x < (GenContFract.of x).convs (2 * n + 1) := by
  have he := cf_signed_convergent_error hx (2 * n)
  have ho := cf_signed_convergent_error hx (2 * n + 1)
  dsimp only at he ho
  have hp : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [hp] at he
  rw [pow_add, hp, pow_one, one_mul] at ho
  exact ⟨sub_pos.mp (he ▸ div_pos one_pos (cf_error_den_pos hx (2 * n))),
    sub_neg.mp (ho ▸ div_neg_of_neg_of_pos (by norm_num) (cf_error_den_pos hx (2 * n + 1)))⟩

/-- The even and odd streams of convergents each tend to the original real number.
Math Workspace anchor: h-0cf0dd97fa10ac16 -/
theorem cf_even_odd_convergence (x : ℝ) :
    Tendsto (fun n : ℕ => (GenContFract.of x).convs (2 * n)) atTop (𝓝 x) ∧
      Tendsto (fun n : ℕ => (GenContFract.of x).convs (2 * n + 1)) atTop (𝓝 x) := by
  have ht := GenContFract.of_convergence x
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun j => ⟨j, fun n hn => by omega⟩
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun j => ⟨j, fun n hn => by omega⟩
  exact ⟨ht.comp he, ht.comp ho⟩

private theorem one_lt_sqrtTwo : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem sqrtTwo_lt_two : √(2 : ℝ) < 2 :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem negSqrtTwo_floor : ⌊-√(2 : ℝ)⌋ = -2 := by
  apply Int.floor_eq_iff.mpr
  norm_num
  exact ⟨by linarith [sqrtTwo_lt_two], by linarith [one_lt_sqrtTwo]⟩

private theorem negSqrtTwo_firstTail_floor : ⌊1 + √(2 : ℝ) / 2⌋ = 1 := by
  apply Int.floor_eq_iff.mpr
  norm_num
  exact ⟨by linarith [one_lt_sqrtTwo], by linarith [sqrtTwo_lt_two]⟩

private theorem sqrtTwo_floor : ⌊√(2 : ℝ)⌋ = 1 := by
  have h := sqrtTwo_continuedFraction.1
  rw [GenContFract.of_h_eq_floor] at h
  exact_mod_cast h

/-- The first three complete quotients after the initial input in Exercise 13.5.
Math Workspace anchor: h-5bd407ee1eaa7f54 -/
theorem negSqrtTwo_completeQuotients :
    cfCompleteQuotient (-√(2 : ℝ)) 1 = 1 + √2 / 2 ∧
      cfCompleteQuotient (-√(2 : ℝ)) 2 = √2 ∧
      cfCompleteQuotient (-√(2 : ℝ)) 3 = √2 + 1 := by
  have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : cfCompleteQuotient (-√(2 : ℝ)) 1 = 1 + √2 / 2 := by
    change (Int.fract (-√(2 : ℝ)))⁻¹ = _
    rw [Int.fract, negSqrtTwo_floor]
    push_cast
    have hn : -√(2 : ℝ) - -2 ≠ 0 := by linarith [sqrtTwo_lt_two]
    field_simp [hn]
    nlinarith [hs]
  have h₂ : cfCompleteQuotient (-√(2 : ℝ)) 2 = √2 := by
    change (Int.fract (cfCompleteQuotient (-√(2 : ℝ)) 1))⁻¹ = _
    rw [h₁, Int.fract, negSqrtTwo_firstTail_floor]
    push_cast
    have hn : √(2 : ℝ) ≠ 0 := by linarith [one_lt_sqrtTwo]
    have hsub : 1 + √(2 : ℝ) / 2 - 1 = √2 / 2 := by ring
    rw [hsub]
    field_simp [hn]
    nlinarith [hs]
  have h₃ : cfCompleteQuotient (-√(2 : ℝ)) 3 = √2 + 1 := by
    change (Int.fract (cfCompleteQuotient (-√(2 : ℝ)) 2))⁻¹ = _
    rw [h₂]
    exact sqrtTwo_completeQuotients.1
  exact ⟨h₁, h₂, h₃⟩

/-- Exercise 13.5. The first four coefficients for negative square root of two.
Math Workspace anchor: h-5bd407ee1eaa7f54 -/
theorem negSqrtTwo_firstFour_coefficients :
    let g := GenContFract.of (-√(2 : ℝ))
    g.h = -2 ∧ g.s.get? 0 = some ⟨1, 1⟩ ∧ g.s.get? 1 = some ⟨1, 1⟩ ∧
      g.s.get? 2 = some ⟨1, 2⟩ := by
  obtain ⟨h₁, h₂, h₃⟩ := negSqrtTwo_completeQuotients
  have hf₃ : ⌊√(2 : ℝ) + 1⌋ = 2 := by rw [Int.floor_add_one, sqrtTwo_floor]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [of_h_eq_floor, negSqrtTwo_floor]; norm_num
  · simpa only [h₁, negSqrtTwo_firstTail_floor, Int.cast_one] using
      cf_part_quotient irrational_sqrt_two.neg 0
  · simpa only [h₂, sqrtTwo_floor, Int.cast_one] using
      cf_part_quotient irrational_sqrt_two.neg 1
  · simpa only [h₃, hf₃, Int.cast_ofNat] using
      cf_part_quotient irrational_sqrt_two.neg 2

/-- The first four convergents of negative square root of two.
Math Workspace anchor: h-5bd407ee1eaa7f54 -/
theorem negSqrtTwo_firstFour_convergents :
    let g := GenContFract.of (-√(2 : ℝ))
    g.convs 0 = -2 ∧ g.convs 1 = -1 ∧ g.convs 2 = -(3 / 2) ∧ g.convs 3 = -(7 / 5) := by
  let g := GenContFract.of (-√(2 : ℝ))
  obtain ⟨hh, h₀, h₁, h₂⟩ := negSqrtTwo_firstFour_coefficients
  have c₀ : g.conts 0 = ⟨-2, 1⟩ := by rw [zeroth_cont_eq_h_one, hh]
  have c₁ : g.conts 1 = ⟨-1, 1⟩ := by rw [first_cont_eq h₀, hh]; norm_num
  have c₂ : g.conts 2 = ⟨-3, 2⟩ := by
    have hc := conts_recurrence (n := 0) h₁ c₀ c₁
    norm_num at hc
    exact hc
  have c₃ : g.conts 3 = ⟨-7, 5⟩ := by
    have hc := conts_recurrence (n := 1) h₂ c₁ c₂
    norm_num at hc
    exact hc
  change g.convs 0 = -2 ∧ g.convs 1 = -1 ∧ g.convs 2 = -(3 / 2) ∧ g.convs 3 = -(7 / 5)
  norm_num [GenContFract.convs, num_eq_conts_a, den_eq_conts_b, c₀, c₁, c₂, c₃]

/-- The even-lower and odd-upper rule for negative square root of two at every index.
Math Workspace anchor: h-5bd407ee1eaa7f54 -/
theorem negSqrtTwo_convergents_alternate (n : ℕ) :
    let g := GenContFract.of (-√(2 : ℝ))
    g.convs (2 * n) < -√2 ∧ -√2 < g.convs (2 * n + 1) :=
  cf_convergents_alternate irrational_sqrt_two.neg n

/-! ## Continuant recurrence and determinants -/

private theorem cf_not_terminatedAt {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬ (GenContFract.of x).TerminatedAt n := by
  rw [GenContFract.terminatedAt_iff_s_none, cf_part_quotient hx n]
  exact Option.some_ne_none _

/-- The initial previous pair and the zeroth numerator and denominator in (13.1).
Math Workspace anchor: h-0ba31924371b8c2b -/
theorem cf_continuants_initial (x : ℝ) :
    let g := GenContFract.of x
    g.contsAux 0 = ⟨1, 0⟩ ∧ g.nums 0 = (⌊x⌋ : ℝ) * 1 + 0 ∧
      g.dens 0 = (⌊x⌋ : ℝ) * 0 + 1 := by
  simp [zeroth_contAux_eq_one_zero, zeroth_num_eq_h, of_h_eq_floor, zeroth_den_eq_one]

/-- The regular continued fraction recurrence (13.1) for the next numerator and denominator.
Math Workspace anchor: h-0ba31924371b8c2b -/
theorem cf_continuants_step {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    let a := (⌊cfCompleteQuotient x (n + 1)⌋ : ℝ)
    g.nums (n + 1) = a * g.nums n + (g.contsAux n).a ∧
      g.dens (n + 1) = a * g.dens n + (g.contsAux n).b := by
  have h := contsAux_recurrence (cf_part_quotient hx n) rfl rfl
  constructor
  · simpa only [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, one_mul] using congrArg Pair.a h
  · simpa only [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, one_mul] using congrArg Pair.b h

/-- The determinant of the current and previous continuants, including index zero.
Math Workspace anchor: h-0ba31924371b8c2b -/
theorem cf_current_previous_determinant {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    g.nums n * (g.contsAux n).b - (g.contsAux n).a * g.dens n = (-1 : ℝ) ^ (n + 1) := by
  let g := GenContFract.of x
  have hd : (g.contsAux n).a * (g.contsAux (n + 1)).b -
      (g.contsAux n).b * (g.contsAux (n + 1)).a = (-1 : ℝ) ^ n :=
    (SimpContFract.of x).determinant_aux (Or.inr (cf_not_terminatedAt hx (n - 1)))
  change g.nums n * (g.contsAux n).b - (g.contsAux n).a * g.dens n = _
  rw [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  calc
    _ = -((g.contsAux n).a * (g.contsAux (n + 1)).b -
          (g.contsAux n).b * (g.contsAux (n + 1)).a) := by ring
    _ = _ := by rw [hd, pow_succ]; ring

private theorem cf_contsAux_integral {x : ℝ} (hx : Irrational x) :
    ∀ n : ℕ, ∃ p q : ℤ, (GenContFract.of x).contsAux n = ⟨(p : ℝ), (q : ℝ)⟩
  | 0 => by exact ⟨1, 0, by simpa only [Int.cast_one, Int.cast_zero] using zeroth_contAux_eq_one_zero⟩
  | 1 => by
    refine ⟨⌊x⌋, 1, ?_⟩
    rw [first_contAux_eq_h_one, of_h_eq_floor, Int.cast_one]
  | n + 2 => by
    obtain ⟨p₀, q₀, h₀⟩ := cf_contsAux_integral hx n
    obtain ⟨p₁, q₁, h₁⟩ := cf_contsAux_integral hx (n + 1)
    let a := ⌊cfCompleteQuotient x (n + 1)⌋
    refine ⟨a * p₁ + p₀, a * q₁ + q₀, ?_⟩
    simpa only [a, Int.cast_mul, Int.cast_add, one_mul] using
      contsAux_recurrence (cf_part_quotient hx n) h₀ h₁

/-- Proposition 13.1. The integer continuants of an irrational input have no common factor
and their denominator is positive.
Math Workspace anchor: h-0ba31924371b8c2b -/
theorem cf_convergent_in_lowest_terms {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    ∃ p q : ℤ, g.nums n = (p : ℝ) ∧ g.dens n = (q : ℝ) ∧
      IsCoprime p q ∧ 0 < q ∧ g.convs n = (p : ℝ) / (q : ℝ) := by
  let g := GenContFract.of x
  obtain ⟨p₀, q₀, h₀⟩ := cf_contsAux_integral hx n
  obtain ⟨p, q, h⟩ := cf_contsAux_integral hx (n + 1)
  have hp : g.nums n = (p : ℝ) := by rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h]
  have hq : g.dens n = (q : ℝ) := by rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h]
  have hqpos : 0 < q := by
    exact_mod_cast (show (0 : ℝ) < (q : ℝ) from hq ▸ cf_den_pos hx n)
  refine ⟨p, q, hp, hq, ?_, hqpos, ?_⟩
  · have hd := cf_current_previous_determinant hx n
    dsimp only at hd
    rw [hp, hq, h₀] at hd
    have hd_int : p * q₀ - p₀ * q = (-1 : ℤ) ^ (n + 1) := by
      change (p : ℝ) * (q₀ : ℝ) - (p₀ : ℝ) * (q : ℝ) = (-1 : ℝ) ^ (n + 1) at hd
      exact_mod_cast hd
    let s : ℤ := (-1 : ℤ) ^ (n + 1)
    refine ⟨s * q₀, -(s * p₀), ?_⟩
    calc
      _ = s * (p * q₀ - p₀ * q) := by ring
      _ = s * s := by rw [hd_int]
      _ = 1 := by
        dsimp only [s]
        rw [← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]
        norm_num
  · change g.nums n / g.dens n = (p : ℝ) / (q : ℝ)
    rw [hp, hq]

/-- The first denominator is one and the next is at least one.
Math Workspace anchor: h-0ba31924371b8c2b -/
theorem cf_initial_denominators {x : ℝ} (hx : Irrational x) :
    (GenContFract.of x).dens 0 = 1 ∧ 1 ≤ (GenContFract.of x).dens 1 := by
  refine ⟨zeroth_den_eq_one, ?_⟩
  simpa using irrational_cf_fib_le_den hx 1

/-- The denominators of the convergents to an irrational real tend to infinity.
Math Workspace anchor: h-0ba31924371b8c2b -/
theorem cf_denominators_tendsto_atTop {x : ℝ} (hx : Irrational x) :
    Tendsto (GenContFract.of x).dens atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun r => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine ⟨max N 5, fun n hn => ?_⟩
  have h₅ : 5 ≤ n + 1 := by
    have h : 5 ≤ n := (le_max_right N 5).trans hn
    omega
  have hnf : N ≤ Nat.fib (n + 1) :=
    ((le_max_left N 5).trans hn).trans ((Nat.le_succ _).trans (Nat.le_fib_self h₅))
  exact hN.le.trans ((by exact_mod_cast hnf : (N : ℝ) ≤ (Nat.fib (n + 1) : ℝ)).trans
    (irrational_cf_fib_le_den hx n))

/-- The distance between adjacent convergents is the reciprocal of their denominator product.
Math Workspace anchor: h-34719042fc1e1968 -/
theorem cf_adjacent_convergent_distance {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    |g.convs n - g.convs (n + 1)| = 1 / (g.dens n * g.dens (n + 1)) := by
  let g := GenContFract.of x
  have hd : g.nums n * g.dens (n + 1) - g.dens n * g.nums (n + 1) = (-1 : ℝ) ^ (n + 1) :=
    (SimpContFract.of x).determinant (cf_not_terminatedAt hx n)
  change |g.convs n - g.convs (n + 1)| = 1 / (g.dens n * g.dens (n + 1))
  rw [GenContFract.convs, GenContFract.convs,
    div_sub_div _ _ (cf_den_pos hx n).ne' (cf_den_pos hx (n + 1)).ne', hd,
    abs_div, abs_neg_one_pow, abs_of_pos (mul_pos (cf_den_pos hx n) (cf_den_pos hx (n + 1)))]

end

end MathLibrary.ClassicalNumberTheory
