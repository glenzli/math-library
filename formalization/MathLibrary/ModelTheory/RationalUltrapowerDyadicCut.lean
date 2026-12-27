import MathLibrary.ModelTheory.RationalUltrapowerInfinitesimals
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Ring

/-!
# Dyadic bounds for the square root of two in a rational ultrapower

The rational bounds are nested and their widths decrease geometrically.
Their midpoint sequence realizes the cut, while every rational square
continues to differ from two at every coordinate.
-/

set_option autoImplicit false

open Filter

namespace MathLibrary.ModelTheory

private theorem rational_square_ne_two (q : ℚ) : q^2 ≠ 2 := by
  intro square
  have realSquare : (q : ℝ)^2 = 2 := by exact_mod_cast square
  have absSquare : |(q : ℝ)|^2 = 2 := by rwa [sq_abs]
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← absSquare, Real.sqrt_sq (abs_nonneg _)]

/-- The lower integer grid endpoint in the dyadic approximation. -/
def sqrtTwoDyadicIndex (n : ℕ) : ℕ := Nat.sqrt (2 * 4^n)

/-- The lower rational endpoint on the grid of denominator two to the n. -/
def sqrtTwoDyadicLower (n : ℕ) : ℚ :=
  (sqrtTwoDyadicIndex n : ℚ) / (2^n : ℚ)

/-- The upper rational endpoint is one grid increment above the lower endpoint. -/
def sqrtTwoDyadicUpper (n : ℕ) : ℚ :=
  ((sqrtTwoDyadicIndex n : ℚ) + 1) / (2^n : ℚ)

private theorem sqrtTwoBrackets (n : ℕ) :
    (sqrtTwoDyadicLower n)^2 < 2 ∧ 2 < (sqrtTwoDyadicUpper n)^2 := by
  have lower := Nat.sqrt_le' (2*4^n)
  have upper := Nat.sqrt_lt'.mp (Nat.lt_succ_self (sqrtTwoDyadicIndex n))
  have rational_lower : (sqrtTwoDyadicIndex n : ℚ)^2 ≤ 2*4^n := by exact_mod_cast lower
  have rational_upper : (2 : ℚ)*4^n < ((sqrtTwoDyadicIndex n : ℚ)+1)^2 := by exact_mod_cast upper
  have gridSquare : ((2 : ℚ)^n)^2 = 4^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have positive := pow_pos (by norm_num : (0 : ℚ) < 2) n
  constructor
  · apply lt_of_le_of_ne _ (rational_square_ne_two _)
    rw [sqrtTwoDyadicLower, div_pow, div_le_iff₀ (pow_pos positive _), gridSquare]
    exact rational_lower
  · rw [sqrtTwoDyadicUpper, div_pow, lt_div_iff₀ (pow_pos positive _), gridSquare]
    exact rational_upper

/-- Math Workspace anchor: h-02ed07b9d9c9e652 (The exact dyadic grid endpoint).
The lower index is the unique natural number whose successive squares bracket the scaled target. -/
theorem sqrtTwo_dyadic_index_unique (n : ℕ) :
    (sqrtTwoDyadicIndex n)^2 < 2*4^n ∧
      2*4^n < (sqrtTwoDyadicIndex n+1)^2 ∧
      ∀ m : ℕ, m^2 < 2*4^n → 2*4^n < (m+1)^2 → m = sqrtTwoDyadicIndex n := by
  have below := (sqrtTwoBrackets n).1
  have gridSquare : ((2 : ℚ)^n)^2 = 4^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [sqrtTwoDyadicLower, div_pow, div_lt_iff₀ (by positivity), gridSquare] at below
  refine ⟨by exact_mod_cast below, Nat.sqrt_lt'.mp (Nat.lt_succ_self _), ?_⟩
  intro m lower upper
  have m_le : m ≤ sqrtTwoDyadicIndex n := Nat.le_sqrt'.mpr lower.le
  have m_succ : sqrtTwoDyadicIndex n < m+1 := Nat.sqrt_lt'.mpr upper
  omega

private theorem sqrtTwoDyadicIndex_zero : sqrtTwoDyadicIndex 0 = 1 :=
  (sqrtTwo_dyadic_index_unique 0).2.2 1 (by decide) (by decide) |>.symm

private theorem sqrtTwoDyadicNext (n : ℕ) :
    2*sqrtTwoDyadicIndex n ≤ sqrtTwoDyadicIndex (n+1) ∧
      sqrtTwoDyadicIndex (n+1) < 2*(sqrtTwoDyadicIndex n+1) := by
  have lower := Nat.sqrt_le' (2*4^n)
  have upper := Nat.sqrt_lt'.mp (Nat.lt_succ_self (sqrtTwoDyadicIndex n))
  constructor
  · apply Nat.le_sqrt'.mpr
    calc
      (2*sqrtTwoDyadicIndex n)^2 = 4*(sqrtTwoDyadicIndex n)^2 := by ring
      _ ≤ 4*(2*4^n) := Nat.mul_le_mul_left _ lower
      _ = 2*4^(n+1) := by rw [pow_succ]; ring
  · apply Nat.sqrt_lt'.mpr
    calc
      2*4^(n+1) = 4*(2*4^n) := by rw [pow_succ]; ring
      _ < 4*(sqrtTwoDyadicIndex n+1)^2 := Nat.mul_lt_mul_of_pos_left upper (by decide)
      _ = (2*(sqrtTwoDyadicIndex n+1))^2 := by ring

/-- Refining the dyadic grid preserves nested intervals and gives an exact width. -/
theorem sqrtTwo_dyadic_intervals_nested :
    Monotone sqrtTwoDyadicLower ∧ Antitone sqrtTwoDyadicUpper ∧
      ∀ n, sqrtTwoDyadicUpper n - sqrtTwoDyadicLower n = 1 / (2^n : ℚ) := by
  have castPositive (n : ℕ) : 0 < (2^n : ℚ) := pow_pos (by norm_num) _
  refine ⟨monotone_nat_of_le_succ ?_, antitone_nat_of_succ_le ?_, fun n => ?_⟩
  · intro n
    have next : 2 * (sqrtTwoDyadicIndex n : ℚ) ≤ sqrtTwoDyadicIndex (n+1) := by
      exact_mod_cast (sqrtTwoDyadicNext n).1
    rw [sqrtTwoDyadicLower, sqrtTwoDyadicLower, pow_succ]
    have twoPositive : (0 : ℚ) < 2 := by norm_num
    have bound := (div_le_div_iff_of_pos_right (mul_pos (castPositive n) twoPositive)).mpr next
    calc
      _ = (2 * (sqrtTwoDyadicIndex n : ℚ)) / (2^n * 2) := by
        field_simp [ne_of_gt (castPositive n)]
      _ ≤ _ := bound
  · intro n
    have next : (sqrtTwoDyadicIndex (n+1) : ℚ) + 1 ≤
        2 * ((sqrtTwoDyadicIndex n : ℚ) + 1) := by
      exact_mod_cast Nat.succ_le_of_lt (sqrtTwoDyadicNext n).2
    rw [sqrtTwoDyadicUpper, sqrtTwoDyadicUpper, pow_succ]
    have twoPositive : (0 : ℚ) < 2 := by norm_num
    have bound := (div_le_div_iff_of_pos_right (mul_pos (castPositive n) twoPositive)).mpr next
    calc
      _ ≤ (2 * ((sqrtTwoDyadicIndex n : ℚ) + 1)) / (2^n * 2) := bound
      _ = _ := by field_simp [ne_of_gt (castPositive n)]
  · rw [sqrtTwoDyadicUpper, sqrtTwoDyadicLower, ← sub_div]
    ring_nf

private def dyadicMidpoint (n : ℕ) : ℚ := (sqrtTwoDyadicLower n + sqrtTwoDyadicUpper n)/2

private theorem inside_dyadic_midpoint {n i : ℕ} (early : n ≤ i) :
    sqrtTwoDyadicLower n < dyadicMidpoint i ∧ dyadicMidpoint i < sqrtTwoDyadicUpper n := by
  have width := sqrtTwo_dyadic_intervals_nested.2.2 i
  have positive : (0 : ℚ) < 1 / 2^i := by positivity
  have left := sqrtTwo_dyadic_intervals_nested.1 early
  have right := sqrtTwo_dyadic_intervals_nested.2.1 early
  unfold dyadicMidpoint
  exact ⟨by linarith, by linarith⟩

private theorem dyadic_error_bound {q : ℚ} {n : ℕ}
    (lower : sqrtTwoDyadicLower n < q) (upper : q < sqrtTwoDyadicUpper n) :
    |q^2 - 2| < 4 / (2^n : ℚ) := by
  have low : 1 ≤ sqrtTwoDyadicLower n := by
    have start : sqrtTwoDyadicLower 0 = 1 := by
      norm_num [sqrtTwoDyadicLower, sqrtTwoDyadicIndex_zero]
    rw [← start]
    exact sqrtTwo_dyadic_intervals_nested.1 (Nat.zero_le n)
  have high : sqrtTwoDyadicUpper n ≤ 2 := by
    have start : sqrtTwoDyadicUpper 0 = 2 := by
      norm_num [sqrtTwoDyadicUpper, sqrtTwoDyadicIndex_zero]
    rw [← start]
    exact sqrtTwo_dyadic_intervals_nested.2.1 (Nat.zero_le n)
  have lNonneg : 0 ≤ sqrtTwoDyadicLower n := by linarith
  have qNonneg : 0 ≤ q := by linarith
  have uLower := (sq_lt_sq₀ lNonneg qNonneg).mpr lower
  have uUpper := (sq_lt_sq₀ qNonneg (by linarith)).mpr upper
  obtain ⟨left, right⟩ := sqrtTwoBrackets n
  have gapNonneg : 0 ≤ sqrtTwoDyadicUpper n - sqrtTwoDyadicLower n := by linarith
  have prodBound := mul_le_mul_of_nonneg_left (show sqrtTwoDyadicUpper n + sqrtTwoDyadicLower n ≤ 4 by
    linarith) gapNonneg
  have spread : (sqrtTwoDyadicUpper n)^2 - (sqrtTwoDyadicLower n)^2 ≤ 4 / (2^n : ℚ) := by
    calc
      _ = (sqrtTwoDyadicUpper n - sqrtTwoDyadicLower n) *
            (sqrtTwoDyadicUpper n + sqrtTwoDyadicLower n) := by ring
      _ ≤ (sqrtTwoDyadicUpper n - sqrtTwoDyadicLower n)*4 := prodBound
      _ = _ := by rw [sqrtTwo_dyadic_intervals_nested.2.2 n]; ring
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem dyadic_width_eventually_lt (r : ℚ) (hr : 0 < r) :
    ∃ k : ℕ, ∀ i ≥ k, 4 / (2^i : ℚ) < r := by
  have geometric (i : ℕ) : (i : ℚ)+1 ≤ 2^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      have nonnegative : 0 ≤ (i : ℚ) := Nat.cast_nonneg _
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (4/r)
  refine ⟨k, fun i hi => ?_⟩
  have order : (k : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi
  have bound : 4/r < (2^i : ℚ) := hk.trans_le (order.trans (by linarith [geometric i]))
  exact (div_lt_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hr).mp bound)

/-- Math Workspace anchor: h-02ed07b9d9c9e652 (Realization over the rationals).
Each finite subfamily of the dyadic bounds has a rational solution, and the whole family does not. -/
theorem sqrtTwo_dyadic_cut_finitely_realized_over_rationals :
    (∀ F : Finset ℕ, ∃ q : ℚ, ∀ n ∈ F, sqrtTwoDyadicLower n < q ∧ q < sqrtTwoDyadicUpper n) ∧
      ¬ ∃ q : ℚ, ∀ n, sqrtTwoDyadicLower n < q ∧ q < sqrtTwoDyadicUpper n := by
  constructor
  · intro F
    exact ⟨dyadicMidpoint (F.sup id), fun n hn => inside_dyadic_midpoint (Finset.le_sup (f := id) hn)⟩
  · rintro ⟨q, all⟩
    have nonzero : q^2-2 ≠ 0 := sub_ne_zero.mpr (rational_square_ne_two q)
    obtain ⟨k, bound⟩ := dyadic_width_eventually_lt |q^2-2| (abs_pos.mpr nonzero)
    have kError := dyadic_error_bound (all k).1 (all k).2
    exact (lt_irrefl _) (kError.trans (bound k le_rfl))

/-- No element of a rational ultrapower has square equal to two. -/
theorem rational_ultrapower_square_ne_two (U : Ultrafilter ℕ) (b : RationalUltrapower U) :
    b^2 ≠ 2 := by
  induction b using Germ.inductionOn with
  | _ q =>
    rw [← Germ.coe_pow]
    intro equal
    change (↑(q^2) : RationalUltrapower U) = (↑(fun _ : ℕ => (2 : ℚ)) : RationalUltrapower U) at equal
    have squares := Germ.coe_eq.mp equal
    apply (eventually_const (f := (U : Filter ℕ)) (p := False)).mp
    exact squares.mono fun i same => rational_square_ne_two (q i) same

/-- Math Workspace anchor: h-02ed07b9d9c9e652 (Realization and nonzero error in the ultrapower).
The dyadic midpoint class is between all old bounds and has a nonzero infinitesimal square error. -/
theorem sqrtTwo_dyadic_cut_realized_with_nonzero_infinitesimal_error {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) :
    let b : RationalUltrapower U := ↑dyadicMidpoint
    (∀ n, Germ.const (sqrtTwoDyadicLower n) < b ∧ b < Germ.const (sqrtTwoDyadicUpper n)) ∧
      b^2 ≠ 2 ∧
      ∀ r : ℚ, 0 < r → Germ.const (-r) < b^2-2 ∧ b^2-2 < Germ.const r := by
  refine ⟨?_, rational_ultrapower_square_ne_two _ _, ?_⟩
  · intro n
    constructor
    · apply (rationalUltrapower_lt_iff (fun _ => sqrtTwoDyadicLower n) dyadicMidpoint).mpr
      exact (nat_ultrafilter_contains_tail hU n).mono fun _ h => (inside_dyadic_midpoint h).1
    · apply (rationalUltrapower_lt_iff dyadicMidpoint (fun _ => sqrtTwoDyadicUpper n)).mpr
      exact (nat_ultrafilter_contains_tail hU n).mono fun _ h => (inside_dyadic_midpoint h).2
  · intro r hr
    let error (i : ℕ) := (dyadicMidpoint i)^2 - 2
    have small : ∀ᶠ i : ℕ in U, |error i| < r := by
      obtain ⟨k, hk⟩ := dyadic_width_eventually_lt r hr
      filter_upwards [nat_ultrafilter_contains_tail hU k] with i hi
      obtain ⟨lower,upper⟩ := inside_dyadic_midpoint (n := i) le_rfl
      exact (dyadic_error_bound lower upper).trans (hk i hi)
    change (↑(fun _ : ℕ => -r) : RationalUltrapower U) < (↑error : RationalUltrapower U) ∧
      (↑error : RationalUltrapower U) < (↑(fun _ : ℕ => r) : RationalUltrapower U)
    exact ⟨(rationalUltrapower_lt_iff _ _).mpr (small.mono fun _ hi => (abs_lt.mp hi).1),
      (rationalUltrapower_lt_iff _ _).mpr (small.mono fun _ hi => (abs_lt.mp hi).2)⟩

end MathLibrary.ModelTheory
