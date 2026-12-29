import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum

/-! # Arithmetic functions and finite divisor sums

Use Mathlib's arithmetic functions with their canonical zero extension. Here multiplication is
Dirichlet convolution, and convolution with zeta gives the finite divisor sum.
-/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta BigOperators

/-- Restriction and extension by zero identify the two domains for arithmetic functions.
Math Workspace anchor: h-d19c8a9450344197 -/
def arithmeticFunctionEquivPositive :
    ArithmeticFunction ℝ ≃ ({n : ℕ // 0 < n} → ℝ) where
  toFun f n := f n.val
  invFun f := ⟨fun n => if h : 0 < n then f ⟨n, h⟩ else 0, by simp⟩
  left_inv f := ArithmeticFunction.ext fun n => by cases n <;> simp
  right_inv f := by
    funext n
    change (if h : 0 < n.val then f ⟨n.val, h⟩ else 0) = f n
    rw [dif_pos n.property]

/-- The four positive divisor sets in the worked table.
Math Workspace anchor: h-eb85a685204b0da2 -/
theorem small_divisor_tables :
    (1 : ℕ).divisors = {1} ∧ (4 : ℕ).divisors = {1, 2, 4} ∧
      (6 : ℕ).divisors = {1, 2, 3, 6} ∧ (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The respective divisor counts and sums at one, four, six, and twelve.
Math Workspace anchor: h-eb85a685204b0da2 -/
theorem small_divisor_counts_and_sums :
    (sigma 0 1 = 1 ∧ sigma 1 1 = 1) ∧ (sigma 0 4 = 3 ∧ sigma 1 4 = 7) ∧
      (sigma 0 6 = 4 ∧ sigma 1 6 = 12) ∧ (sigma 0 12 = 6 ∧ sigma 1 12 = 28) := by
  decide

/-- The square factor pair is counted once by convolution.
Math Workspace anchor: h-e417fb60b69be678 -/
theorem square_factor_pair_example :
    (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} ∧
      (1 : ℕ).divisorsAntidiagonal = {(1, 1)} ∧ (ζ * ζ) 4 = 3 ∧ (ζ * ζ) 1 = 1 ∧
      2 * ((4 : ℕ).divisorsAntidiagonal.filter fun p => p.1 ≤ p.2).card = 4 ∧
      ζ 4 * ζ 4 = 1 := by
  decide

private theorem zeta_mul_zeta_eq_sigma_zero : ζ * ζ = sigma 0 := by
  simpa only [pow_zero_eq_zeta] using (zeta_mul_pow_eq_sigma (k := 0))

/-- Convolving with the constant value scales the divisor sum.
Math Workspace anchor: h-513ee7bfa0be47cb -/
theorem constant_convolution_apply (c : ℝ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    ((c • (ζ : ArithmeticFunction ℝ)) * f) n = c * ∑ d ∈ n.divisors, f d := by
  rw [smul_mul_assoc, smul_map, coe_zeta_mul_apply, smul_eq_mul]

/-- A second divisor sum weights each term by the number of complementary divisors.
Math Workspace anchor: h-513ee7bfa0be47cb -/
theorem iterated_divisor_sum {R : Type*} [Semiring R] (f : ArithmeticFunction R) (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ a ∈ d.divisors, f a) =
      ∑ d ∈ n.divisors, f d * (sigma 0 (n / d) : R) := by
  calc
    _ = ((f * ζ) * ζ) n := by simp only [coe_mul_zeta_apply]
    _ = _ := by
      rw [mul_assoc, ← natCoe_mul, zeta_mul_zeta_eq_sigma_zero, mul_apply]
      simpa only [natCoe_apply] using
        (Nat.sum_divisorsAntidiagonal (n := n) fun a b => f a * (sigma 0 b : R))

/-- The second divisor sum at six and the two outer sums containing the divisor two.
Math Workspace anchor: h-146e409e1667b744 -/
theorem repeated_divisor_example :
    (∑ d ∈ (6 : ℕ).divisors, ∑ _a ∈ d.divisors, (1 : ℕ)) = 9 ∧
      (∑ _d ∈ (6 : ℕ).divisors, (1 : ℕ)) = 4 ∧
      ((6 : ℕ).divisors.filter fun d => 2 ∣ d) = {2, 6} := by
  decide

/-- The total for the first six tables and the three tables containing two.
Math Workspace anchor: h-ff43a6476dab59c3 -/
theorem first_six_divisor_tables :
    (∑ n ∈ Ioc 0 6, sigma 0 n) = 14 ∧ ((Ioc 0 6).filter fun n : ℕ => 2 ∣ n) = {2, 4, 6} := by
  decide

/-- At one the product of the divisor sums always agrees with convolution.
Math Workspace anchor: h-1022de4a23e281c1 -/
theorem convolution_matches_divisor_products_at_one (f g : ArithmeticFunction ℝ) :
    (f * g) 1 = (f * ζ) 1 * (g * ζ) 1 := by
  simp

/-- The exercise's two input tables give a counterexample at four.
Math Workspace anchor: h-1022de4a23e281c1 -/
theorem convolution_divisor_products_counterexample (f g : ArithmeticFunction ℝ)
    (hf1 : f 1 = 2) (hf2 : f 2 = -1) (hf4 : f 4 = 3)
    (hg1 : g 1 = 1) (hg2 : g 2 = 4) (hg4 : g 4 = 0) :
    (f * g) 1 = 2 ∧ (f * g) 4 = -1 ∧ (f * ζ) 4 = 4 ∧ (g * ζ) 4 = 5 ∧
      (f * ζ) 4 * (g * ζ) 4 = 20 ∧ (f * g) 4 ≠ (f * ζ) 4 * (g * ζ) 4 := by
  have hconv : (f * g) 4 = -1 := by
    rw [mul_apply, square_factor_pair_example.1]
    norm_num [hf1, hf2, hf4, hg1, hg2, hg4]
  have hsf : (f * ζ) 4 = 4 := by
    rw [coe_mul_zeta_apply, small_divisor_tables.2.1]
    norm_num [hf1, hf2, hf4]
  have hsg : (g * ζ) 4 = 5 := by
    rw [coe_mul_zeta_apply, small_divisor_tables.2.1]
    norm_num [hg1, hg2, hg4]
  have hprod : (f * ζ) 4 * (g * ζ) 4 = 20 := by rw [hsf, hsg]; norm_num
  refine ⟨by simp [hf1, hg1], hconv, hsf, hsg, hprod, ?_⟩
  rw [hconv, hprod]
  norm_num

/-- The counterexample is realized by arithmetic functions with the specified values.
Math Workspace anchor: h-1022de4a23e281c1 -/
theorem not_convolution_eq_divisor_products :
    ¬ ∀ (f g : ArithmeticFunction ℝ) (n : ℕ), 0 < n →
      (f * g) n = (f * ζ) n * (g * ζ) n := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => if n = 1 then 2 else if n = 2 then -1 else if n = 4 then 3 else 0, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun n => if n = 1 then 1 else if n = 2 then 4 else 0, by simp⟩
  intro hall
  obtain ⟨-, -, -, -, -, hne⟩ :=
    convolution_divisor_products_counterexample f g
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
      (by norm_num [g]) (by norm_num [g]) (by norm_num [g])
  exact hne (hall f g 4 (by decide))

/-- The arithmetic function equal to one at a single positive input.
Math Workspace anchor: h-53141755c59b4e5e -/
def supportedAt (r : ℕ) (hr : r ≠ 0) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = r then 1 else 0, by simp [Ne.symm hr]⟩

/-- Only the summand with first factor equal to the support point can contribute.
Math Workspace anchor: h-53141755c59b4e5e -/
theorem supportedAt_mul_apply {r n : ℕ} (hr : r ≠ 0) (hn : n ≠ 0)
    (f : ArithmeticFunction ℝ) :
    (supportedAt r hr * f) n = if r ∣ n then f (n / r) else 0 := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => supportedAt r hr a * f b)]
  simp [supportedAt, ite_mul, Nat.mem_divisors, hn]

/-- The convolution of two single-support functions takes their product as its support point.
Math Workspace anchor: h-53141755c59b4e5e -/
theorem supportedAt_mul_supportedAt {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    supportedAt r hr * supportedAt s hs = supportedAt (r * s) (Nat.mul_ne_zero hr hs) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [supportedAt_mul_apply hr hn]
  by_cases hd : r ∣ n
  · rw [if_pos hd]
    change (if n / r = s then (1 : ℝ) else 0) = if n = r * s then 1 else 0
    have h : n / r = s ↔ n = r * s :=
      ⟨fun h => by rw [← h, Nat.mul_div_cancel' hd],
        fun h => by rw [h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)]⟩
    simp only [h]
  · have h : n ≠ r * s := fun heq => hd ⟨s, heq⟩
    simp [hd, supportedAt, h]

/-- The single-support function at one is the convolution unit.
Math Workspace anchor: h-53141755c59b4e5e -/
theorem supportedAt_one : supportedAt 1 (by decide) = (1 : ArithmeticFunction ℝ) :=
  rfl

/-- Pair each divisor with its complement. The only possible fixed point is a square root.
Math Workspace anchor: h-d51f2cee2c733dce -/
theorem odd_divisor_count_iff_square {n : ℕ} (hn : n ≠ 0) :
    Odd (sigma 0 n) ↔ ∃ s : ℕ, 0 < s ∧ s ^ 2 = n := by
  let lower := n.divisors.filter fun d => d < n / d
  let upper := n.divisors.filter fun d => n / d < d
  let fixed := n.divisors.filter fun d => n / d = d
  let rest := n.divisors.filter fun d => ¬ d < n / d
  have divisor_complement {d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩
  have complement_twice {d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d :=
    Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn
  have hpaired : lower.card = upper.card := by
    refine card_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdDiv, hlt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨divisor_complement hdDiv,
        by simpa only [complement_twice hdDiv] using hlt⟩
    · intro d hd
      obtain ⟨hdDiv, hlt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨divisor_complement hdDiv,
        by simpa only [complement_twice hdDiv] using hlt⟩
    · intro d hd
      exact complement_twice (mem_filter.mp hd).1
    · intro d hd
      exact complement_twice (mem_filter.mp hd).1
  have hupper : rest.filter (fun d => n / d < d) = upper := by
    ext d
    simp only [rest, upper, mem_filter]
    exact ⟨fun ⟨⟨hd, _⟩, hlt⟩ => ⟨hd, hlt⟩, fun ⟨hd, hlt⟩ => ⟨⟨hd, by omega⟩, hlt⟩⟩
  have hfixed : rest.filter (fun d => ¬ n / d < d) = fixed := by
    ext d
    simp only [rest, fixed, mem_filter]
    exact ⟨fun ⟨⟨hd, h₁⟩, h₂⟩ => ⟨hd, by omega⟩,
      fun ⟨hd, heq⟩ => ⟨⟨hd, by omega⟩, by omega⟩⟩
  have hrest : upper.card + fixed.card = rest.card := by
    simpa only [hupper, hfixed] using card_filter_add_card_filter_not (s := rest) (fun d => n / d < d)
  have htotal : lower.card + rest.card = n.divisors.card :=
    card_filter_add_card_filter_not (s := n.divisors) fun d => d < n / d
  have fixed_square {d : ℕ} (hd : d ∈ fixed) : d * d = n := by
    obtain ⟨hdDiv, hfix⟩ := mem_filter.mp hd
    simpa only [hfix] using Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdDiv)
  have hfixed_card : fixed.card ≤ 1 := by
    exact card_le_one_iff.mpr fun hd he =>
      Nat.mul_self_inj.mp ((fixed_square hd).trans (fixed_square he).symm)
  rw [sigma_zero_apply, Nat.odd_iff]
  constructor
  · intro hodd
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < fixed.card by omega)
    exact ⟨d, Nat.pos_of_mem_divisors (mem_filter.mp hd).1, by simpa [pow_two] using fixed_square hd⟩
  · rintro ⟨s, hs, hsquare⟩
    have hmul : s * s = n := by simpa [pow_two] using hsquare
    have hmem : s ∈ fixed := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨s, hmul.symm⟩, hn⟩,
        by rw [← hmul, Nat.mul_div_cancel_left _ hs]⟩
    have hpos := card_pos.mpr ⟨s, hmem⟩
    omega

/-- Apply the iterated divisor sum to the identity and then reverse the divisor index.
Math Workspace anchor: h-86ea9050f125f7ca -/
theorem sum_divisor_sums (n : ℕ) :
    ((∑ d ∈ n.divisors, sigma 1 d) = ∑ d ∈ n.divisors, d * sigma 0 (n / d)) ∧
      ((∑ d ∈ n.divisors, d * sigma 0 (n / d)) = ∑ d ∈ n.divisors, (n / d) * sigma 0 d) := by
  constructor
  · have hsum : ζ * ArithmeticFunction.id = sigma 1 := by
      simpa only [pow_one_eq_id] using (zeta_mul_pow_eq_sigma (k := 1))
    simp_rw [← hsum, zeta_mul_apply]
    simpa only [ArithmeticFunction.id_apply, Nat.cast_id] using
      iterated_divisor_sum ArithmeticFunction.id n
  · calc
      _ = ∑ d ∈ n.divisors, (n / (n / d)) * sigma 0 (n / d) := by
        refine sum_congr rfl fun d hd => ?_
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)]
      _ = _ := Nat.sum_div_divisors n (fun d => (n / d) * sigma 0 d)

/-- All three divisor sums in the exercise evaluate to fifty-five at twelve.
Math Workspace anchor: h-86ea9050f125f7ca -/
theorem sum_divisor_sums_twelve :
    (∑ d ∈ (12 : ℕ).divisors, sigma 1 d) = 55 ∧
      (∑ d ∈ (12 : ℕ).divisors, d * sigma 0 (12 / d)) = 55 ∧
      (∑ d ∈ (12 : ℕ).divisors, (12 / d) * sigma 0 d) = 55 := by
  decide

/-- Both orders of summation in the identity-weighted example up to five give thirty-three.
Math Workspace anchor: h-607bfa70dec08f07 -/
theorem identity_convolution_prefix_five :
    (∑ n ∈ Ioc 0 5, (ArithmeticFunction.id * ArithmeticFunction.id) n) = 33 ∧
      (∑ a ∈ Ioc 0 5, a * ∑ b ∈ Ioc 0 (5 / a), b) = 33 := by
  decide

end MathLibrary.ClassicalNumberTheory
