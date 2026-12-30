import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat

/-! # Integer divisibility, primes and composites

The source chapter uses positive integer primes. We represent their primality by
`n.toNat.Prime` and prove the correspondence with the chapter's positive divisors.
-/

namespace MathLibrary.ClassicalNumberTheory

/-- The five divisibility decisions in the worked example on signs and zero.
Math Workspace anchor: h-6a36a84401ea7154 -/
theorem sign_zero_examples :
    ¬ (6 : ℤ) ∣ 20 ∧ (-6 : ℤ) ∣ 18 ∧ (6 : ℤ) ∣ 0 ∧ (0 : ℤ) ∣ 0 ∧ ¬ (0 : ℤ) ∣ 6 :=
  ⟨by decide, by decide, Int.dvd_zero 6, Int.dvd_zero 0, by decide⟩

/-- Adding to a known multiple reduces both decisions to the addend.
Math Workspace anchor: h-11a066ecd438ac43 -/
theorem compare_with_six_multiple (hm : (6 : ℤ) ∣ 42) :
    (6 : ℤ) ∣ (42 + 18) ∧ ¬ (6 : ℤ) ∣ (42 + 1) := by
  rw [Int.dvd_add_right hm, Int.dvd_add_right hm]
  exact ⟨by decide, by decide⟩

/-- The natural prime predicate recovers exactly the textbook's positive integer primes.
Math Workspace anchor: h-b8cd7946a4d7807d -/
theorem toNat_prime_iff_positive_divisors (n : ℤ) :
    n.toNat.Prime ↔ 2 ≤ n ∧ ∀ d : ℤ, 0 < d → (d ∣ n ↔ d = 1 ∨ d = n) := by
  constructor
  · intro hp
    have htwo : 2 ≤ n := by
      have := hp.two_le
      omega
    have hn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    refine ⟨htwo, fun d hd => ⟨?_, ?_⟩⟩
    · intro hdiv
      have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (Int.le_of_lt hd)
      have hdivNat : d.toNat ∣ n.toNat :=
        Int.natCast_dvd_natCast.mp (by simpa only [hd', hn] using hdiv)
      rcases hp.eq_one_or_self_of_dvd _ hdivNat with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (rfl | rfl)
      · exact one_dvd _
      · exact dvd_refl _
  · rintro ⟨htwo, hdivisors⟩
    have hn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    refine Nat.prime_def.mpr ⟨by omega, fun d hdiv => ?_⟩
    have hd : 0 < d := by
      by_contra! h
      have hd_zero : d = 0 := by omega
      subst d
      simp at hdiv
      omega
    have hdivInt : (d : ℤ) ∣ n := by
      simpa only [hn] using Int.natCast_dvd_natCast.mpr hdiv
    rcases (hdivisors (d : ℤ) (by omega)).mp hdivInt with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- A composite integer has a divisor strictly between one and itself.
Math Workspace anchor: h-b8cd7946a4d7807d -/
def IsComposite (n : ℤ) : Prop :=
  ∃ d : ℤ, 1 < d ∧ d < n ∧ d ∣ n

/-- The two classifications are complementary on the integers at least two.
Math Workspace anchor: h-b8cd7946a4d7807d -/
theorem isComposite_iff_not_prime {n : ℤ} :
    IsComposite n ↔ 2 ≤ n ∧ ¬ n.toNat.Prime := by
  constructor
  · rintro ⟨d, hd, hdlt, hdiv⟩
    refine ⟨by omega, fun hp => ?_⟩
    have hprime := (toNat_prime_iff_positive_divisors n).mp hp
    rcases (hprime.2 d (by omega)).mp hdiv with h | h <;> omega
  · rintro ⟨hn, hnp⟩
    obtain ⟨d, hdiv, hd, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    have hdivInt := Int.natCast_dvd_natCast.mpr hdiv
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ n)] at hdivInt
    exact ⟨d, by omega, by omega, hdivInt⟩

/-- In a product of two integers at least two, both are proper divisors of the product.
Math Workspace anchor: h-5a0e404d108a12b6 -/
theorem positive_factor_bounds {a b : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a < a * b ∧ b < a * b ∧ a ∣ a * b ∧ b ∣ a * b := by
  have ha_lt : a * 1 < a * b := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hb_lt : 1 * b < a * b := Int.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact ⟨by simpa only [Int.mul_one] using ha_lt, by simpa only [Int.one_mul] using hb_lt,
    Int.dvd_mul_right a b, Int.dvd_mul_left a b⟩

/-- The textbook product criterion for composite integers.
Math Workspace anchor: h-5a0e404d108a12b6 -/
theorem isComposite_iff_exists_mul {n : ℤ} :
    IsComposite n ↔ ∃ a b : ℤ, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b := by
  constructor
  · rintro ⟨a, ha, halt, b, rfl⟩
    have hb : 1 < b := by
      by_contra h
      have hle : b ≤ 1 := by omega
      have hab := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ a)
      rw [Int.mul_one] at hab
      omega
    exact ⟨a, b, by omega, by omega, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨halt, -, hdiv, -⟩ := positive_factor_bounds ha hb
    exact ⟨a, by omega, halt, hdiv⟩

/-- The five integers in the worked classification example.
Math Workspace anchor: h-bc46afd6724b8ef3 -/
theorem small_integer_classification :
    (∀ n ∈ ({-2, 0, 1} : Finset ℤ), ¬ n.toNat.Prime ∧ ¬ IsComposite n) ∧
      (2 : ℤ).toNat.Prime ∧ ¬ IsComposite 2 ∧ ¬ (9 : ℤ).toNat.Prime ∧ IsComposite 9 := by
  have hnine : IsComposite 9 :=
    isComposite_iff_exists_mul.mpr ⟨3, 3, by decide, by decide, by decide⟩
  refine ⟨?_, Nat.prime_two, ?_, (isComposite_iff_not_prime.mp hnine).2, hnine⟩
  · intro n hn
    have hchoices : n = -2 ∨ n = 0 ∨ n = 1 := by simpa using hn
    have hsmall : n < 2 := by omega
    refine ⟨fun hp => ?_, fun hc => ?_⟩
    · have := hp.two_le
      omega
    · exact (Int.not_le_of_gt hsmall) (isComposite_iff_not_prime.mp hc).1
  · exact fun hc => (isComposite_iff_not_prime.mp hc).2 Nat.prime_two

/-- The positive divisors of minus two, zero and one used in the example.
Math Workspace anchor: h-bc46afd6724b8ef3 -/
theorem small_integer_positive_divisors {d : ℤ} (hd : 0 < d) :
    (d ∣ (-2 : ℤ) ↔ d ∣ 2) ∧ d ∣ (0 : ℤ) ∧ (d ∣ (1 : ℤ) ↔ d = 1) := by
  refine ⟨Int.dvd_neg, Int.dvd_zero _, ⟨?_, ?_⟩⟩
  · intro hdiv
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv
    omega
  · rintro rfl
    exact one_dvd _

/-- The prime table containing three and five gives a composite product plus one.
Math Workspace anchor: h-5175199fc73583a2 -/
theorem three_five_product_plus_one :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ IsComposite (3 * 5 + 1) ∧
      Nat.Prime 2 ∧ (2 : ℤ) ∣ (3 * 5 + 1) ∧ (2 : ℤ) < 3 ∧ (2 : ℤ) < 5 := by
  refine ⟨Nat.prime_three, Nat.prime_five, ?_, Nat.prime_two, ?_, by decide, by decide⟩
  · exact isComposite_iff_exists_mul.mpr ⟨2, 8, by decide, by decide, by decide⟩
  · exact ⟨8, by decide⟩

/-- The two consecutive linear forms have precisely the two integer units as common divisors.
Math Workspace anchor: h-5ee951076fae7371 -/
theorem linear_forms_common_divisors (t d : ℤ) :
    (d ∣ (2 * t + 1) ∧ d ∣ (3 * t + 2)) ↔ d = 1 ∨ d = -1 := by
  constructor
  · rintro ⟨hfirst, hsecond⟩
    have hcombo : d ∣ (2 * (3 * t + 2) - 3 * (2 * t + 1)) :=
      Int.dvd_sub (Int.dvd_mul_of_dvd_right hsecond) (Int.dvd_mul_of_dvd_right hfirst)
    have hidentity : 2 * (3 * t + 2) - 3 * (2 * t + 1) = 1 := by omega
    rw [hidentity] at hcombo
    exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hcombo)
  · rintro (rfl | rfl) <;> simp

/-- An integer at least two is prime exactly when every prime divisor equals it.
Math Workspace anchor: h-309d772fa1c95a0c -/
theorem toNat_prime_iff_all_prime_divisors_eq {n : ℤ} (hn : 2 ≤ n) :
    n.toNat.Prime ↔ ∀ p : ℤ, p.toNat.Prime → p ∣ n → p = n := by
  constructor
  · intro hprime p hp hdiv
    have hpos := hp.two_le
    have hdivisors := ((toNat_prime_iff_positive_divisors n).mp hprime).2
    rcases (hdivisors p (by omega)).mp hdiv with h | h
    · omega
    · exact h
  · intro hall
    obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd (by omega : n.toNat ≠ 1)
    have hdivInt : (p : ℤ) ∣ n := by
      simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ n)] using Int.natCast_dvd_natCast.mpr hdiv
    have hpn := hall (p : ℤ) hp hdivInt
    rwa [← hpn, Int.toNat_natCast]

/-- At one the universal condition is vacuous, and one is not prime.
Math Workspace anchor: h-309d772fa1c95a0c -/
theorem one_has_no_prime_divisor :
    ¬ (1 : ℤ).toNat.Prime ∧ ∀ p : ℤ, p.toNat.Prime → ¬ p ∣ (1 : ℤ) := by
  refine ⟨Nat.not_prime_one, fun p hp hdiv => ?_⟩
  have htwo := hp.two_le
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv
  omega

/-- The finite table consists of exactly the primes at most the given bound.
Math Workspace anchor: h-a4a88c0b19ee1271 -/
def primesAtMost (bound : ℕ) : Finset ℕ :=
  (Finset.Icc 1 bound).filter Nat.Prime

/-- The table membership criterion for the exercise.
Math Workspace anchor: h-a4a88c0b19ee1271 -/
theorem mem_primesAtMost {p bound : ℕ} :
    p ∈ primesAtMost bound ↔ p.Prime ∧ p ≤ bound := by
  simp only [primesAtMost, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hp, hle⟩, fun ⟨hp, hle⟩ => ⟨⟨hp.one_le, hle⟩, hp⟩⟩

/-- The finite table is empty at the first positive bound.
Math Workspace anchor: h-a4a88c0b19ee1271 -/
theorem primesAtMost_one : primesAtMost 1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp, hle⟩ := mem_primesAtMost.mp h
  exact (not_le_of_gt hp.one_lt) hle

/-- Apply prime infinitude to the finite table to obtain a prime above the bound.
Math Workspace anchor: h-a4a88c0b19ee1271 -/
theorem exists_prime_gt_via_bounded_table (bound : ℕ) : ∃ p : ℕ, p.Prime ∧ bound < p := by
  obtain ⟨p, hp, hout⟩ := Nat.infinite_setOf_prime.exists_notMem_finset (primesAtMost bound)
  exact ⟨p, hp, lt_of_not_ge fun hle => hout (mem_primesAtMost.mpr ⟨hp, hle⟩)⟩

/-- Each term in the factorial construction has its offset as a proper divisor.
Math Workspace anchor: h-dba378ed1ce0b058 -/
theorem factorial_add_isComposite {r j : ℕ} (hj : 2 ≤ j) (hjr : j ≤ r + 1) :
    IsComposite (((r + 1).factorial : ℤ) + (j : ℤ)) := by
  have hpos := Nat.factorial_pos (r + 1)
  have hdiv := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (by omega : 0 < j) hjr)
  exact ⟨j, by omega, by omega, Int.dvd_add hdiv (Int.dvd_refl _)⟩

/-- Start the run at the factorial plus two and take exactly the requested number of entries.
Math Workspace anchor: h-dba378ed1ce0b058 -/
theorem exists_consecutive_composites (r : ℕ) :
    ∃ start : ℤ, ∀ i : ℕ, i < r → IsComposite (start + (i : ℤ)) := by
  refine ⟨((r + 1).factorial : ℤ) + 2, fun i hi => ?_⟩
  have hcomposite := factorial_add_isComposite (r := r) (j := i + 2) (by omega) (by omega)
  have hoffset : ((r + 1).factorial : ℤ) + ((i + 2 : ℕ) : ℤ) =
      ((r + 1).factorial : ℤ) + 2 + (i : ℤ) := by omega
  exact hoffset ▸ hcomposite

end MathLibrary.ClassicalNumberTheory
