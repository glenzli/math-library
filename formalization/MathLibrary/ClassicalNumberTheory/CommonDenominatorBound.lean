import MathLibrary.ClassicalNumberTheory.CommonDenominator
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds

namespace MathLibrary.ClassicalNumberTheory

open Nat Finset

/-- Positivity for the actual least common multiple.
Math Workspace anchor: h-d924fee22938df2b -/
theorem commonDenominator_pos (n : ℕ) : 0 < commonDenominator n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact Nat.lcm_pos ih (by omega)

private theorem commonDenominator_half_prime_carry
    {n p h : ℕ} (hp : p.Prime) (hh : 0<h)
    (hbig : (n+1)/2 < p^h) (hsmall : p^h ≤ n) :
    1 ≤ (n.choose (n/2)).factorization p := by
  let b := Nat.log p n + h + 1
  rw [Nat.factorization_choose hp (by omega : n/2 ≤ n) (by dsimp [b]; omega : Nat.log p n < b)]
  have hmem : h ∈ (Ico 1 b).filter (fun i => p^i ≤ (n/2) % (p^i) + (n-n/2) % (p^i)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hh,by dsimp [b]; omega⟩,?_⟩
    rw [Nat.mod_eq_of_lt (by omega : n/2 < p^h),Nat.mod_eq_of_lt (by omega : n-n/2 < p^h)]
    omega
  exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨h,hmem⟩)

/-- The original longer-half/binomial divisibility, for the actual D_n.
Math Workspace anchor: h-d924fee22938df2b -/
theorem commonDenominator_dvd_half_choose (n : ℕ) :
    commonDenominator n ∣ commonDenominator ((n+1)/2) * n.choose (n/2) := by
  apply (commonDenominator_dvd_iff n _).mpr
  intro m hm hmn
  have hD := (commonDenominator_pos ((n+1)/2)).ne'
  have hC := (Nat.choose_pos (by omega : n/2 ≤ n)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hm.ne' (mul_ne_zero hD hC)).mp
  intro p hp
  rw [Nat.factorization_mul hD hC,Finsupp.add_apply]
  let r := m.factorization p
  change r ≤ (commonDenominator ((n+1)/2)).factorization p + (n.choose (n/2)).factorization p
  have hpow := (hp.pow_dvd_iff_le_factorization hm.ne').mpr (le_refl r)
  have hbound : p^r ≤ n := (Nat.le_of_dvd hm hpow).trans hmn
  by_cases hle : p^r ≤ (n+1)/2
  · have hd := (commonDenominator_dvd_iff ((n+1)/2) _).mp (dvd_refl _) (p^r) (Nat.pow_pos hp.pos) hle
    have hr := (hp.pow_dvd_iff_le_factorization hD).mp hd
    omega
  · have hr : r ≠ 0 := by
      intro he
      rw [he,pow_zero] at hle hbound
      omega
    have he : r = r-1+1 := by omega
    have hpre : p^(r-1) ≤ (n+1)/2 := by
      have hh := Nat.mul_le_mul_left (p^(r-1)) hp.two_le
      have hq : p^(r-1)*p = p^r := by conv_rhs => rw [he,pow_succ]
      rw [hq] at hh
      omega
    have hd := (commonDenominator_dvd_iff ((n+1)/2) _).mp (dvd_refl _) (p^(r-1)) (Nat.pow_pos hp.pos) hpre
    have hprev := (hp.pow_dvd_iff_le_factorization hD).mp hd
    have hcarry := commonDenominator_half_prime_carry hp (Nat.pos_of_ne_zero hr) (lt_of_not_ge hle) hbound
    omega

/-- For n=2k or 2k+1 the central binomial bound is at most 4^k.
Math Workspace anchor: h-d924fee22938df2b -/
theorem middle_choose_le_four_pow (n : ℕ) : n.choose (n/2) ≤ 4^(n/2) := by
  have hpar : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases hpar with h | h
  · calc
      _ ≤ 2^n := Nat.choose_le_two_pow _ _
      _ = 4^(n/2) := by conv_lhs => rw [h]; simp [pow_mul]
  · have hh : n>0 := by omega
    calc
      _ ≤ 2^(n-1) := by
        have h' := Nat.choose_succ_le_two_pow (n-1) (n/2)
        have h'' : n-1+1=n := by omega
        rwa [h''] at h'
      _ = 4^(n/2) := by
        have h' : n-1=2*(n/2) := by omega
        rw [h',pow_mul]
        rfl

/-- Original 18.1: D_n ≤ 4^n, by strict strong induction using actual divisibility.
Math Workspace anchor: h-d924fee22938df2b -/
theorem commonDenominator_le_four_pow (n : ℕ) : commonDenominator n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n≤1
    · interval_cases n <;> decide
    · have hs : (n+1)/2<n := by omega
      have he : (n+1)/2+n/2=n := by omega
      calc
        commonDenominator n ≤ commonDenominator ((n+1)/2)* n.choose (n/2) :=
          Nat.le_of_dvd (mul_pos (commonDenominator_pos _) (Nat.choose_pos (by omega))) (commonDenominator_dvd_half_choose n)
        _ ≤ 4^((n+1)/2)*4^(n/2) := Nat.mul_le_mul (ih _ hs) (middle_choose_le_four_pow n)
        _ = 4^n := by rw [←pow_add,he]

end MathLibrary.ClassicalNumberTheory
