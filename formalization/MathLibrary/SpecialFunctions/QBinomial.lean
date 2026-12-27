import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace MathLibrary.SpecialFunctions
open Finset
open scoped BigOperators

variable {K : Type*} [Field K]

def q_pochhammer (a q : K) (n : ℕ) : K :=
  ∏ j ∈ range n, (1 - a * q^j)

def q_factorial (q : K) (n : ℕ) : K :=
  ∏ j ∈ range n, (1 - q^(j+1))

theorem q_factorial_eq_pochhammer (q : K) (n : ℕ) :
    q_factorial q n = q_pochhammer q q n := by
  unfold q_factorial q_pochhammer
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pow_succ, mul_comm (q ^ j) q]

def gaussian_binomial (q : K) (n k : ℕ) : K :=
  if k ≤ n then q_factorial q n / (q_factorial q k * q_factorial q (n-k)) else 0

private theorem fac_succ (q : K) (n : ℕ) :
    q_factorial q (n+1) = q_factorial q n * (1-q^(n+1)) := by
  simp only [q_factorial, Finset.prod_range_succ]

private theorem fac_ne (q : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1) (n : ℕ) :
    q_factorial q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (Ne.symm (h (j+1) (by omega)))

private theorem bin_zero (q : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1) (n : ℕ) :
    gaussian_binomial q n 0 = 1 := by
  simp [gaussian_binomial, show q_factorial q 0 = 1 from by simp [q_factorial], fac_ne q h]

private theorem bin_diag (q : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1) (n : ℕ) :
    gaussian_binomial q n n = 1 := by
  simp [gaussian_binomial, show q_factorial q 0 = 1 from by simp [q_factorial], fac_ne q h]

private theorem bin_out (q : K) {n k : ℕ} (hk : n < k) :
    gaussian_binomial q n k = 0 := by
  simp [gaussian_binomial, not_le.mpr hk]

theorem gaussian_pascal_succ (q : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1)
    (n k : ℕ) (hk : k ≤ n) :
    gaussian_binomial q (n+1) (k+1) =
      gaussian_binomial q n (k+1) + q^(n-k)*gaussian_binomial q n k := by
  by_cases e : k = n
  · subst k
    simp [bin_diag q h, bin_out q (Nat.lt_succ_self n)]
  have hkn : k < n := lt_of_le_of_ne hk e
  have hh : k+1 ≤ n := by omega
  have hfac : n-(k+1)+1=n-k := by omega
  have hsub : n+1-(k+1)=n-k := by omega
  have hpow : q^(n+1)=q^(n-k)*q^(k+1) := by rw [← pow_add, show n-k+(k+1)=n+1 by omega]
  simp only [gaussian_binomial, if_pos hh, if_pos hk, if_pos (by omega : k+1 ≤ n+1),
    hsub, fac_succ q n, fac_succ q k]
  rw [← hfac, fac_succ, hfac, hpow]
  have h1 := fac_ne q h n
  have h2 := fac_ne q h k
  have h3 := fac_ne q h (n-(k+1))
  have h4 : 1-q^(k+1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (h _ (by omega)))
  have h5 : 1-q^(n-k) ≠ 0 := sub_ne_zero.mpr (Ne.symm (h _ (by omega)))
  field_simp
  ring

private def tri (k : ℕ) := ∑ j ∈ range k, j

private theorem tri_succ (k : ℕ) : tri (k+1) = tri k+k := by simp [tri, Finset.sum_range_succ]

private def weighted (q z : K) (n k : ℕ) :=
  (-1 : K)^k * q^(tri k) * gaussian_binomial q n k * z^k

private theorem weighted_succ (q z : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1)
    (n k : ℕ) (hk : k ≤ n) :
    weighted q z (n+1) (k+1) =
      weighted q z n (k+1) - z*q^n*weighted q z n k := by
  unfold weighted
  rw [gaussian_pascal_succ q h n k hk]
  have hpow : q^k * q^(n-k) = q^n := by rw [← pow_add]; congr; omega
  have htri : q^(tri k + k) * q^(n-k) = q^(tri k)*q^n := by
    rw [pow_add, mul_assoc, hpow]
  rw [tri_succ, pow_succ (-1 : K), pow_succ z]
  calc
    (-1 : K)^k * -1 * q^(tri k + k) *
          (gaussian_binomial q n (k+1) + q^(n-k)*gaussian_binomial q n k) * (z^k*z) =
      (-1 : K)^k * -1 * q^(tri k+k) * gaussian_binomial q n (k+1) * (z^k*z) -
      z * (q^(tri k+k)*q^(n-k)) * ((-1 : K)^k * gaussian_binomial q n k * z^k) := by ring
    _ = _ := by rw [htri]; ring

private theorem weighted_zero (q z : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1) (n : ℕ) :
    weighted q z n 0 = 1 := by simp [weighted, tri, bin_zero q h]

private theorem weighted_out (q z : K) (n : ℕ) : weighted q z n (n+1)=0 := by
  simp [weighted, bin_out q (Nat.lt_succ_self n)]

private theorem weighted_expansion (q z : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1)
    (n : ℕ) : q_pochhammer z q n = ∑ k ∈ range (n+1), weighted q z n k := by
  induction n with
  | zero => simp [q_pochhammer, weighted_zero q z h]
  | succ n ih =>
    have hz : weighted q z n (n+1)=0 := weighted_out q z n
    have hshift : (∑ k ∈ range (n+1), weighted q z n (k+1)) + 1 =
        ∑ k ∈ range (n+1), weighted q z n k := by
      rw [← weighted_zero q z h n, ← Finset.sum_range_succ', Finset.sum_range_succ, hz, add_zero]
    calc
      q_pochhammer z q (n+1) = q_pochhammer z q n * (1-z*q^n) := by
        simp [q_pochhammer, prod_range_succ]
      _ = (∑ k ∈ range (n+1), weighted q z n k)*(1-z*q^n) := by rw [ih]
      _ = (∑ k ∈ range (n+1), weighted q z n (k+1)) -
            z*q^n*(∑ k ∈ range (n+1), weighted q z n k) + 1 := by
        rw [← hshift]; ring
      _ = (∑ k ∈ range (n+1), weighted q z (n+1) (k+1)) + weighted q z (n+1) 0 := by
        rw [weighted_zero q z h, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        symm
        exact weighted_succ q z h n k (by simpa using Finset.mem_range.mp hk)
      _ = _ := by rw [← Finset.sum_range_succ']

theorem finite_q_binomial (q z : K) (h : ∀ j : ℕ, j ≠ 0 → q^j ≠ 1)
    (n : ℕ) :
    q_pochhammer z q n = ∑ k ∈ range (n+1),
      (-1 : K)^k * q^(k*(k-1)/2) * gaussian_binomial q n k * z^k := by
  simpa [weighted, tri, Finset.sum_range_id] using weighted_expansion q z h n

private theorem complex_powers_ne_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ j : ℕ, j ≠ 0 → (q : ℂ)^j ≠ 1 := by
  intro j hj
  have H : q^j < 1 := pow_lt_one₀ hq0.le hq1 hj
  intro E
  have H' := congrArg Complex.re E
  rw [← Complex.ofReal_pow] at H'
  simpa using (ne_of_lt H) H'

/-- Math Workspace anchor: h-0ce47237af97dcdb. The Gaussian Pascal recurrence for positive index, including the upper boundary. -/
theorem gaussian_pascal_complex (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n k : ℕ) (hk : k ≤ n) :
    gaussian_binomial (q : ℂ) (n+1) (k+1) =
      gaussian_binomial (q : ℂ) n (k+1) + (q : ℂ)^(n-k)*gaussian_binomial (q : ℂ) n k :=
  gaussian_pascal_succ (q : ℂ) (complex_powers_ne_one q hq0 hq1) n k hk

/-- Math Workspace anchor: h-0ce47237af97dcdb. The index-zero boundary of the Gaussian Pascal recurrence. -/
theorem gaussian_pascal_zero_complex (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    gaussian_binomial (q : ℂ) (n+1) 0 = gaussian_binomial (q : ℂ) n 0 ∧
    gaussian_binomial (q : ℂ) n 0 = 1 := by
  have h := complex_powers_ne_one q hq0 hq1
  simp [bin_zero (q : ℂ) h]

/-- Math Workspace anchor: h-80751e053c73eb8c. The finite q-binomial expansion for real q in (0,1) and complex z. -/
theorem finite_q_binomial_complex (q : ℝ) (z : ℂ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    q_pochhammer z (q : ℂ) n = ∑ k ∈ range (n+1),
      (-1 : ℂ)^k * (q : ℂ)^(k*(k-1)/2) * gaussian_binomial (q : ℂ) n k * z^k := by
  exact finite_q_binomial (q : ℂ) z (complex_powers_ne_one q hq0 hq1) n

end MathLibrary.SpecialFunctions
