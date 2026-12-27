import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.GevreyProduct

open Set
open scoped BigOperators ContDiff

/-- The factorials in one Leibniz summand factor out exactly as in the Gevrey estimate. -/
theorem choose_factorial_rpow_factor {n k : ℕ} (hk : k ≤ n) (s : ℝ) :
    (n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s =
      (n.factorial : ℝ) ^ s * (n.choose k : ℝ) ^ (1 - s) := by
  let q := (n.choose k : ℝ)
  let a := (k.factorial : ℝ)
  let b := ((n - k).factorial : ℝ)
  change q * a ^ s * b ^ s = (n.factorial : ℝ) ^ s * q ^ (1 - s)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hFact : q * a * b = (n.factorial : ℝ) := by
    dsimp [q, a, b]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hPower : q ^ s * q ^ (1 - s) = q := by
    rw [← Real.rpow_add hq, show s + (1 - s) = 1 by ring, Real.rpow_one]
  rw [← hFact, Real.mul_rpow (mul_nonneg hq.le ha) hb, Real.mul_rpow hq.le ha]
  calc
    _ = (q ^ s * q ^ (1 - s)) * a ^ s * b ^ s := by rw [hPower]
    _ = _ := by ring

private theorem choose_factorial_rpow_le {n k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    (n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s ≤
      (n.factorial : ℝ) ^ s := by
  have hq : (1 : ℝ) ≤ n.choose k := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [choose_factorial_rpow_factor hk]
  calc
    _ ≤ (n.factorial : ℝ) ^ s * 1 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hq (sub_nonpos.mpr hs))
        (by positivity)
    _ = _ := mul_one _

/-- The product estimate on a fixed subset of an open smoothness domain,
with a common exponential constant for the two factors. -/
theorem iteratedDeriv_product_bound {U K : Set ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {s C_f C_g A : ℝ} (hs : 1 ≤ s) (hCf : 0 ≤ C_f) (hCg : 0 ≤ C_g) (hA : 0 ≤ A)
    (hfBound : ∀ n : ℕ, ∀ x ∈ K,
      |iteratedDeriv n f x| ≤ C_f * A ^ n * (n.factorial : ℝ) ^ s)
    (hgBound : ∀ n : ℕ, ∀ x ∈ K,
      |iteratedDeriv n g x| ≤ C_g * A ^ n * (n.factorial : ℝ) ^ s) :
    ∀ n : ℕ, ∀ x ∈ K,
      |iteratedDeriv n (fun t => f t * g t) x| ≤ C_f * C_g * (2 * A) ^ n * (n.factorial : ℝ) ^ s := by
  intro n x hx
  let M : ℝ := C_f * C_g * A ^ n * (n.factorial : ℝ) ^ s
  have hM : 0 ≤ M := by positivity
  have hfAt := ((contDiffOn_infty.mp hf) n).contDiffAt (hU.mem_nhds (hKU hx))
  have hgAt := ((contDiffOn_infty.mp hg) n).contDiffAt (hU.mem_nhds (hKU hx))
  have hLeibniz := iteratedDeriv_fun_mul hfAt hgAt
  have hTerm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      |(n.choose j : ℝ) * iteratedDeriv j f x * iteratedDeriv (n - j) g x| ≤ M := by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hChoose : 0 ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
    have hForce : 0 ≤ (n.choose j : ℝ) * (C_f * A ^ j * (j.factorial : ℝ) ^ s) := by
      positivity
    have hPower : A ^ j * A ^ (n - j) = A ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hjn]
    rw [abs_mul, abs_mul, abs_of_nonneg hChoose]
    calc
      _ ≤ ((n.choose j : ℝ) * (C_f * A ^ j * (j.factorial : ℝ) ^ s)) *
          (C_g * A ^ (n - j) * ((n - j).factorial : ℝ) ^ s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hfBound j x hx) hChoose) (hgBound (n - j) x hx)
          (abs_nonneg _) hForce
      _ = (C_f * C_g * A ^ n) *
          ((n.choose j : ℝ) * (j.factorial : ℝ) ^ s * ((n - j).factorial : ℝ) ^ s) := by
        rw [← hPower]
        ring
      _ ≤ M := mul_le_mul_of_nonneg_left (choose_factorial_rpow_le hjn hs) (by positivity)
  have hCount : (n : ℝ) + 1 ≤ 2 ^ n := by
    have hn : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hn
  calc
    _ = |∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * iteratedDeriv j f x * iteratedDeriv (n - j) g x| :=
      congrArg abs hLeibniz
    _ ≤ ∑ j ∈ Finset.range (n + 1),
        |(n.choose j : ℝ) * iteratedDeriv j f x * iteratedDeriv (n - j) g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (n + 1), M := Finset.sum_le_sum hTerm
    _ = ((n : ℝ) + 1) * M := by simp [nsmul_eq_mul]
    _ ≤ 2 ^ n * M := mul_le_mul_of_nonneg_right hCount hM
    _ = _ := by
      rw [mul_pow]
      dsimp [M]
      ring

end MathLibrary.Analysis.GevreyProduct
