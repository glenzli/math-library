import MathLibrary.Analysis.Taylor

/-! # A cubic Taylor remainder and the sharp factorial coefficient -/

open Set
open scoped BigOperators

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

/-- The first three Taylor coefficients at one and the constant third
derivative of the cubic, with derivatives taken within the unit interval. -/
theorem cubic_jet_on_unit :
    let d (k : ℕ) := iteratedDerivWithin k (fun t : ℝ => t ^ 3) (Icc 0 1)
    d 0 1 = 1 ∧ d 1 1 = 3 ∧ d 2 1 = 6 ∧ ∀ t ∈ Icc 0 1, d 3 t = 6 := by
  intro d
  have ht (k : ℕ) (t : ℝ) (hx : t ∈ Icc 0 1) :
      d k t = ((3 : ℕ).descFactorial k : ℝ) * t ^ (3 - k) :=
    iteratedDerivWithin_pow hx (uniqueDiffOn_Icc zero_lt_one) 3 k
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_, fun t hx => ?_⟩
  · rw [ht 0 1 hOne]
    norm_num
  · rw [ht 1 1 hOne]
    norm_num [Nat.descFactorial]
  · rw [ht 2 1 hOne]
    norm_num [Nat.descFactorial]
  · rw [ht 3 t hx]
    norm_num [Nat.descFactorial_self, Nat.factorial_succ]

theorem cubic_taylor_at_one (x : ℝ) :
    taylorWithinEval (fun t : ℝ => t ^ 3) 2 (Icc 0 1) 1 x =
      1 + 3 * (x - 1) + 3 * (x - 1) ^ 2 := by
  obtain ⟨h₀, h₁, h₂, _⟩ := cubic_jet_on_unit
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ, smul_eq_mul, h₀, h₁, h₂, Nat.factorial_succ]
  ring

private theorem orientedIntegral_squared_kernel (x : ℝ) :
    orientedIntegral (fun t : ℝ => (x - t) ^ 2) 1 x = (x - 1) ^ 3 / 3 := by
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (by fun_prop),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ 2) x, sub_self, integral_pow]
  norm_num

/-- Taylor's integral remainder for the cubic retains its sign when
integrating from one to a smaller point. -/
theorem cubic_taylor_integral_remainder {x : ℝ} (hx : x ∈ Icc 0 1) :
    let R := x ^ 3 - taylorWithinEval (fun t : ℝ => t ^ 3) 2 (Icc 0 1) 1 x
    R = 3 * orientedIntegral (fun t : ℝ => (x - t) ^ 2) 1 x ∧
      R = (x - 1) ^ 3 ∧ (x < 1 → R < 0) := by
  intro R
  let kernel (t : ℝ) := (x - t) ^ 2
  let d := iteratedDerivWithin 3 (fun t : ℝ => t ^ 3) (Icc 0 1)
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hJ := uIcc_subset_Icc hOne hx
  have hf : ContDiffOn ℝ 3 (fun t : ℝ => t ^ 3) (Icc 0 1) := by fun_prop
  have hd t (ht : t ∈ Icc (0 : ℝ) 1) : d t = 6 := cubic_jet_on_unit.2.2.2 t ht
  have hK : ContinuousOn kernel (uIcc 1 x) := by dsimp [kernel]; fun_prop
  have hdCont : ContinuousOn d (Icc 0 1) :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  have hIntegrand : ContinuousOn (fun t => kernel t * d t) (uIcc 1 x) :=
    hK.mul (hdCont.mono hJ)
  have hcongr : EqOn (fun t => kernel t * d t) (fun t => 6 * kernel t) (uIcc 1 x) := by
    intro t ht
    change kernel t * d t = 6 * kernel t
    rw [hd t (hJ ht), mul_comm]
  have hFactor : orientedIntegral (fun t => kernel t * d t) 1 x = 6 * orientedIntegral kernel 1 x := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hIntegrand,
      intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      ← orientedIntegral_eq_intervalIntegral_of_continuousOn hK]
  have hRemainder := (taylor_oriented_integral_remainders (n := 2) zero_lt_one hOne hx hf).1
  change R = orientedIntegral (fun t => kernel t * d t) 1 x / (Nat.factorial 2 : ℝ) at hRemainder
  have hSigned : R = 3 * orientedIntegral kernel 1 x := by
    rw [hRemainder, hFactor]
    norm_num [Nat.factorial_succ]
    ring
  have hCube : R = (x - 1) ^ 3 := by
    rw [hSigned, show orientedIntegral kernel 1 x = _ from orientedIntegral_squared_kernel x]
    ring
  refine ⟨hSigned, hCube, fun hxlt => ?_⟩
  rw [hCube, pow_succ]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hxlt.ne)) (sub_neg.mpr hxlt)

theorem cubic_taylor_bound_at_one_attained {x : ℝ} (hx : x ∈ Icc 0 1) :
    let d := iteratedDerivWithin 3 (fun t : ℝ => t ^ 3) (Icc 0 1)
    let R := x ^ 3 - taylorWithinEval (fun t : ℝ => t ^ 3) 2 (Icc 0 1) 1 x
    ∃ m ∈ uIcc 1 x, IsMaxOn (fun t => |d t|) (uIcc 1 x) m ∧
      |d m| = 6 ∧ |R| = |d m| * |x - 1| ^ 3 / (Nat.factorial 3 : ℝ) := by
  intro d R
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hd t (ht : t ∈ Icc (0 : ℝ) 1) : d t = 6 := cubic_jet_on_unit.2.2.2 t ht
  have hJ := uIcc_subset_Icc hOne hx
  refine ⟨1, left_mem_uIcc, ?_, ?_, ?_⟩
  · intro t ht
    change |d t| ≤ |d 1|
    rw [hd t (hJ ht), hd 1 hOne]
  · norm_num [hd 1 hOne]
  · have hR : R = (x - 1) ^ 3 := (cubic_taylor_integral_remainder hx).2.1
    rw [hR, abs_pow, hd 1 hOne]
    norm_num [Nat.factorial_succ]

/-- The monomial of degree one above the Taylor order attains the factorial
remainder bound at the endpoints of the unit interval. -/
theorem monomial_taylor_at_zero_unit (n : ℕ) :
    let g (t : ℝ) := t ^ (n + 1)
    let d := iteratedDerivWithin (n + 1) g (Icc 0 1)
    let R := g 1 - taylorWithinEval g n (Icc 0 1) 0 1
    (∀ k ≤ n, iteratedDerivWithin k g (Icc 0 1) 0 = 0) ∧
      (∀ t ∈ Icc 0 1, d t = ((n + 1).factorial : ℝ)) ∧
      (∀ x, taylorWithinEval g n (Icc 0 1) 0 x = 0) ∧
      R = 1 ∧ |R| = |d 0| * |(1 : ℝ) - 0| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  intro g d R
  have hZero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have hvanish (k : ℕ) (hk : k ≤ n) : iteratedDerivWithin k g (Icc 0 1) 0 = 0 := by
    dsimp only [g]
    rw [iteratedDerivWithin_pow hZero hu, zero_pow (by omega), mul_zero]
  have hd t (ht : t ∈ Icc (0 : ℝ) 1) : d t = ((n + 1).factorial : ℝ) := by
    simp only [g, d, iteratedDerivWithin_pow ht hu, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self]
  have hpoly (x : ℝ) : taylorWithinEval g n (Icc 0 1) 0 x = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hvanish k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]
  have hR : R = 1 := by simp [R, g, hpoly]
  have hfac : 0 < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  refine ⟨hvanish, hd, hpoly, hR, ?_⟩
  simp [hR, hd 0 hZero, abs_of_pos hfac, hfac.ne']

/-- Any universal coefficient for the Taylor error estimate is at least the
reciprocal factorial, already for functions on the unit interval. -/
theorem taylor_factorial_coefficient_optimal_on_unit (n : ℕ) {C : ℝ}
    (hC : ∀ (f : ℝ → ℝ) (a x m : ℝ),
      ContDiffOn ℝ (n + 1) f (Icc 0 1) → a ∈ Icc 0 1 → x ∈ Icc 0 1 → m ∈ uIcc a x →
        IsMaxOn (fun t => |iteratedDerivWithin (n + 1) f (Icc 0 1) t|) (uIcc a x) m →
        |f x - taylorWithinEval f n (Icc 0 1) a x| ≤
          C * |iteratedDerivWithin (n + 1) f (Icc 0 1) m| * |x - a| ^ (n + 1)) :
    1 / ((n + 1).factorial : ℝ) ≤ C := by
  let g (t : ℝ) := t ^ (n + 1)
  let d := iteratedDerivWithin (n + 1) g (Icc 0 1)
  have hZero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hfac : 0 < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  obtain ⟨_, hd, _, hR, _⟩ := monomial_taylor_at_zero_unit n
  change ∀ t ∈ Icc 0 1, d t = ((n + 1).factorial : ℝ) at hd
  change g 1 - taylorWithinEval g n (Icc 0 1) 0 1 = 1 at hR
  have hmax : IsMaxOn (fun t => |d t|) (uIcc 0 1) 0 := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc hZero hOne) ht
    change |d t| ≤ |d 0|
    rw [hd t ht', hd 0 hZero]
  have hg : ContDiffOn ℝ (n + 1) g (Icc 0 1) := by
    dsimp only [g]
    fun_prop
  have h := hC g 0 1 0 hg hZero hOne left_mem_uIcc hmax
  change |g 1 - taylorWithinEval g n (Icc 0 1) 0 1| ≤ C * |d 0| * |(1 : ℝ) - 0| ^ (n + 1) at h
  exact (div_le_iff₀ hfac).mpr (by simpa [hR, hd 0 hZero, abs_of_pos hfac] using h)

end MathLibrary.Analysis
