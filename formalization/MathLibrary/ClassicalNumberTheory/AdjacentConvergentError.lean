import MathLibrary.ClassicalNumberTheory.BestApproximation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exact adjacent second-kind error identity and the large-coefficient bound. -/

namespace MathLibrary.ClassicalNumberTheory

open GenContFract

noncomputable section

private theorem denominator_pos {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < (GenContFract.of x).dens n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos)
    (irrational_cf_fib_le_den hx n)

/-- The ordinary second-kind error multiplied by the positive convergent denominator. -/
def cfNormalizedError (x : ℝ) (n : ℕ) : ℝ :=
  let g := GenContFract.of x
  g.dens n * |g.dens n * x - g.nums n|

/-- The two absolute second-kind errors fill the determinant exactly.
Math Workspace anchor: h-beb383d431f759c3 -/
theorem cf_adjacent_error_sum {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    g.dens (n+1) * |g.dens n*x-g.nums n| +
      g.dens n * |g.dens (n+1)*x-g.nums (n+1)| = 1 := by
  let g := GenContFract.of x
  let a := g.dens n
  let b := g.dens (n+1)
  let e := a*x-g.nums n
  let f := b*x-g.nums (n+1)
  have ha : 0 < a := denominator_pos hx n
  have hb : 0 < b := denominator_pos hx (n+1)
  have hopp : e*f < 0 := cf_adjacent_errors_opposite hx n
  have hdet := cf_current_previous_determinant hx (n+1)
  dsimp only at hdet
  rw [← nth_cont_eq_succ_nth_contAux, ← num_eq_conts_a, ← den_eq_conts_b] at hdet
  have herr : b*e-a*f = (-1 : ℝ)^(n+1+1) := by
    calc
      b*e-a*f = g.nums (n+1)*g.dens n-g.nums n*g.dens (n+1) := by
        dsimp [e,f,a,b]
        ring
      _ = _ := hdet
  have habs : |b*e-a*f| = 1 := by rw [herr, abs_neg_one_pow]
  change b*|e|+a*|f| = 1
  rcases mul_neg_iff.mp hopp with h | h
  · have he : 0 < b*e := mul_pos hb h.1
    have hf : a*f < 0 := mul_neg_of_pos_of_neg ha h.2
    have hh : 0 ≤ b*e-a*f := by linarith
    rw [abs_of_nonneg hh] at habs
    rw [abs_of_pos h.1, abs_of_neg h.2]
    nlinarith
  · have he : b*e < 0 := mul_neg_of_pos_of_neg hb h.1
    have hf : 0 < a*f := mul_pos ha h.2
    have hh : b*e-a*f ≤ 0 := by linarith
    rw [abs_of_nonpos hh] at habs
    rw [abs_of_neg h.1, abs_of_pos h.2]
    nlinarith

/-- The denominator ratio is at least one and its weighting of adjacent normalized
errors gives precisely one.
Math Workspace anchor: h-beb383d431f759c3 -/
theorem cf_weighted_adjacent_error {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    let u := g.dens (n+1) / g.dens n
    1 ≤ u ∧ u*cfNormalizedError x n + cfNormalizedError x (n+1)/u = 1 := by
  let g := GenContFract.of x
  have ha : 0 < g.dens n := denominator_pos hx n
  have hb : 0 < g.dens (n+1) := denominator_pos hx (n+1)
  have hm : g.dens n ≤ g.dens (n+1) := GenContFract.of_den_mono (v := x) (n := n)
  change 1 ≤ g.dens (n+1) / g.dens n ∧
    g.dens (n+1) / g.dens n * cfNormalizedError x n +
      cfNormalizedError x (n+1) / (g.dens (n+1)/g.dens n) = 1
  refine ⟨(le_div_iff₀ ha).mpr (by simpa only [one_mul] using hm), ?_⟩
  calc
    _ = g.dens (n+1) * |g.dens n*x-g.nums n| +
        g.dens n * |g.dens (n+1)*x-g.nums (n+1)| := by
      change g.dens (n+1) / g.dens n * (g.dens n * |g.dens n*x-g.nums n|) +
          (g.dens (n+1) * |g.dens (n+1)*x-g.nums (n+1)|) /
            (g.dens (n+1) / g.dens n) = _
      field_simp [ha.ne',hb.ne']
    _ = 1 := cf_adjacent_error_sum hx n

/-- A partial quotient of at least two forces a denominator ratio of at least two.
Math Workspace anchor: h-2d0927ac73ac3cf9 -/
theorem cf_large_partial_quotient_ratio {x : ℝ} (hx : Irrational x) (n : ℕ)
    (hA : 2 ≤ ⌊cfCompleteQuotient x (n+1)⌋) :
    2 ≤ (GenContFract.of x).dens (n+1) / (GenContFract.of x).dens n := by
  let g := GenContFract.of x
  have ha : 0 < g.dens n := denominator_pos hx n
  have hAreal : (2 : ℝ) ≤ (⌊cfCompleteQuotient x (n+1)⌋ : ℝ) := by exact_mod_cast hA
  have hrec := (cf_continuants_step hx n).2
  change g.dens (n+1) = (⌊cfCompleteQuotient x (n+1)⌋ : ℝ)*g.dens n +
    (g.contsAux n).b at hrec
  have hh : 0 ≤ (g.contsAux n).b := zero_le_of_contsAux_b
  have hm := mul_le_mul_of_nonneg_right hAreal ha.le
  change 2 ≤ g.dens (n+1) / g.dens n
  apply (le_div_iff₀ ha).mpr
  linarith

private theorem sqrtFive_lt_ratio_plus_inverse {u : ℝ} (hu : 2 ≤ u) :
    √(5 : ℝ) < u + 1/u := by
  have hpos : 0 < u := by linarith
  have hpoly := mul_nonneg (show 0 ≤ u-2 by linarith) (show 0 ≤ u-1/2 by linarith)
  have hInv : (1/u)*u = 1 := div_mul_cancel₀ 1 hpos.ne'
  have hLower : (5/2 : ℝ) ≤ u+1/u := by
    have hm : (5/2 : ℝ)*u ≤ (u+1/u)*u := by nlinarith [hpoly,hInv]
    exact le_of_mul_le_mul_right hm hpos
  have hUpper : √(5 : ℝ) < 5/2 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact hUpper.trans_le hLower

/-- If the actual next partial quotient is at least two, the weighted
two-error identity forces at least one normalized error strictly below
the Hurwitz threshold.
Math Workspace anchor: h-2d0927ac73ac3cf9 -/
theorem cf_large_partial_quotient_one_small {x : ℝ} (hx : Irrational x) (n : ℕ)
    (hA : 2 ≤ ⌊cfCompleteQuotient x (n+1)⌋) :
    cfNormalizedError x n < 1 / √5 ∨
      cfNormalizedError x (n+1) < 1 / √5 := by
  let g := GenContFract.of x
  let u := g.dens (n+1) / g.dens n
  have hu : 2 ≤ u := cf_large_partial_quotient_ratio hx n hA
  have hup : 0 < u := by linarith
  have hw : u*cfNormalizedError x n + cfNormalizedError x (n+1)/u = 1 :=
    (cf_weighted_adjacent_error hx n).2
  by_cases h₀ : cfNormalizedError x n < 1/√5
  · exact Or.inl h₀
  right
  by_contra h₁
  have hl := mul_le_mul_of_nonneg_left (le_of_not_gt h₀) hup.le
  have hr := div_le_div_of_nonneg_right (le_of_not_gt h₁) hup.le
  have hsum := add_le_add hl hr
  have hrewrite : u*(1/√5) + (1/√5)/u = (u+1/u)/√5 := by ring
  rw [hrewrite,hw] at hsum
  have hspos : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hupper := (div_le_iff₀ hspos).mp hsum
  have hlower := sqrtFive_lt_ratio_plus_inverse hu
  linarith

end

end MathLibrary.ClassicalNumberTheory
