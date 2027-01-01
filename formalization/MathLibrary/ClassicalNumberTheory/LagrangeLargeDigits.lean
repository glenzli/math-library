import MathLibrary.ClassicalNumberTheory.LagrangeUnboundedDigits
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Filter
open scoped ENNReal Topology

/-- A recurring lower bound on the true positive partial quotients
lifts to the actual extended-real double-tail limsup.
Math Workspace anchor: h-c17b3581de93633a -/
theorem lagrange_frequent_large_digits_limsup {x : ℝ} (hx : Irrational x) (m : ℕ)
    (h : ∀ N : ℕ, ∃ j≥N, m≤lagrangePositiveDigit x j) :
    ENNReal.ofReal (m:ℝ)≤limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop := by
  have hfre : ∃ᶠ j : ℕ in atTop,
      ENNReal.ofReal (m:ℝ)≤ENNReal.ofReal (lagrangeDoubleTail x j) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨j,hj,hm⟩ := h N
    refine ⟨j,hj,ENNReal.ofReal_le_ofReal ?_⟩
    exact (show (m:ℝ)≤(lagrangePositiveDigit x j:ℝ) from by exact_mod_cast hm).trans
      (lagrange_double_tail_digit_bounds hx j).1
  exact le_limsup_of_frequently_le' hfre

/-- The actual L and c bounds for any recurring positive threshold m,
using the textbook's preceding identification of L with the limsup.
Math Workspace anchor: h-c17b3581de93633a -/
theorem lagrange_frequent_large_digits_bounds {x : ℝ} (hx : Irrational x) {m : ℕ}
    (hm : 0<m) (h : ∀ N : ℕ, ∃ j≥N, m≤lagrangePositiveDigit x j)
    (hL : lagrangeL x=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop) :
    ENNReal.ofReal (m:ℝ)≤lagrangeL x ∧
    lagrangeApproximationConstant x≤ENNReal.ofReal (1/(m:ℝ)) := by
  have hb := lagrange_frequent_large_digits_limsup hx m h
  rw [←hL] at hb
  refine ⟨hb,?_⟩
  have hi := ENNReal.inv_le_inv' hb
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  unfold lagrangeL at hi
  rw [inv_inv,← ENNReal.ofReal_inv_of_pos hm',← one_div] at hi
  exact hi

/-- The source compares the reciprocal four threshold to the reciprocal
of the square-root-eight spectrum point by a strict real inequality.
Math Workspace anchor: h-c17b3581de93633a -/
theorem lagrange_four_reciprocal_strict :
    ENNReal.ofReal (1/4:ℝ)<ENNReal.ofReal (1/Real.sqrt 8) := by
  have hs : 0<Real.sqrt (8:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hb : Real.sqrt (8:ℝ)<4 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  apply (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hs)).2
  exact one_div_lt_one_div_of_lt hs hb

/-- Exercise 30.2, including the extended-real zero-error case. If
partial quotients at least four recur arbitrarily far out, L≥4 and
the actual liminf c cannot be the reciprocal of sqrt(8).
Math Workspace anchor: h-c17b3581de93633a -/
theorem lagrange_frequent_four_digits {x : ℝ} (hx : Irrational x)
    (h : ∀ N : ℕ, ∃ j≥N, 4≤lagrangePositiveDigit x j)
    (hL : lagrangeL x=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop) :
    ENNReal.ofReal 4≤lagrangeL x ∧
    lagrangeApproximationConstant x≤ENNReal.ofReal (1/4:ℝ) ∧
    lagrangeApproximationConstant x<ENNReal.ofReal (1/Real.sqrt 8) ∧
    lagrangeApproximationConstant x≠ENNReal.ofReal (1/Real.sqrt 8) := by
  obtain ⟨h4,hc⟩ := lagrange_frequent_large_digits_bounds hx (by decide : 0<4) h hL
  have h4' : ENNReal.ofReal 4≤lagrangeL x := by simpa only [Nat.cast_ofNat] using h4
  norm_num only [Nat.cast_ofNat] at hc
  have hstrict := lt_of_le_of_lt hc lagrange_four_reciprocal_strict
  exact ⟨h4',hc,hstrict,ne_of_lt hstrict⟩

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.lagrange_frequent_large_digits_limsup
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_frequent_large_digits_limsup
#check MathLibrary.ClassicalNumberTheory.lagrange_frequent_large_digits_bounds
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_frequent_large_digits_bounds
#check MathLibrary.ClassicalNumberTheory.lagrange_four_reciprocal_strict
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_four_reciprocal_strict
#check MathLibrary.ClassicalNumberTheory.lagrange_frequent_four_digits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_frequent_four_digits
