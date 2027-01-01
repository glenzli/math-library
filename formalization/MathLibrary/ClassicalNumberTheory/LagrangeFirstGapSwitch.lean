import MathLibrary.ClassicalNumberTheory.LagrangeUnboundedDigits
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Filter
open scoped ENNReal Topology

/-- Exact decomposition of the true complete quotient into its harmonic
tail and positive partial quotient.
Math Workspace anchor: h-904c7d8301a247de -/
theorem lagrange_forward_fraction {x : ℝ} (hx : Irrational x) (j : ℕ) :
    cfCompleteQuotient x (j+1) =
      (lagrangePositiveDigit x j:ℝ)+1/cfCompleteQuotient x (j+2) := by
  have hc := congrArg (fun z : ℤ => (z:ℝ)) (lagrange_positive_digit_exact hx j).2
  simp only [Int.cast_natCast] at hc
  have hi : (cfCompleteQuotient x (j+2))⁻¹=Int.fract (cfCompleteQuotient x (j+1)) := by
    change ((Int.fract (cfCompleteQuotient x (j+1)))⁻¹)⁻¹=_
    exact inv_inv _
  rw [hc,one_div,hi,Int.fract]
  ring

/-- If the next positive digit is at most m, the genuine reciprocal
forward tail is at least 1/(m+1).
Math Workspace anchor: h-904c7d8301a247de -/
theorem lagrange_forward_tail_lower {x : ℝ} (hx : Irrational x)
    {j m : ℕ} (h : lagrangePositiveDigit x j≤m) :
    1/((m:ℝ)+1)≤1/cfCompleteQuotient x (j+1) := by
  have hc := congrArg (fun z : ℤ => (z:ℝ)) (lagrange_positive_digit_exact hx j).2
  simp only [Int.cast_natCast] at hc
  have hm : (lagrangePositiveDigit x j:ℝ)≤m := by exact_mod_cast h
  have hq := cfCompleteQuotient_succ_gt_one hx j
  have hu := Int.lt_floor_add_one (cfCompleteQuotient x (j+1))
  have hh : cfCompleteQuotient x (j+1)≤(m:ℝ)+1 := by linarith
  exact div_le_div_of_nonneg_left zero_le_one (by linarith) hh

/-- The analogous lower bound for the actual backward denominator ratio,
using the real recurrence and its previous ratio in [0,1].
Math Workspace anchor: h-904c7d8301a247de -/
theorem lagrange_backward_tail_lower {x : ℝ} (hx : Irrational x)
    {j m : ℕ} (h : lagrangePositiveDigit x j≤m) :
    1/((m:ℝ)+1)≤lagrangeBackwardTail x (j+1) := by
  have hpos := lagrange_positive_digit_exact hx j
  have hc := congrArg (fun z : ℤ => (z:ℝ)) hpos.2
  simp only [Int.cast_natCast] at hc
  have hd : (1:ℝ)≤lagrangePositiveDigit x j := by exact_mod_cast hpos.1
  have hm : (lagrangePositiveDigit x j:ℝ)≤m := by exact_mod_cast h
  obtain ⟨hb,hb'⟩ := lagrange_backward_unit_interval hx j
  rw [lagrange_backward_step hx j,←hc]
  exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)

/-- At an actual (1,2) switch followed by either 1 or 2, the actual
double-tail quantity is at least 17/6.
Math Workspace anchor: h-904c7d8301a247de -/
theorem lagrange_switch_one_two_tail_lower {x : ℝ} (hx : Irrational x) (i : ℕ)
    (ha : lagrangePositiveDigit x i=1)
    (hb : lagrangePositiveDigit x (i+1)=2)
    (hc : lagrangePositiveDigit x (i+2)≤2) :
    (17/6:ℝ)≤lagrangeDoubleTail x (i+1) := by
  have hback := lagrange_backward_tail_lower hx (show lagrangePositiveDigit x i≤1 from ha.le)
  have hfront := lagrange_forward_tail_lower hx hc
  have hdecomp := lagrange_forward_fraction hx (i+1)
  rw [hb] at hdecomp
  norm_num at hdecomp hback hfront
  unfold lagrangeDoubleTail
  linarith

/-- The strict integer-square comparison in the source.
Math Workspace anchor: h-904c7d8301a247de -/
theorem lagrange_switch_bound_strict :
    (17/6:ℝ)^2=289/36 ∧ (8:ℝ)=288/36 ∧
    Real.sqrt 8<(17/6:ℝ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

/-- Cofinitely having only the two digits and frequently having an
adjacent (1,2) switch gives a lower bound on the actual double-tail limsup.
Math Workspace anchor: h-904c7d8301a247de -/
theorem lagrange_switch_one_two_limsup {x : ℝ} (hx : Irrational x)
    (htail : ∃ N : ℕ, ∀ i≥N, lagrangePositiveDigit x i=1 ∨ lagrangePositiveDigit x i=2)
    (hswitch : ∀ N : ℕ, ∃ i≥N, lagrangePositiveDigit x i=1 ∧
      lagrangePositiveDigit x (i+1)=2) :
    ENNReal.ofReal (17/6:ℝ)≤limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop := by
  obtain ⟨N,hN⟩ := htail
  have hfre : ∃ᶠ j : ℕ in atTop,
      ENNReal.ofReal (17/6:ℝ)≤ENNReal.ofReal (lagrangeDoubleTail x j) := by
    apply frequently_atTop.mpr
    intro B
    obtain ⟨i,hi,ha,hb⟩ := hswitch (max N B)
    have hn : N ≤ i+2 := by have := le_trans (le_max_left N B) hi; omega
    have hc : lagrangePositiveDigit x (i+2)≤2 := by
      rcases hN (i+2) hn with h | h <;> omega
    refine ⟨i+1,?_,ENNReal.ofReal_le_ofReal (lagrange_switch_one_two_tail_lower hx i ha hb hc)⟩
    have := le_trans (le_max_right N B) hi
    omega
  exact le_limsup_of_frequently_le' hfre

/-- Exercise 30.1. The earlier textbook identification of the genuine
Lagrange constant with the double-tail limsup is an explicit known
premise, not an independently assumed switch estimate.
Math Workspace anchor: h-904c7d8301a247de -/
theorem lagrange_switch_one_two_L_lower {x : ℝ} (hx : Irrational x)
    (htail : ∃ N : ℕ, ∀ i≥N, lagrangePositiveDigit x i=1 ∨ lagrangePositiveDigit x i=2)
    (hswitch : ∀ N : ℕ, ∃ i≥N, lagrangePositiveDigit x i=1 ∧
      lagrangePositiveDigit x (i+1)=2)
    (hL : lagrangeL x=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop) :
    ENNReal.ofReal (17/6:ℝ)≤lagrangeL x ∧
    ENNReal.ofReal (Real.sqrt 8)<lagrangeL x := by
  have h := lagrange_switch_one_two_limsup hx htail hswitch
  rw [←hL] at h
  refine ⟨h,lt_of_lt_of_le ?_ h⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<17/6)).2
    lagrange_switch_bound_strict.2.2

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.lagrange_forward_fraction
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_forward_fraction
#check MathLibrary.ClassicalNumberTheory.lagrange_forward_tail_lower
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_forward_tail_lower
#check MathLibrary.ClassicalNumberTheory.lagrange_backward_tail_lower
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_backward_tail_lower
#check MathLibrary.ClassicalNumberTheory.lagrange_switch_one_two_tail_lower
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_switch_one_two_tail_lower
#check MathLibrary.ClassicalNumberTheory.lagrange_switch_bound_strict
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_switch_bound_strict
#check MathLibrary.ClassicalNumberTheory.lagrange_switch_one_two_limsup
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_switch_one_two_limsup
#check MathLibrary.ClassicalNumberTheory.lagrange_switch_one_two_L_lower
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_switch_one_two_L_lower
