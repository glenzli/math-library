import MathLibrary.ClassicalNumberTheory.LagrangeFirstGapSwitch
import MathLibrary.ClassicalNumberTheory.LagrangeLargeDigits
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Filter
open scoped ENNReal Topology

/-- For a tail made of 1 and 2, if both digits recur arbitrarily far
out, then arbitrarily far (1,2) switches exist. No periodicity assumed.
Math Workspace anchor: h-0dbe06edbab7c352 -/
theorem lagrange_cofinal_one_two_switches (a : ℕ→ℕ)
    (htail : ∃ N : ℕ, ∀ j≥N, a j=1 ∨ a j=2)
    (h1 : ∀ N : ℕ, ∃ j≥N, a j≠1)
    (h2 : ∀ N : ℕ, ∃ j≥N, a j≠2) :
    ∀ N : ℕ, ∃ i≥N, a i=1 ∧ a (i+1)=2 := by
  obtain ⟨N,hN⟩ := htail
  intro B
  by_contra! hnone
  obtain ⟨i,hi,hne2⟩ := h2 (max N B)
  have hiN : N ≤ i := le_trans (le_max_left N B) hi
  have hiB : B ≤ i := le_trans (le_max_right N B) hi
  have hi1 : a i=1 := (hN i hiN).resolve_right hne2
  have hevery : ∀ k : ℕ, a (i+k)=1 := by
    intro k
    induction k with
    | zero => simpa only [Nat.add_zero] using hi1
    | succ k hk =>
      have hBk : B ≤ i+k := by omega
      have hNk : N ≤ i+(k+1) := by omega
      have hc := hnone (i+k) hBk hk
      have hs := hN (i+(k+1)) hNk
      change a (i+(k+1))≠2 at hc
      exact hs.resolve_right hc
  obtain ⟨j,hj,hne1⟩ := h1 i
  exact hne1 (by simpa only [Nat.add_sub_of_le hj] using hevery (j-i))

/-- A genuine L below 17/6 forces an eventually constant tail of
ones or twos, using the actual recurring-digit and switch lower bounds.
Math Workspace anchor: h-0dbe06edbab7c352 -/
theorem lagrange_low_L_eventually_constant {x : ℝ} (hx : Irrational x)
    (hL : lagrangeL x=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop)
    (hl : lagrangeL x<ENNReal.ofReal (17/6:ℝ)) :
    (∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=1) ∨
    (∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=2) := by
  have hsmall : ∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j<3 := by
    by_contra! h
    have hb := (lagrange_frequent_large_digits_bounds hx (by decide : 0<3) h hL).1
    have h3 : ENNReal.ofReal 3≤lagrangeL x := by
      simpa only [Nat.cast_ofNat] using hb
    exact (not_le_of_gt hl) ((ENNReal.ofReal_le_ofReal (by norm_num : (17/6:ℝ)≤3)).trans h3)
  obtain ⟨N,hN⟩ := hsmall
  have htail : ∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=1 ∨ lagrangePositiveDigit x j=2 := by
    refine ⟨N,?_⟩
    intro j hj
    have h1 := (lagrange_positive_digit_exact hx j).1
    have h2 := hN j hj
    omega
  by_cases h1 : ∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=1
  · exact Or.inl h1
  by_cases h2 : ∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=2
  · exact Or.inr h2
  push Not at h1 h2
  have hs := lagrange_cofinal_one_two_switches (lagrangePositiveDigit x) htail h1 h2
  exact False.elim ((not_le_of_gt hl) (lagrange_switch_one_two_L_lower hx htail hs hL).1)

/-- Exact reciprocal comparison for the true extended nonnegative c and L.
Math Workspace anchor: h-0dbe06edbab7c352 -/
theorem lagrange_cutoff_reciprocal (x : ℝ) :
    (ENNReal.ofReal (6/17:ℝ)<lagrangeApproximationConstant x ↔
      lagrangeL x<ENNReal.ofReal (17/6:ℝ)) ∧
    (ENNReal.ofReal (6/17:ℝ)≤lagrangeApproximationConstant x ↔
      lagrangeL x≤ENNReal.ofReal (17/6:ℝ)) := by
  have he : (ENNReal.ofReal (6/17:ℝ))⁻¹=ENNReal.ofReal (17/6:ℝ) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<6/17)]
    norm_num
  unfold lagrangeL
  rw [←he]
  exact ⟨ENNReal.inv_lt_inv.symm,ENNReal.inv_le_inv.symm⟩

private theorem cutoff_c_of_L (x r : ℝ) (hr : 0<r)
    (hL : lagrangeL x=ENNReal.ofReal r) :
    lagrangeApproximationConstant x=ENNReal.ofReal (1/r) := by
  have h := congrArg (fun z : ℝ≥0∞ => z⁻¹) hL
  change (lagrangeL x)⁻¹=(ENNReal.ofReal r)⁻¹ at h
  unfold lagrangeL at h
  rwa [inv_inv,←ENNReal.ofReal_inv_of_pos hr,←one_div] at h

/-- The exact two possible constants from exercise 30.4. The prior
textbook formula for eventually constant positive-index tails, and
the identification of L with the genuine double-tail limsup, are
explicit known premises; classification from the given cutoff is proved.
Math Workspace anchor: h-0dbe06edbab7c352 -/
theorem lagrange_strict_c_cutoff {x : ℝ} (hx : Irrational x)
    (hL : lagrangeL x=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop)
    (h1 : (∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=1) →
      lagrangeL x=ENNReal.ofReal (Real.sqrt 5))
    (h2 : (∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=2) →
      lagrangeL x=ENNReal.ofReal (Real.sqrt 8))
    (hc : ENNReal.ofReal (6/17:ℝ)<lagrangeApproximationConstant x) :
    lagrangeApproximationConstant x=ENNReal.ofReal (1/Real.sqrt 5) ∨
    lagrangeApproximationConstant x=ENNReal.ofReal (1/Real.sqrt 8) := by
  have hl := (lagrange_cutoff_reciprocal x).1.mp hc
  rcases lagrange_low_L_eventually_constant hx hL hl with h | h
  · exact Or.inl (cutoff_c_of_L x (Real.sqrt 5) (by positivity) (h1 h))
  · exact Or.inr (cutoff_c_of_L x (Real.sqrt 8) (by positivity) (h2 h))

/-- Non-strict hypothesis leaves the equality case at the boundary
unexcluded. This is not an existence result for a spectrum point.
Math Workspace anchor: h-0dbe06edbab7c352 -/
theorem lagrange_nonstrict_c_cutoff_boundary {x : ℝ} (hx : Irrational x)
    (hL : lagrangeL x=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop)
    (h1 : (∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=1) →
      lagrangeL x=ENNReal.ofReal (Real.sqrt 5))
    (h2 : (∃ N : ℕ, ∀ j≥N, lagrangePositiveDigit x j=2) →
      lagrangeL x=ENNReal.ofReal (Real.sqrt 8))
    (hc : ENNReal.ofReal (6/17:ℝ)≤lagrangeApproximationConstant x) :
    lagrangeApproximationConstant x=ENNReal.ofReal (1/Real.sqrt 5) ∨
    lagrangeApproximationConstant x=ENNReal.ofReal (1/Real.sqrt 8) ∨
    (lagrangeL x=ENNReal.ofReal (17/6:ℝ) ∧
     lagrangeApproximationConstant x=ENNReal.ofReal (6/17:ℝ)) := by
  rcases lt_or_eq_of_le hc with hs | he
  · rcases lagrange_strict_c_cutoff hx hL h1 h2 hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hInv := congrArg (fun z : ℝ≥0∞ => z⁻¹) he
    have hb : (ENNReal.ofReal (6/17:ℝ))⁻¹=ENNReal.ofReal (17/6:ℝ) := by
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<6/17)]
      norm_num
    change (ENNReal.ofReal (6/17:ℝ))⁻¹=(lagrangeApproximationConstant x)⁻¹ at hInv
    rw [hb] at hInv
    exact Or.inr (Or.inr ⟨hInv.symm,he.symm⟩)

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.lagrange_cofinal_one_two_switches
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_cofinal_one_two_switches
#check MathLibrary.ClassicalNumberTheory.lagrange_low_L_eventually_constant
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_low_L_eventually_constant
#check MathLibrary.ClassicalNumberTheory.lagrange_cutoff_reciprocal
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_cutoff_reciprocal
#check MathLibrary.ClassicalNumberTheory.lagrange_strict_c_cutoff
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_strict_c_cutoff
#check MathLibrary.ClassicalNumberTheory.lagrange_nonstrict_c_cutoff_boundary
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_nonstrict_c_cutoff_boundary
