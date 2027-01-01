import MathLibrary.ClassicalNumberTheory.LagrangePeriodOneThree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic

namespace MathLibrary.ClassicalNumberTheory
open Filter GenContFract
open scoped ENNReal BigOperators Topology

/-- The actual positive-index partial quotient a_(j+1) of the
regular continued fraction, regarded as a natural number.
Math Workspace anchor: h-697fe4cb02d1a583 -/
noncomputable def lagrangePositiveDigit (x : ℝ) (j : ℕ) : ℕ :=
  (⌊cfCompleteQuotient x (j+1)⌋:ℤ).toNat

/-- Positivity and exact correspondence to the actual integer part
of the complete quotient; no digit sequence is posited independently.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_positive_digit_exact {x : ℝ} (hx : Irrational x) (j : ℕ) :
    1≤lagrangePositiveDigit x j ∧
    (lagrangePositiveDigit x j:ℤ)=⌊cfCompleteQuotient x (j+1)⌋ := by
  have h : (1:ℤ)≤⌊cfCompleteQuotient x (j+1)⌋ :=
    Int.le_floor.mpr (by exact_mod_cast (cfCompleteQuotient_succ_gt_one hx j).le)
  have he : (lagrangePositiveDigit x j:ℤ)=⌊cfCompleteQuotient x (j+1)⌋ :=
    Int.toNat_of_nonneg (by omega)
  exact ⟨by omega,he⟩

private theorem lagrange_den_pos' {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0<(GenContFract.of x).dens n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos)
    (irrational_cf_fib_le_den hx n)

private theorem lagrange_backward_nonnegative {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0≤lagrangeBackwardTail x n :=
  div_nonneg zero_le_of_contsAux_b (lagrange_den_pos' hx n).le

/-- The actual backwards denominator ratio lies in [0,1] at every
index, including zero as in the textbook.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_backward_unit_interval {x : ℝ} (hx : Irrational x) (j : ℕ) :
    0≤lagrangeBackwardTail x j ∧ lagrangeBackwardTail x j≤1 := by
  refine ⟨lagrange_backward_nonnegative hx j,?_⟩
  cases j with
  | zero => simp [lagrangeBackwardTail,zeroth_contAux_eq_one_zero,zeroth_den_eq_one]
  | succ n =>
    rw [lagrange_backward_step hx n]
    have ha : (1:ℤ)≤⌊cfCompleteQuotient x (n+1)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast (cfCompleteQuotient_succ_gt_one hx n).le)
    have har : (1:ℝ)≤(⌊cfCompleteQuotient x (n+1)⌋:ℝ) := by exact_mod_cast ha
    have hb := lagrange_backward_nonnegative hx n
    have hpos : 0<(⌊cfCompleteQuotient x (n+1)⌋:ℝ)+lagrangeBackwardTail x n := by
      linarith
    apply (div_le_iff₀ hpos).mpr
    linarith

/-- The actual two-sided continued fraction tail sum.
Math Workspace anchor: h-697fe4cb02d1a583 -/
noncomputable def lagrangeDoubleTail (x : ℝ) (j : ℕ) : ℝ :=
  cfCompleteQuotient x (j+1)+lagrangeBackwardTail x j

/-- Sharp enough two-sided tail bounds: a_(j+1) ≤ alpha_(j+1)+beta_j
< a_(j+1)+2, for the actual quantities.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_double_tail_digit_bounds {x : ℝ} (hx : Irrational x) (j : ℕ) :
    (lagrangePositiveDigit x j:ℝ)≤lagrangeDoubleTail x j ∧
    lagrangeDoubleTail x j<(lagrangePositiveDigit x j:ℝ)+2 := by
  have hc := congrArg (fun z : ℤ => (z:ℝ)) (lagrange_positive_digit_exact hx j).2
  simp only [Int.cast_natCast] at hc
  have ha := Int.floor_le (cfCompleteQuotient x (j+1))
  have ha' := Int.lt_floor_add_one (cfCompleteQuotient x (j+1))
  obtain ⟨hb,hb'⟩ := lagrange_backward_unit_interval hx j
  unfold lagrangeDoubleTail
  constructor <;> linarith

/-- Unbounded digits stay unbounded after deleting *any* finite prefix.
The finite prefix is explicitly bounded by the sum of its digits.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_unbounded_digits_tail (x : ℝ)
    (h : ∀ M : ℕ, ∃ j : ℕ, M<lagrangePositiveDigit x j)
    (N M : ℕ) : ∃ j≥N, M<lagrangePositiveDigit x j := by
  let B := ∑ j ∈ Finset.range N, lagrangePositiveDigit x j
  obtain ⟨j,hj⟩ := h (M+B)
  refine ⟨j,?_,by omega⟩
  by_contra! hlt
  have hb : lagrangePositiveDigit x j≤B :=
    Finset.single_le_sum (f:=lagrangePositiveDigit x) (fun i _ => Nat.zero_le (lagrangePositiveDigit x i)) (Finset.mem_range.mpr hlt)
  omega

/-- The source's subsequence assertion with actual cofinal indices:
the indices and the selected digits both tend to infinity.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_unbounded_digits_subsequence (x : ℝ)
    (h : ∀ M : ℕ, ∃ j : ℕ, M<lagrangePositiveDigit x j) :
    ∃ j : ℕ→ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n => lagrangePositiveDigit x (j n)) atTop atTop := by
  choose j hj hlarge using (fun n : ℕ => lagrange_unbounded_digits_tail x h n n)
  exact ⟨j,tendsto_atTop_mono hj tendsto_id,
    tendsto_atTop_mono (fun n => (hlarge n).le) tendsto_id⟩

/-- Bounded actual digits imply a finite explicit upper bound M+2
for the true extended nonnegative limsup of the tail sum.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_bounded_digits_limsup {x : ℝ} (hx : Irrational x) (M : ℕ)
    (h : ∀ j, lagrangePositiveDigit x j≤M) :
    limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop ≤
      ENNReal.ofReal ((M:ℝ)+2) := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  exact Eventually.of_forall fun j => ENNReal.ofReal_le_ofReal (by
    have hm : (lagrangePositiveDigit x j:ℝ)≤(M:ℝ) := by exact_mod_cast h j
    linarith [(lagrange_double_tail_digit_bounds hx j).2])

/-- Unboundedness of the actual positive-index digits is exactly
infinite upper limit of the genuine double-tail expression.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_double_tail_infinite_iff {x : ℝ} (hx : Irrational x) :
    limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop=⊤ ↔
      ∀ M : ℕ, ∃ j : ℕ, M<lagrangePositiveDigit x j := by
  constructor
  · intro htop M
    by_contra! h
    have hb := lagrange_bounded_digits_limsup hx M h
    rw [htop] at hb
    exact (not_lt_of_ge hb) ENNReal.ofReal_lt_top
  · intro h
    by_contra hne
    obtain ⟨M,hM⟩ := ENNReal.exists_nat_gt hne
    have hfre : ∃ᶠ j : ℕ in atTop, (M:ℝ≥0∞)≤ENNReal.ofReal (lagrangeDoubleTail x j) := by
      apply frequently_atTop.mpr
      intro N
      obtain ⟨j,hj,hlarge⟩ := lagrange_unbounded_digits_tail x h N M
      refine ⟨j,hj,?_⟩
      rw [← ENNReal.ofReal_natCast M]
      apply ENNReal.ofReal_le_ofReal
      have hm : (M:ℝ)<(lagrangePositiveDigit x j:ℝ) := by exact_mod_cast hlarge
      exact hm.le.trans (lagrange_double_tail_digit_bounds hx j).1
    exact (not_le_of_gt hM) (le_limsup_of_frequently_le' hfre)

/-- The source exercise 29.3 for the genuine Lagrange constant.
The preceding textbook theorem L=limsup of two-sided tails is the
explicit known premise; unboundedness and both implications are
proved above from the actual continued-fraction objects.
Math Workspace anchor: h-697fe4cb02d1a583 -/
theorem lagrange_L_infinite_iff_unbounded_digits {x : ℝ} (hx : Irrational x)
    (hL : lagrangeL x=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail x j)) atTop) :
    lagrangeL x=⊤ ↔ ¬ BddAbove (Set.range (lagrangePositiveDigit x)) := by
  rw [hL,lagrange_double_tail_infinite_iff hx,not_bddAbove_iff]
  constructor
  · intro h M
    obtain ⟨j,hj⟩ := h M
    exact ⟨lagrangePositiveDigit x j,⟨j,rfl⟩,hj⟩
  · intro h M
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := h M
    exact ⟨j,hj⟩

end MathLibrary.ClassicalNumberTheory

#check @MathLibrary.ClassicalNumberTheory.lagrangePositiveDigit
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePositiveDigit
#check @MathLibrary.ClassicalNumberTheory.lagrange_positive_digit_exact
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_positive_digit_exact
#check @MathLibrary.ClassicalNumberTheory.lagrange_backward_unit_interval
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_backward_unit_interval
#check @MathLibrary.ClassicalNumberTheory.lagrangeDoubleTail
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeDoubleTail
#check @MathLibrary.ClassicalNumberTheory.lagrange_double_tail_digit_bounds
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_double_tail_digit_bounds
#check @MathLibrary.ClassicalNumberTheory.lagrange_unbounded_digits_tail
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_unbounded_digits_tail
#check @MathLibrary.ClassicalNumberTheory.lagrange_unbounded_digits_subsequence
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_unbounded_digits_subsequence
#check @MathLibrary.ClassicalNumberTheory.lagrange_bounded_digits_limsup
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_bounded_digits_limsup
#check @MathLibrary.ClassicalNumberTheory.lagrange_double_tail_infinite_iff
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_double_tail_infinite_iff
#check @MathLibrary.ClassicalNumberTheory.lagrange_L_infinite_iff_unbounded_digits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_L_infinite_iff_unbounded_digits
