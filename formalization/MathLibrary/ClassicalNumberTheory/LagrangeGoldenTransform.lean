import MathLibrary.ClassicalNumberTheory.LagrangeUnboundedDigits
import MathLibrary.ClassicalNumberTheory.HurwitzSharpApproximation
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Filter
open scoped ENNReal Topology goldenRatio

/-- The actual fractional linear transform in exercise 30.3.
Math Workspace anchor: h-3ee89c16185efffb -/
noncomputable def lagrangeGoldenTransform : ℝ := lagrangeFractionalMap 2 3 1 2 φ

/-- Its integer matrix is unimodular, with nonzero real denominator and
the stipulated value.
Math Workspace anchor: h-3ee89c16185efffb -/
theorem lagrange_golden_transform_matrix :
    (2:ℤ)*2-3*1=1 ∧ φ+2≠0 ∧
    lagrangeGoldenTransform=(2*φ+3)/(φ+2) := by
  refine ⟨by norm_num,by linarith [Real.goldenRatio_pos],?_⟩
  simp [lagrangeGoldenTransform,lagrangeFractionalMap]

/-- Irrationality and the first integer part of the transformed value.
Math Workspace anchor: h-3ee89c16185efffb -/
theorem lagrange_golden_transform_irrational_floor :
    Irrational lagrangeGoldenTransform ∧ ⌊lagrangeGoldenTransform⌋=(1:ℤ) := by
  have hd : 0<φ+2 := by linarith [Real.goldenRatio_pos]
  have hd' : 1<φ+2 := by linarith [Real.goldenRatio_pos]
  have he : lagrangeGoldenTransform=2-(φ+2)⁻¹ := by
    rw [lagrange_golden_transform_matrix.2.2]
    field_simp [hd.ne']
    ring
  have hi : Irrational (φ+2) := by
    simpa using Real.goldenRatio_irrational.add_intCast 2
  have hir : Irrational (2-(φ+2)⁻¹) := by
    simpa using hi.inv.intCast_sub 2
  rw [he]
  refine ⟨hir,Int.floor_eq_iff.mpr ?_⟩
  have hpos : 0<(φ+2)⁻¹ := inv_pos.mpr hd
  have hlt : (φ+2)⁻¹<1 := inv_lt_one_of_one_lt₀ hd'
  norm_num
  constructor <;> linarith

private theorem golden_transform_first_step :
    (Int.fract lagrangeGoldenTransform)⁻¹=1+1/(φ+1) := by
  have hd : 0<φ+2 := by linarith [Real.goldenRatio_pos]
  have he : 0<φ+1 := by linarith [Real.goldenRatio_pos]
  have hfrac : lagrangeGoldenTransform-1=(φ+1)/(φ+2) := by
    rw [lagrange_golden_transform_matrix.2.2]
    field_simp [hd.ne']
    ring
  rw [Int.fract,lagrange_golden_transform_irrational_floor.2,Int.cast_one,hfrac,inv_div]
  field_simp [he.ne']
  ring

private theorem golden_transform_q1_floor : ⌊(1+1/(φ+1):ℝ)⌋=(1:ℤ) := by
  have h : 0<1/(φ+1) := one_div_pos.mpr (by linarith [Real.goldenRatio_pos])
  have h' : 1/(φ+1)<1 := (div_lt_iff₀ (by linarith [Real.goldenRatio_pos] : 0<φ+1)).2
    (by linarith [Real.goldenRatio_pos])
  apply Int.floor_eq_iff.mpr
  simp only [Int.cast_one]
  constructor <;> linarith

private theorem golden_transform_second_step :
    (Int.fract (1+1/(φ+1)))⁻¹=φ+1 := by
  rw [Int.fract,golden_transform_q1_floor,Int.cast_one,add_sub_cancel_left,one_div,inv_inv]

private theorem golden_transform_q2_floor : ⌊(φ+1:ℝ)⌋=(2:ℤ) := by
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor <;> linarith [Real.one_lt_goldenRatio,Real.goldenRatio_lt_two]

private theorem golden_transform_third_step : (Int.fract (φ+1))⁻¹=φ := by
  have h : φ⁻¹=φ-1 := by
    rw [Real.inv_goldenRatio,←Real.one_sub_goldenRatio]
    ring
  rw [Int.fract,golden_transform_q2_floor]
  norm_num only [Int.cast_ofNat]
  have he : φ+1-2=φ⁻¹ := by linarith
  rw [he,inv_inv]

/-- The actual first four complete quotients, not just an asserted
sequence of partial quotients.
Math Workspace anchor: h-3ee89c16185efffb -/
theorem lagrange_golden_transform_prefix :
    cfCompleteQuotient lagrangeGoldenTransform 0=lagrangeGoldenTransform ∧
    cfCompleteQuotient lagrangeGoldenTransform 1=1+1/(φ+1) ∧
    cfCompleteQuotient lagrangeGoldenTransform 2=φ+1 ∧
    cfCompleteQuotient lagrangeGoldenTransform 3=φ := by
  refine ⟨rfl,golden_transform_first_step,?_,?_⟩
  · change (Int.fract (cfCompleteQuotient lagrangeGoldenTransform 1))⁻¹=_
    rw [show cfCompleteQuotient lagrangeGoldenTransform 1=1+1/(φ+1)
      from golden_transform_first_step,golden_transform_second_step]
  · change (Int.fract (cfCompleteQuotient lagrangeGoldenTransform 2))⁻¹=_
    have h2 : cfCompleteQuotient lagrangeGoldenTransform 2=φ+1 := by
      change (Int.fract (cfCompleteQuotient lagrangeGoldenTransform 1))⁻¹=_
      rw [show cfCompleteQuotient lagrangeGoldenTransform 1=1+1/(φ+1)
        from golden_transform_first_step,golden_transform_second_step]
    rw [h2,golden_transform_third_step]

/-- The full infinite actual suffix is the golden ratio's fixed quotient.
Math Workspace anchor: h-3ee89c16185efffb -/
theorem lagrange_golden_transform_tail (n : ℕ) :
    cfCompleteQuotient lagrangeGoldenTransform (3+n)=φ := by
  induction n with
  | zero => exact lagrange_golden_transform_prefix.2.2.2
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient lagrangeGoldenTransform (3+n)))⁻¹=φ
    rw [ih]
    exact goldenRatio_complete_quotient 1

/-- The exact digits [1;1,2,1,1,...] of the actual transformed number.
Math Workspace anchor: h-3ee89c16185efffb -/
theorem lagrange_golden_transform_digits :
    ⌊cfCompleteQuotient lagrangeGoldenTransform 0⌋=(1:ℤ) ∧
    ⌊cfCompleteQuotient lagrangeGoldenTransform 1⌋=(1:ℤ) ∧
    ⌊cfCompleteQuotient lagrangeGoldenTransform 2⌋=(2:ℤ) ∧
    ∀ n : ℕ, ⌊cfCompleteQuotient lagrangeGoldenTransform (3+n)⌋=(1:ℤ) := by
  obtain ⟨h0,h1,h2,_⟩ := lagrange_golden_transform_prefix
  refine ⟨by rw [h0]; exact lagrange_golden_transform_irrational_floor.2,
    by rw [h1]; exact golden_transform_q1_floor,
    by rw [h2]; exact golden_transform_q2_floor,?_⟩
  intro n
  rw [lagrange_golden_transform_tail]
  exact goldenRatio_partial_quotient 0

/-- The actual golden ratio double-tail sequence tends to sqrt(5),
reusing the independently checked limit of its actual denominator ratios.
Math Workspace anchor: h-3ee89c16185efffb -/
theorem lagrange_golden_double_tail_tendsto :
    Tendsto (lagrangeDoubleTail φ) atTop (𝓝 (Real.sqrt 5)) := by
  have he : φ+1/φ=Real.sqrt 5 := by
    rw [one_div,Real.inv_goldenRatio,←sub_eq_add_neg]
    exact Real.goldenRatio_sub_goldenConj
  have h := (tendsto_const_nhds (x:=φ)).add goldenRatio_ratio_tendsto
  rw [he] at h
  apply h.congr'
  filter_upwards [] with j
  change φ+lagrangeBackwardTail φ j=lagrangeDoubleTail φ j
  rw [lagrangeDoubleTail,goldenRatio_complete_quotient]

/-- Exercise 30.3: the previous textbook invariance and double-tail
identification theorems are explicit known premises. The golden value
is computed from the real double-tail limit, rather than assumed.
Math Workspace anchor: h-3ee89c16185efffb -/
theorem lagrange_golden_transform_L
    (hInv : ∀ (a b c d : ℤ), (a*d-b*c=1 ∨ a*d-b*c= -1) →
      ∀ t : ℝ, Irrational t →
        lagrangeL (lagrangeFractionalMap a b c d t)=lagrangeL t)
    (hL : lagrangeL φ=limsup (fun j => ENNReal.ofReal (lagrangeDoubleTail φ j)) atTop) :
    lagrangeL lagrangeGoldenTransform=lagrangeL φ ∧
    lagrangeL lagrangeGoldenTransform=ENNReal.ofReal (Real.sqrt 5) := by
  have hi : lagrangeL lagrangeGoldenTransform=lagrangeL φ :=
    hInv 2 3 1 2 (Or.inl lagrange_golden_transform_matrix.1) φ Real.goldenRatio_irrational
  have hgold := (ENNReal.tendsto_ofReal lagrange_golden_double_tail_tendsto).limsup_eq
  exact ⟨hi,hi.trans (hL.trans hgold)⟩

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.lagrangeGoldenTransform
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeGoldenTransform
#check MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_matrix
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_matrix
#check MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_irrational_floor
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_irrational_floor
#check MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_prefix
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_prefix
#check MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_tail
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_tail
#check MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_digits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_digits
#check MathLibrary.ClassicalNumberTheory.lagrange_golden_double_tail_tendsto
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_golden_double_tail_tendsto
#check MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_L
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_golden_transform_L
