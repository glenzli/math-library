import MathLibrary.ClassicalNumberTheory.SerretNegationExamples
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- Two genuine regular continued fractions share a complete quotient.
For irrational inputs this gives a common infinite digit tail by the
previously verified stream correspondence.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
def serretTailEquivalent (x y : ℝ) : Prop :=
  ∃ m n : ℕ, cfCompleteQuotient x m=cfCompleteQuotient y n

/-- Align the actual two copies of the middle complete-quotient sequence.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_tail_trans {x y z : ℝ}
    (hxy : serretTailEquivalent x y) (hyz : serretTailEquivalent y z) :
    serretTailEquivalent x z := by
  obtain ⟨a,b,hab⟩ := hxy
  obtain ⟨c,d,hcd⟩ := hyz
  refine ⟨a+c,d+b,?_⟩
  calc
    cfCompleteQuotient x (a+c) = cfCompleteQuotient y (b+c) :=
      serret_shared_complete_tail hab c
    _ = cfCompleteQuotient y (c+b) := by rw [Nat.add_comm b c]
    _ = cfCompleteQuotient z (d+b) := serret_shared_complete_tail hcd b

/-- The relation is symmetric by reversing the two actual prefixes.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_tail_symm {x y : ℝ} (h : serretTailEquivalent x y) :
    serretTailEquivalent y x := by
  obtain ⟨m,n,h⟩ := h
  exact ⟨n,m,h.symm⟩

/-- Adding an integer leaves the first noninitial complete quotient equal.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_tail_add_int (x : ℝ) (a : ℤ) :
    serretTailEquivalent x (x+(a:ℝ)) := by
  refine ⟨1,1,?_⟩
  change (Int.fract x)⁻¹=(Int.fract (x+(a:ℝ)))⁻¹
  rw [Int.fract_add_intCast]

private theorem serret_inv_first {x : ℝ} (h : 1<x) :
    cfCompleteQuotient x⁻¹ 1=x := by
  have hf : ⌊x⁻¹⌋=0 :=
    Int.floor_eq_zero_iff.mpr ⟨(inv_pos.mpr (zero_lt_one.trans h)).le,
      inv_lt_one_of_one_lt₀ h⟩
  change (Int.fract x⁻¹)⁻¹=x
  rw [Int.fract,hf,Int.cast_zero,sub_zero,inv_inv]

/-- For a positive irrational, reciprocal merely removes or inserts the
initial zero; the actual quotient equality witnesses both cases.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_tail_inv_positive {x : ℝ} (hx : Irrational x) (hpos : 0<x) :
    serretTailEquivalent x x⁻¹ := by
  by_cases h : 1<x
  · exact ⟨0,1,(serret_inv_first h).symm⟩
  · have hx1 : x≠1 := by simpa using hx.ne_int 1
    have hlt : x<1 := lt_of_le_of_ne (le_of_not_gt h) hx1
    have hinv : 1<x⁻¹ := by
      rw [←one_div]
      exact (lt_div_iff₀ hpos).mpr (by simpa using hlt)
    refine ⟨1,0,?_⟩
    have he := serret_inv_first hinv
    simpa only [inv_inv] using he

/-- Negation preserves an actual common quotient. The two cases are
exactly those in the textbook: first positive digit at least 2 or 1.
Neither direction of the general Serret theorem is assumed.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_tail_neg {x : ℝ} (hx : Irrational x) :
    serretTailEquivalent x (-x) := by
  let u := cfCompleteQuotient x 1
  let w := (u-1)⁻¹
  have hu : 1<u := cfCompleteQuotient_succ_gt_one hx 0
  have hu0 : 0<u := zero_lt_one.trans hu
  have huinv : u⁻¹=Int.fract x := by
    change ((Int.fract x)⁻¹)⁻¹=Int.fract x
    rw [inv_inv]
  have hfr : Int.fract x≠0 := (hx.sub_intCast ⌊x⌋).ne_zero
  have h1 : cfCompleteQuotient (-x) 1=1+w := by
    change (Int.fract (-x))⁻¹=1+(u-1)⁻¹
    rw [Int.fract_neg hfr,←huinv]
    apply inv_eq_of_mul_eq_one_right
    have hu1 : u-1≠0 := sub_ne_zero.mpr (ne_of_gt hu)
    field_simp [hu0.ne',hu1]
    ring
  have h2 : cfCompleteQuotient (-x) 2=(Int.fract w)⁻¹ := by
    change (Int.fract (cfCompleteQuotient (-x) 1))⁻¹=(Int.fract w)⁻¹
    rw [h1,add_comm 1 w,Int.fract_add_one]
  by_cases hu2 : 2<u
  · have hw0 : 0<w := inv_pos.mpr (sub_pos.mpr hu)
    have hw1 : w<1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hf : ⌊w⌋=0 := Int.floor_eq_zero_iff.mpr ⟨hw0.le,hw1⟩
    have he : cfCompleteQuotient (-x) 2=u-1 := by
      rw [h2,Int.fract,hf,Int.cast_zero,sub_zero]
      change ((u-1)⁻¹)⁻¹=u-1
      rw [inv_inv]
    refine ⟨2,3,?_⟩
    change (Int.fract u)⁻¹=(Int.fract (cfCompleteQuotient (-x) 2))⁻¹
    rw [he,Int.fract_sub_one]
  · have hne : u≠2 := by simpa using (cfCompleteQuotient_irrational hx 1).ne_int 2
    have hlt : u<2 := lt_of_le_of_ne (le_of_not_gt hu2) hne
    have hf : ⌊u⌋=1 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      exact ⟨hu.le,hlt⟩
    have he : cfCompleteQuotient x 2=w := by
      change (Int.fract u)⁻¹=(u-1)⁻¹
      rw [Int.fract,hf,Int.cast_one]
    refine ⟨3,2,?_⟩
    change (Int.fract (cfCompleteQuotient x 2))⁻¹=cfCompleteQuotient (-x) 2
    rw [he,h2]

/-- Reciprocal also preserves tails for negative irrationals, using
sign change, positive reciprocal, then sign change again.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_tail_inv {x : ℝ} (hx : Irrational x) :
    serretTailEquivalent x x⁻¹ := by
  by_cases hp : 0<x
  · exact serret_tail_inv_positive hx hp
  · have hn : x<0 := lt_of_le_of_ne (le_of_not_gt hp) hx.ne_zero
    have ha := serret_tail_neg hx
    have hb := serret_tail_inv_positive hx.neg (neg_pos.mpr hn)
    have hc := serret_tail_neg hx.neg.inv
    simpa only [inv_neg,neg_neg] using serret_tail_trans (serret_tail_trans ha hb) hc

/-- A complete-quotient witness gives the actual infinite regular
continued fraction streams with their genuine finite prefixes removed.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_tail_native {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (h : serretTailEquivalent x y) :
    ∃ m n : ℕ, ∀ k : ℕ, (GenContFract.of x).s.get? (m+k) =
      (GenContFract.of y).s.get? (n+k) := by
  obtain ⟨m,n,h⟩ := h
  exact ⟨m,n,serret_native_shared_tail hx hy h⟩

/-- The exercise's matrix is exactly the product of the elementary
integer translation, reciprocal, negation, translation matrices.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_sqrt_three_matrix :
    (!![1,2;0,1] : Matrix (Fin 2) (Fin 2) ℤ) *
    !![-1,0;0,1] * !![0,1;1,0] * !![1,1;0,1] =
      !![2,1;1,1] ∧ (!![2,1;1,1] : Matrix (Fin 2) (Fin 2) ℤ).det=1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  · norm_num [Matrix.det_fin_two_of]

/-- The given real numbers are irrational and tail-equivalent by exactly
the four elementary operations in the paired solution, without directly
expanding either infinite continued fraction.
Math Workspace anchor: h-89ca5c6bf74bd04d -/
theorem serret_sqrt_three_example :
    let x := Real.sqrt 3
    let y := (2*x+1)/(x+1)
    Irrational x ∧ Irrational y ∧ y=2-(x+1)⁻¹ ∧
      serretTailEquivalent x y ∧
      (∃ m n : ℕ, ∀ k : ℕ, (GenContFract.of x).s.get? (m+k) =
        (GenContFract.of y).s.get? (n+k)) := by
  dsimp only
  let x := Real.sqrt 3
  let y := (2*x+1)/(x+1)
  have hn : ¬IsSquare (3:ℕ) := by
    rintro ⟨k,hk⟩
    by_cases hk1 : k≤1
    · interval_cases k <;> norm_num at hk
    · have h2 : 2≤k := by omega
      have h4 : 2*2≤k*k := Nat.mul_le_mul h2 h2
      omega
  have hx : Irrational x := irrational_sqrt_natCast_iff.mpr hn
  have hxp : 0<x := Real.sqrt_pos.2 (by norm_num)
  have hd : x+1≠0 := by linarith
  have hform : y=2-(x+1)⁻¹ := by
    dsimp [y]
    field_simp [hd]
    ring
  have hxy : y= -(x+1)⁻¹+2 := by rw [hform]; ring
  have hxa : Irrational (x+1) := by simpa using hx.add_intCast 1
  have hy : Irrational y := by
    rw [hxy]
    simpa using hxa.inv.neg.add_intCast 2
  have ha : serretTailEquivalent x (x+1) := by
    simpa using serret_tail_add_int x 1
  have hb := serret_tail_inv hxa
  have hc := serret_tail_neg hxa.inv
  have he : serretTailEquivalent (-(x+1)⁻¹) (-(x+1)⁻¹+2) := by
    simpa using serret_tail_add_int (-(x+1)⁻¹) 2
  have htail : serretTailEquivalent x y := by
    rw [hxy]
    exact serret_tail_trans (serret_tail_trans (serret_tail_trans ha hb) hc) he
  exact ⟨hx,hy,hform,htail,serret_tail_native hx hy htail⟩

#check serretTailEquivalent
#print axioms serretTailEquivalent
#check serret_tail_trans
#print axioms serret_tail_trans
#check serret_tail_symm
#print axioms serret_tail_symm
#check serret_tail_add_int
#print axioms serret_tail_add_int
#check serret_tail_inv_positive
#print axioms serret_tail_inv_positive
#check serret_tail_neg
#print axioms serret_tail_neg
#check serret_tail_inv
#print axioms serret_tail_inv
#check serret_tail_native
#print axioms serret_tail_native
#check serret_sqrt_three_matrix
#print axioms serret_sqrt_three_matrix
#check serret_sqrt_three_example
#print axioms serret_sqrt_three_example

end MathLibrary.ClassicalNumberTheory
