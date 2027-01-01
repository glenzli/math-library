import MathLibrary.ClassicalNumberTheory.LagrangeShiftReciprocal
import MathLibrary.ClassicalNumberTheory.ContinuedFractionError
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open scoped ENNReal Topology

/-- The actual positive full quotient beginning the pure period 2,3.
Math Workspace anchor: h-b625a7319ec8d04f -/
noncomputable def lagrangePeriod23A : ℝ := (3+Real.sqrt 15)/3

/-- The other full quotient of the same pure period.
Math Workspace anchor: h-b625a7319ec8d04f -/
noncomputable def lagrangePeriod23B : ℝ := (3+Real.sqrt 15)/2

/-- The constant-two continued fraction full quotient.
Math Workspace anchor: h-b625a7319ec8d04f -/
noncomputable def lagrangePeriod22 : ℝ := 1+Real.sqrt 2

/-- Exact return equations and integer parts for the two alternating
full quotients, proving that the proposed values correspond to the digits.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period23_equations :
    2<lagrangePeriod23A ∧ lagrangePeriod23A<3 ∧
    3<lagrangePeriod23B ∧ lagrangePeriod23B<4 ∧
    lagrangePeriod23A-2=1/lagrangePeriod23B ∧
    lagrangePeriod23B-3=1/lagrangePeriod23A ∧
    ⌊lagrangePeriod23A⌋=(2:ℤ) ∧ ⌊lagrangePeriod23B⌋=(3:ℤ) := by
  have hslo : (3:ℝ)<Real.sqrt 15 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hshi : Real.sqrt 15<(4:ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤15)
  have ha : 2<lagrangePeriod23A := by unfold lagrangePeriod23A; linarith
  have ha' : lagrangePeriod23A<3 := by unfold lagrangePeriod23A; linarith
  have hb : 3<lagrangePeriod23B := by unfold lagrangePeriod23B; linarith
  have hb' : lagrangePeriod23B<4 := by unfold lagrangePeriod23B; linarith
  have hAp : 0<lagrangePeriod23A := by linarith
  have hBp : 0<lagrangePeriod23B := by linarith
  refine ⟨ha,ha',hb,hb',?_,?_,?_,?_⟩
  · apply (eq_div_iff hBp.ne').mpr
    unfold lagrangePeriod23A lagrangePeriod23B
    nlinarith only [hs]
  · apply (eq_div_iff hAp.ne').mpr
    unfold lagrangePeriod23A lagrangePeriod23B
    nlinarith only [hs]
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨ha.le,ha'⟩
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨hb.le,hb'⟩

/-- The original pure-period input is genuinely irrational.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period23_irrational : Irrational lagrangePeriod23A := by
  have h15 : ¬IsSquare (15:ℕ) := by
    rintro ⟨r,hr⟩
    by_cases h : r≤3
    · have hh := Nat.mul_le_mul h h
      nlinarith
    · have hr' : 4≤r := by omega
      have hh := Nat.mul_le_mul hr' hr'
      nlinarith
  have hs : Irrational (Real.sqrt ((15:ℕ):ℝ)) :=
    irrational_sqrt_natCast_iff.mpr h15
  have h := (hs.natCast_add 3).div_natCast (by decide : (3:ℕ)≠0)
  simpa [lagrangePeriod23A] using h

private theorem period23_step :
    (Int.fract lagrangePeriod23A)⁻¹=lagrangePeriod23B ∧
    (Int.fract lagrangePeriod23B)⁻¹=lagrangePeriod23A := by
  obtain ⟨_,_,_,_,ha,hb,hfa,hfb⟩ := lagrange_period23_equations
  constructor
  · rw [Int.fract,hfa]
    norm_num only [Int.cast_ofNat]
    rw [ha,one_div,inv_inv]
  · rw [Int.fract,hfb]
    norm_num only [Int.cast_ofNat]
    rw [hb,one_div,inv_inv]

/-- The actual complete quotients of input A have period 2,3.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period23_complete_quotients (n : ℕ) :
    cfCompleteQuotient lagrangePeriod23A n =
      if n%2=0 then lagrangePeriod23A else lagrangePeriod23B := by
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient lagrangePeriod23A n))⁻¹=_
    rw [ih]
    by_cases h : n%2=0
    · rw [if_pos h,if_neg (by omega : (n+1)%2≠0),period23_step.1]
    · rw [if_neg h,if_pos (by omega : (n+1)%2=0),period23_step.2]

/-- The actual integer digits of this continued fraction are 2,3,2,3,... .
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period23_digits (n : ℕ) :
    ⌊cfCompleteQuotient lagrangePeriod23A n⌋ =
      if n%2=0 then (2:ℤ) else 3 := by
  obtain ⟨_,_,_,_,_,_,ha,hb⟩ := lagrange_period23_equations
  rw [lagrange_period23_complete_quotients]
  by_cases h : n%2=0
  · simp [h,ha]
  · simp [h,hb]

/-- Exact fixed-point equation, integer part and irrationality for
the constant-two full quotient.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period22_equation :
    2<lagrangePeriod22 ∧ lagrangePeriod22<3 ∧
    lagrangePeriod22-2=1/lagrangePeriod22 ∧
    ⌊lagrangePeriod22⌋=(2:ℤ) ∧ Irrational lagrangePeriod22 := by
  have hslo : (1:ℝ)<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hshi : Real.sqrt 2<(2:ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h : 2<lagrangePeriod22 := by unfold lagrangePeriod22; linarith
  have h' : lagrangePeriod22<3 := by unfold lagrangePeriod22; linarith
  have hp : 0<lagrangePeriod22 := by linarith
  refine ⟨h,h',?_,?_,?_⟩
  · apply (eq_div_iff hp.ne').mpr
    unfold lagrangePeriod22
    nlinarith only [hs]
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨h.le,h'⟩
  · simpa [lagrangePeriod22] using irrational_sqrt_two.natCast_add 1

/-- The actual complete quotients of the constant-two input are all equal.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period22_complete_quotients (n : ℕ) :
    cfCompleteQuotient lagrangePeriod22 n=lagrangePeriod22 := by
  obtain ⟨_,_,hfixed,hfloor,_⟩ := lagrange_period22_equation
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient lagrangePeriod22 n))⁻¹=_
    rw [ih,Int.fract,hfloor]
    norm_num only [Int.cast_ofNat]
    rw [hfixed,one_div,inv_inv]

/-- Every actual integer digit of the constant-two continued fraction is 2.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period22_digits (n : ℕ) :
    ⌊cfCompleteQuotient lagrangePeriod22 n⌋=(2:ℤ) := by
  rw [lagrange_period22_complete_quotients,lagrange_period22_equation.2.2.2.1]

/-- Exact numerical specialization of the preceding two-period formula,
with the real square roots kept exact.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period23_22_formula_values :
    max (2:ℝ) 3*Real.sqrt (1+4/(2*3))=Real.sqrt 15 ∧
    max (2:ℝ) 2*Real.sqrt (1+4/(2*2))=Real.sqrt 8 := by
  constructor
  · rw [max_eq_right (by norm_num : (2:ℝ)≤3)]
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg 15)).mp
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤1+4/(2*3))
    have h' := Real.sq_sqrt (by norm_num : (0:ℝ)≤15)
    nlinarith only [h,h']
  · rw [max_self]
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg 8)).mp
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤1+4/(2*2))
    have h' := Real.sq_sqrt (by norm_num : (0:ℝ)≤8)
    nlinarith only [h,h']

/-- Exercise 29.4 for the actual L and c of the two true periodic
numbers, by applying the preceding two-period theorem as the source
explicitly does. Its general formula is a known premise here.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period23_22_constants
    (hPeriod : ∀ (y : ℝ) (u v : ℕ), Irrational y → 0<u → 0<v →
      (∀ n : ℕ, ⌊cfCompleteQuotient y n⌋=
        if n%2=0 then (u:ℤ) else (v:ℤ)) →
      lagrangeL y=ENNReal.ofReal (max (u:ℝ) (v:ℝ)*
        Real.sqrt (1+4/((u:ℝ)*(v:ℝ))))) :
    lagrangeL lagrangePeriod23A=ENNReal.ofReal (Real.sqrt 15) ∧
    lagrangeL lagrangePeriod22=ENNReal.ofReal (Real.sqrt 8) ∧
    lagrangeApproximationConstant lagrangePeriod23A=ENNReal.ofReal (1/Real.sqrt 15) ∧
    lagrangeApproximationConstant lagrangePeriod22=ENNReal.ofReal (1/Real.sqrt 8) ∧
    lagrangeApproximationConstant lagrangePeriod23A < lagrangeApproximationConstant lagrangePeriod22 := by
  have hd23 : ∀ n : ℕ, ⌊cfCompleteQuotient lagrangePeriod23A n⌋=
      if n%2=0 then ((2:ℕ):ℤ) else ((3:ℕ):ℤ) := by
    intro n
    simpa using lagrange_period23_digits n
  have hd22 : ∀ n : ℕ, ⌊cfCompleteQuotient lagrangePeriod22 n⌋=
      if n%2=0 then ((2:ℕ):ℤ) else ((2:ℕ):ℤ) := by
    intro n
    simpa using lagrange_period22_digits n
  have h23 := hPeriod lagrangePeriod23A 2 3 lagrange_period23_irrational
    (by decide) (by decide) hd23
  have h22 := hPeriod lagrangePeriod22 2 2 lagrange_period22_equation.2.2.2.2
    (by decide) (by decide) hd22
  have hL23 : lagrangeL lagrangePeriod23A=ENNReal.ofReal (Real.sqrt 15) := by
    have h : lagrangeL lagrangePeriod23A=
        ENNReal.ofReal (max (2:ℝ) 3*Real.sqrt (1+4/(2*3))) := by
      simpa only [Nat.cast_ofNat] using h23
    exact h.trans (congrArg ENNReal.ofReal lagrange_period23_22_formula_values.1)
  have hL22 : lagrangeL lagrangePeriod22=ENNReal.ofReal (Real.sqrt 8) := by
    have h : lagrangeL lagrangePeriod22=
        ENNReal.ofReal (max (2:ℝ) 2*Real.sqrt (1+4/(2*2))) := by
      simpa only [Nat.cast_ofNat] using h22
    exact h.trans (congrArg ENNReal.ofReal lagrange_period23_22_formula_values.2)
  have hs15 : 0<Real.sqrt 15 := by positivity
  have hs8 : 0<Real.sqrt 8 := by positivity
  have hc23 := congrArg Inv.inv hL23
  have hc22 := congrArg Inv.inv hL22
  change (lagrangeApproximationConstant lagrangePeriod23A)⁻¹⁻¹=
    (ENNReal.ofReal (Real.sqrt 15))⁻¹ at hc23
  change (lagrangeApproximationConstant lagrangePeriod22)⁻¹⁻¹=
    (ENNReal.ofReal (Real.sqrt 8))⁻¹ at hc22
  rw [inv_inv,← ENNReal.ofReal_inv_of_pos hs15,← one_div] at hc23
  rw [inv_inv,← ENNReal.ofReal_inv_of_pos hs8,← one_div] at hc22
  refine ⟨hL23,hL22,hc23,hc22,?_⟩
  rw [hc23,hc22]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  exact one_div_lt_one_div_of_lt hs8 (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-- The comparison is about the limiting scale: even in these two
examples the constant-two input has a strictly smaller *actual*
error at the individual denominator q=2, opposite to the liminf
comparison. This explicitly checks the source's final qualification.
Math Workspace anchor: h-b625a7319ec8d04f -/
theorem lagrange_period23_not_each_denominator :
    2*lagrangeNearestIntegerDistance (2*lagrangePeriod22) <
      2*lagrangeNearestIntegerDistance (2*lagrangePeriod23A) := by
  have h15lo : (15/4:ℝ)<Real.sqrt 15 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h15hi : Real.sqrt 15<(9/2:ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h2lo : (5/4:ℝ)<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2hi : Real.sqrt 2<(3/2:ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have ha0 : 9/2<2*lagrangePeriod23A := by unfold lagrangePeriod23A; linarith
  have ha1 : 2*lagrangePeriod23A<5 := by unfold lagrangePeriod23A; linarith
  have hb0 : 9/2<2*lagrangePeriod22 := by unfold lagrangePeriod22; linarith
  have hb1 : 2*lagrangePeriod22<5 := by unfold lagrangePeriod22; linarith
  have hsq : (Real.sqrt 15/3)^2 < (Real.sqrt 2)^2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt := (sq_lt_sq₀ (by positivity : 0≤Real.sqrt 15/3) (Real.sqrt_nonneg 2)).mp hsq
  have hab : lagrangePeriod23A<lagrangePeriod22 := by
    unfold lagrangePeriod23A lagrangePeriod22
    linarith
  have hra : round (2*lagrangePeriod23A)=(5:ℤ) := by
    apply round_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  have hrb : round (2*lagrangePeriod22)=(5:ℤ) := by
    apply round_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  simp only [lagrangeNearestIntegerDistance,hra,hrb,Int.cast_ofNat,
    abs_of_neg (sub_neg.mpr ha1),abs_of_neg (sub_neg.mpr hb1)]
  linarith

end MathLibrary.ClassicalNumberTheory

#check @MathLibrary.ClassicalNumberTheory.lagrangePeriod23A
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod23A
#check @MathLibrary.ClassicalNumberTheory.lagrangePeriod23B
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod23B
#check @MathLibrary.ClassicalNumberTheory.lagrangePeriod22
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod22
#check @MathLibrary.ClassicalNumberTheory.lagrange_period23_equations
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period23_equations
#check @MathLibrary.ClassicalNumberTheory.lagrange_period23_irrational
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period23_irrational
#check @MathLibrary.ClassicalNumberTheory.lagrange_period23_complete_quotients
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period23_complete_quotients
#check @MathLibrary.ClassicalNumberTheory.lagrange_period23_digits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period23_digits
#check @MathLibrary.ClassicalNumberTheory.lagrange_period22_equation
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period22_equation
#check @MathLibrary.ClassicalNumberTheory.lagrange_period22_complete_quotients
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period22_complete_quotients
#check @MathLibrary.ClassicalNumberTheory.lagrange_period22_digits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period22_digits
#check @MathLibrary.ClassicalNumberTheory.lagrange_period23_22_formula_values
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period23_22_formula_values
#check @MathLibrary.ClassicalNumberTheory.lagrange_period23_22_constants
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period23_22_constants
#check @MathLibrary.ClassicalNumberTheory.lagrange_period23_not_each_denominator
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period23_not_each_denominator
