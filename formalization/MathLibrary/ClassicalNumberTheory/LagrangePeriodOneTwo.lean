import MathLibrary.ClassicalNumberTheory.LagrangeFirstGapSwitch
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Filter
open scoped ENNReal Topology

/-- The actual positive full quotient beginning the pure period 1,2.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
noncomputable def lagrangePeriod12A : ℝ := (1+Real.sqrt 3)/2

/-- The other full quotient of the same pure period.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
noncomputable def lagrangePeriod12B : ℝ := 1+Real.sqrt 3

/-- Exact return equations and integer parts for the two alternating
full quotients, proving that the proposed values correspond to the digits.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_equations :
    1<lagrangePeriod12A ∧ lagrangePeriod12A<2 ∧
    2<lagrangePeriod12B ∧ lagrangePeriod12B<3 ∧
    lagrangePeriod12A-1=1/lagrangePeriod12B ∧
    lagrangePeriod12B-2=1/lagrangePeriod12A ∧
    ⌊lagrangePeriod12A⌋=(1:ℤ) ∧ ⌊lagrangePeriod12B⌋=(2:ℤ) := by
  have hslo : (1:ℝ)<Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hshi : Real.sqrt 3<(2:ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have ha : 1<lagrangePeriod12A := by unfold lagrangePeriod12A; linarith
  have ha' : lagrangePeriod12A<2 := by unfold lagrangePeriod12A; linarith
  have hb : 2<lagrangePeriod12B := by unfold lagrangePeriod12B; linarith
  have hb' : lagrangePeriod12B<3 := by unfold lagrangePeriod12B; linarith
  have hAp : 0<lagrangePeriod12A := by linarith
  have hBp : 0<lagrangePeriod12B := by linarith
  refine ⟨ha,ha',hb,hb',?_,?_,?_,?_⟩
  · apply (eq_div_iff hBp.ne').mpr
    unfold lagrangePeriod12A lagrangePeriod12B
    nlinarith only [hs]
  · apply (eq_div_iff hAp.ne').mpr
    unfold lagrangePeriod12A lagrangePeriod12B
    nlinarith only [hs]
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨ha.le,ha'⟩
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨hb.le,hb'⟩

/-- The original pure-period input is genuinely irrational.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_irrational : Irrational lagrangePeriod12A := by
  have hs : Irrational (Real.sqrt ((3:ℕ):ℝ)) :=
    (by decide : Nat.Prime 3).irrational_sqrt
  have h := (hs.natCast_add 1).div_natCast (by decide : (2:ℕ)≠0)
  simpa [lagrangePeriod12A] using h

private theorem period12_step :
    (Int.fract lagrangePeriod12A)⁻¹=lagrangePeriod12B ∧
    (Int.fract lagrangePeriod12B)⁻¹=lagrangePeriod12A := by
  obtain ⟨_,_,_,_,ha,hb,hfa,hfb⟩ := lagrange_period12_equations
  constructor
  · rw [Int.fract,hfa]
    norm_num only [Int.cast_one]
    rw [ha,one_div,inv_inv]
  · rw [Int.fract,hfb]
    norm_num only [Int.cast_ofNat]
    rw [hb,one_div,inv_inv]

/-- The actual complete quotients of input A have period 1,2.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_complete_quotients (n : ℕ) :
    cfCompleteQuotient lagrangePeriod12A n =
      if n%2=0 then lagrangePeriod12A else lagrangePeriod12B := by
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient lagrangePeriod12A n))⁻¹=_
    rw [ih]
    by_cases h : n%2=0
    · rw [if_pos h,if_neg (by omega : (n+1)%2≠0),period12_step.1]
    · rw [if_neg h,if_pos (by omega : (n+1)%2=0),period12_step.2]

/-- The actual integer digits of this continued fraction are 1,2,1,2,... .
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_digits (n : ℕ) :
    ⌊cfCompleteQuotient lagrangePeriod12A n⌋ =
      if n%2=0 then (1:ℤ) else 2 := by
  obtain ⟨_,_,_,_,_,_,ha,hb⟩ := lagrange_period12_equations
  rw [lagrange_period12_complete_quotients]
  by_cases h : n%2=0
  · simp [h,ha]
  · simp [h,hb]

/-- The actual positive-index partial quotients have only digits 1,2,
and the switches from 1 to 2 occur arbitrarily far out.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_actual_switches :
    (∀ i : ℕ, lagrangePositiveDigit lagrangePeriod12A i=1 ∨
      lagrangePositiveDigit lagrangePeriod12A i=2) ∧
    ∀ N : ℕ, ∃ i≥N, lagrangePositiveDigit lagrangePeriod12A i=1 ∧
      lagrangePositiveDigit lagrangePeriod12A (i+1)=2 := by
  have hd : ∀ i : ℕ, lagrangePositiveDigit lagrangePeriod12A i =
      if (i+1)%2=0 then 1 else 2 := by
    intro i
    unfold lagrangePositiveDigit
    rw [lagrange_period12_digits]
    split <;> rfl
  constructor
  · intro i
    rw [hd]
    split <;> simp
  · intro N
    refine ⟨2*N+1,by omega,?_⟩
    constructor
    · rw [hd,if_pos (by omega : (2*N+1+1)%2=0)]
    · rw [hd,if_neg (by omega : (2*N+1+1+1)%2≠0)]

/-- Exact evaluation of the textbook two-period formula for digits 1,2.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_formula_value :
    max (1:ℝ) 2*Real.sqrt (1+4/(1*2))=Real.sqrt 12 ∧
    Real.sqrt 12=2*Real.sqrt 3 := by
  constructor
  · rw [max_eq_right (by norm_num : (1:ℝ)≤2)]
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg 12)).mp
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤1+4/(1*2))
    have h' := Real.sq_sqrt (by norm_num : (0:ℝ)≤12)
    nlinarith only [h,h']
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg 12) (by positivity)).mp
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤12)
    have h' := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    nlinarith only [h,h']

/-- The exact strict comparison with the switch lower bound. The real
number 3 lies between sqrt(8) and 2 sqrt(3), but this statement does
not assert that 3 is a Lagrange spectrum point.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_order :
    Real.sqrt 8 < (17/6:ℝ) ∧ (17/6:ℝ)<2*Real.sqrt 3 ∧
    Real.sqrt 8 < 3 ∧ (3:ℝ)<2*Real.sqrt 3 := by
  have hs : (17/12:ℝ)<Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have ht : (3/2:ℝ)<Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  exact ⟨lagrange_switch_bound_strict.2.2,by linarith,
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num),by linarith⟩

/-- Exercise 30.5 applies to any actual eventually periodic tail 1,2,
not just a pure representative. The previous general two-period formula,
including finite-prefix independence, is an explicit known premise.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_tail_constants {x : ℝ} (hx : Irrational x)
    (htail : ∃ N : ℕ, ∀ n : ℕ, ⌊cfCompleteQuotient x (N+n)⌋=
      if n%2=0 then (1:ℤ) else 2)
    (hPeriod : ∀ (y : ℝ) (u v : ℕ), Irrational y → 0<u → 0<v →
      (∃ N : ℕ, ∀ n : ℕ, ⌊cfCompleteQuotient y (N+n)⌋=
        if n%2=0 then (u:ℤ) else (v:ℤ)) →
      lagrangeL y=ENNReal.ofReal (max (u:ℝ) (v:ℝ)*
        Real.sqrt (1+4/((u:ℝ)*(v:ℝ))))) :
    lagrangeL x=ENNReal.ofReal (Real.sqrt 12) ∧
    lagrangeL x=ENNReal.ofReal (2*Real.sqrt 3) ∧
    lagrangeApproximationConstant x=ENNReal.ofReal (1/(2*Real.sqrt 3)) ∧
    ENNReal.ofReal (17/6:ℝ)<lagrangeL x := by
  obtain ⟨N,hN⟩ := htail
  have hd : ∃ N : ℕ, ∀ n : ℕ, ⌊cfCompleteQuotient x (N+n)⌋=
      if n%2=0 then ((1:ℕ):ℤ) else ((2:ℕ):ℤ) := by
    refine ⟨N,fun n => ?_⟩
    simpa using hN n
  have h := hPeriod x 1 2 hx (by decide) (by decide) hd
  have hf : lagrangeL x=
      ENNReal.ofReal (max (1:ℝ) 2*Real.sqrt (1+4/(1*2))) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using h
  have hL12 := hf.trans (congrArg ENNReal.ofReal lagrange_period12_formula_value.1)
  have hL3 := hL12.trans (congrArg ENNReal.ofReal lagrange_period12_formula_value.2)
  have hp : 0<2*Real.sqrt 3 := by positivity
  have hc := congrArg Inv.inv hL3
  change (lagrangeApproximationConstant x)⁻¹⁻¹ =
    (ENNReal.ofReal (2*Real.sqrt 3))⁻¹ at hc
  rw [inv_inv,←ENNReal.ofReal_inv_of_pos hp,←one_div] at hc
  refine ⟨hL12,hL3,hc,?_⟩
  rw [hL3]
  exact (ENNReal.ofReal_lt_ofReal_iff hp).2 lagrange_period12_order.2.1

/-- The actual irrational pure-period representative meets the tail
hypothesis and therefore has these same exact constants.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_constants
    (hPeriod : ∀ (y : ℝ) (u v : ℕ), Irrational y → 0<u → 0<v →
      (∃ N : ℕ, ∀ n : ℕ, ⌊cfCompleteQuotient y (N+n)⌋=
        if n%2=0 then (u:ℤ) else (v:ℤ)) →
      lagrangeL y=ENNReal.ofReal (max (u:ℝ) (v:ℝ)*
        Real.sqrt (1+4/((u:ℝ)*(v:ℝ))))) :
    lagrangeL lagrangePeriod12A=ENNReal.ofReal (Real.sqrt 12) ∧
    lagrangeL lagrangePeriod12A=ENNReal.ofReal (2*Real.sqrt 3) ∧
    lagrangeApproximationConstant lagrangePeriod12A=ENNReal.ofReal (1/(2*Real.sqrt 3)) ∧
    ENNReal.ofReal (17/6:ℝ)<lagrangeL lagrangePeriod12A := by
  apply lagrange_period12_tail_constants lagrange_period12_irrational ?_ hPeriod
  exact ⟨0,fun n => by simpa only [Nat.zero_add] using lagrange_period12_digits n⟩

/-- An actual finite spectrum value beyond sqrt(8). This establishes
membership but not minimality among the larger spectrum values.
Math Workspace anchor: h-4d93be21fba3d3e1 -/
theorem lagrange_period12_finite_spectrum
    (hPeriod : ∀ (y : ℝ) (u v : ℕ), Irrational y → 0<u → 0<v →
      (∃ N : ℕ, ∀ n : ℕ, ⌊cfCompleteQuotient y (N+n)⌋=
        if n%2=0 then (u:ℤ) else (v:ℤ)) →
      lagrangeL y=ENNReal.ofReal (max (u:ℝ) (v:ℝ)*
        Real.sqrt (1+4/((u:ℝ)*(v:ℝ))))) :
    ∃ x : ℝ, Irrational x ∧ lagrangeL x=ENNReal.ofReal (2*Real.sqrt 3) ∧
      lagrangeL x<⊤ ∧ ENNReal.ofReal (Real.sqrt 8)<lagrangeL x := by
  obtain ⟨_,hL,_,_⟩ := lagrange_period12_constants hPeriod
  refine ⟨lagrangePeriod12A,lagrange_period12_irrational,hL,?_,?_⟩
  · rw [hL]
    exact ENNReal.ofReal_lt_top
  · rw [hL]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (lagrange_period12_order.1.trans lagrange_period12_order.2.1)

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.lagrangePeriod12A
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod12A
#check MathLibrary.ClassicalNumberTheory.lagrangePeriod12B
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod12B
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_equations
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_equations
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_irrational
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_irrational
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_complete_quotients
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_complete_quotients
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_digits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_digits
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_actual_switches
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_actual_switches
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_formula_value
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_formula_value
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_order
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_order
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_tail_constants
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_tail_constants
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_constants
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_constants
#check MathLibrary.ClassicalNumberTheory.lagrange_period12_finite_spectrum
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period12_finite_spectrum
