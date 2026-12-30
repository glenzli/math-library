import MathLibrary.ClassicalNumberTheory.PellThree
import MathLibrary.ClassicalNumberTheory.SqrtCFPeriodOne

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- The actual continued fraction of square root two has least period one.
Math Workspace anchor: h-c895a5a611ac68ae -/
theorem sqrt_two_actual_period :
    (GenContFract.of (Real.sqrt 2)).h=1 ∧
    cfCompleteQuotient (Real.sqrt 2) 1=cfCompleteQuotient (Real.sqrt 2) 2 ∧
    (∀ n : ℕ,(GenContFract.of (Real.sqrt 2)).s.get? n=some ⟨1,2⟩) := by
  obtain ⟨h,hr,_,hs,_⟩ := sqrt_m_sq_add_one_period 1 (by decide)
  norm_num at h hr hs ⊢
  exact ⟨h,hr,hs⟩

/-- The actual norm-one unit 3+2√2.
Math Workspace anchor: h-c895a5a611ac68ae -/
def pellTwoBase : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)

/-- Minimality of the actual positive unit 3+2√2 in the Mathlib structure.
Math Workspace anchor: h-c895a5a611ac68ae -/
theorem pell_two_fundamental : Pell.IsFundamental pellTwoBase := by
  refine ⟨by decide,by decide,?_⟩
  intro b hb
  change (3:ℤ)≤b.x
  by_contra! hn
  have he : b.x=2 := by omega
  have h := b.prop
  rw [he] at h
  norm_num at h; omega

/-- Exact positive norm-one solutions, direct application of existing general theory.
Math Workspace anchor: h-c895a5a611ac68ae -/
theorem pell_two_positive (u v : ℤ) :
    (0<u ∧ 0<v ∧ u^2-2*v^2=1) ↔
    ∃ n : ℕ, 0<n ∧ u=(pellTwoBase^n).x ∧ v=(pellTwoBase^n).y := by
  constructor
  · rintro ⟨hu,hv,h⟩
    let a : Pell.Solution₁ 2 := Pell.Solution₁.mk u v h
    obtain ⟨n,hn⟩ := pell_two_fundamental.eq_pow_of_nonneg (a:=a) hu hv.le
    have hp : 0<n := by
      by_contra! hzero
      have hz : n=0 := by omega
      rw [hz,pow_zero] at hn
      have hy := congrArg Pell.Solution₁.y hn
      change v=0 at hy
      omega
    exact ⟨n,hp,congrArg Pell.Solution₁.x hn,congrArg Pell.Solution₁.y hn⟩
  · rintro ⟨n,hn,rfl,rfl⟩
    have hx : 0<pellTwoBase.x := by decide
    have hy : 0<pellTwoBase.y := by decide
    refine ⟨Pell.Solution₁.x_pow_pos hx n,?_,(pellTwoBase^n).prop⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact Pell.Solution₁.y_pow_succ_pos hx hy k

/-- The actual two positive coordinate sequences, plus and minus norms.
Math Workspace anchor: h-c895a5a611ac68ae -/
def pellTwoPositivePair (n : ℕ) : ℤ×ℤ :=
  ((pellTwoBase^(n+1)).x,(pellTwoBase^(n+1)).y)

/-- The negative-norm unit 1+√2 times a norm-one natural power.
Math Workspace anchor: h-c895a5a611ac68ae -/
def pellTwoNegativePair (n : ℕ) : ℤ×ℤ :=
  ((pellTwoBase^n).x+2*(pellTwoBase^n).y,(pellTwoBase^n).x+(pellTwoBase^n).y)

private theorem pell_two_power_nonneg (n : ℕ) :
    0<(pellTwoBase^n).x ∧ 0≤(pellTwoBase^n).y := by
  refine ⟨Pell.Solution₁.x_pow_pos (by decide) n,?_⟩
  cases n with
  | zero => simp
  | succ n => exact (Pell.Solution₁.y_pow_succ_pos (by decide) (by decide) n).le

/-- Divide the actual norm-minus-one solution by 1+√2; its coordinates
(2v-u,u-v) form a nonnegative norm-one unit, so the existing Mathlib generator
exhausts the negative family too.
Math Workspace anchor: h-c895a5a611ac68ae -/
theorem pell_two_negative (u v : ℤ) :
    (0<u ∧ 0<v ∧ u^2-2*v^2= -1) ↔
    ∃ n : ℕ, (u,v)=pellTwoNegativePair n := by
  constructor
  · rintro ⟨hu,hv,h⟩
    have huv : v≤u := by
      by_contra! hh
      have hprod := mul_pos (sub_pos.mpr hh) (show 0<u+v by omega)
      have hv1 : 1≤v := by omega
      have hv2 := mul_le_mul_of_nonneg_right hv1 hv.le
      nlinarith
    have hu2v : u<2*v := by
      by_contra! hh
      have hprod := mul_nonneg (sub_nonneg.mpr hh) (show 0≤u+2*v by omega)
      nlinarith [sq_nonneg v]
    have hnorm : (2*v-u)^2-2*(u-v)^2=1 := by linear_combination -h
    let a : Pell.Solution₁ 2 := Pell.Solution₁.mk (2*v-u) (u-v) hnorm
    obtain ⟨n,hn⟩ := pell_two_fundamental.eq_pow_of_nonneg (a:=a) (by change 0<2*v-u; omega) (by change 0≤u-v; omega)
    have hx := congrArg Pell.Solution₁.x hn
    have hy := congrArg Pell.Solution₁.y hn
    change 2*v-u=(pellTwoBase^n).x at hx
    change u-v=(pellTwoBase^n).y at hy
    refine ⟨n,?_⟩
    unfold pellTwoNegativePair
    apply Prod.ext <;> omega
  · rintro ⟨n,h⟩
    unfold pellTwoNegativePair at h
    injection h with hx hy
    rw [hx,hy]
    obtain ⟨ha,hb⟩ := pell_two_power_nonneg n
    refine ⟨by omega,by omega,?_⟩
    linear_combination -(pellTwoBase^n).prop

/-- Both actual coordinate families have the stated recurrence from multiplying
by 3+2√2, and therefore their denominators are strictly increasing.
Math Workspace anchor: h-c895a5a611ac68ae -/
theorem pell_two_pair_recurrences (n : ℕ) :
    pellTwoPositivePair (n+1)=(3*(pellTwoPositivePair n).1+4*(pellTwoPositivePair n).2,
      2*(pellTwoPositivePair n).1+3*(pellTwoPositivePair n).2) ∧
    pellTwoNegativePair (n+1)=(3*(pellTwoNegativePair n).1+4*(pellTwoNegativePair n).2,
      2*(pellTwoNegativePair n).1+3*(pellTwoNegativePair n).2) ∧
    (pellTwoPositivePair n).2<(pellTwoPositivePair (n+1)).2 ∧
    (pellTwoNegativePair n).2<(pellTwoNegativePair (n+1)).2 := by
  have hpos : pellTwoPositivePair (n+1)=(3*(pellTwoPositivePair n).1+4*(pellTwoPositivePair n).2,
      2*(pellTwoPositivePair n).1+3*(pellTwoPositivePair n).2) := by
    unfold pellTwoPositivePair
    rw [pow_succ pellTwoBase (n+1)]
    simp only [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul,pellTwoBase,Pell.Solution₁.x_mk,Pell.Solution₁.y_mk]
    apply Prod.ext <;> simp only <;> ring
  have hneg : pellTwoNegativePair (n+1)=(3*(pellTwoNegativePair n).1+4*(pellTwoNegativePair n).2,
      2*(pellTwoNegativePair n).1+3*(pellTwoNegativePair n).2) := by
    unfold pellTwoNegativePair
    rw [pow_succ]
    simp only [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul,pellTwoBase,Pell.Solution₁.x_mk,Pell.Solution₁.y_mk]
    apply Prod.ext <;> simp only <;> ring
  refine ⟨hpos,hneg,?_,?_⟩
  · rw [hpos]
    obtain ⟨ha,hb⟩ := pell_two_power_nonneg (n+1)
    unfold pellTwoPositivePair
    dsimp only
    omega
  · rw [hneg]
    obtain ⟨ha,hb⟩ := pell_two_power_nonneg n
    unfold pellTwoNegativePair
    dsimp only
    omega

private theorem pell_two_value_mul (a b : Pell.Solution₁ 2) :
    ((a*b).x:ℝ)+((a*b).y:ℝ)*Real.sqrt 2=
      ((a.x:ℝ)+(a.y:ℝ)*Real.sqrt 2)*((b.x:ℝ)+(b.y:ℝ)*Real.sqrt 2) := by
  rw [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
  push_cast
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  linear_combination -((a.y:ℝ)*(b.y:ℝ))*hs

private theorem pell_two_real_power (n : ℕ) :
    ((pellTwoBase^n).x:ℝ)+((pellTwoBase^n).y:ℝ)*Real.sqrt 2=(3+2*Real.sqrt 2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,pell_two_value_mul,ih]
    norm_num [pellTwoBase]

/-- The algebraic expressions of both actual coordinate sequences.
Math Workspace anchor: h-c895a5a611ac68ae -/
theorem pell_two_real_pairs (n : ℕ) :
    ((pellTwoPositivePair n).1:ℝ)+((pellTwoPositivePair n).2:ℝ)*Real.sqrt 2=(3+2*Real.sqrt 2)^(n+1) ∧
    ((pellTwoNegativePair n).1:ℝ)+((pellTwoNegativePair n).2:ℝ)*Real.sqrt 2=(1+Real.sqrt 2)*(3+2*Real.sqrt 2)^n ∧
    (1+Real.sqrt 2)^2=3+2*Real.sqrt 2 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  refine ⟨pell_two_real_power (n+1),?_,?_⟩
  · unfold pellTwoNegativePair
    push_cast
    rw [←pell_two_real_power n]
    linear_combination -((pellTwoBase^n).y:ℝ)*hs
  · linear_combination hs

/-- The six initial pairs, in increasing denominator order, and exact norms.
Math Workspace anchor: h-c895a5a611ac68ae -/
theorem pell_two_first_three :
    pellTwoPositivePair 0=(3,2) ∧ pellTwoPositivePair 1=(17,12) ∧ pellTwoPositivePair 2=(99,70) ∧
    pellTwoNegativePair 0=(1,1) ∧ pellTwoNegativePair 1=(7,5) ∧ pellTwoNegativePair 2=(41,29) ∧
    (2:ℤ)^2-2*1^2≠1 ∧ (1:ℤ)^2-2*1^2= -1 := by
  norm_num [pellTwoPositivePair,pellTwoNegativePair,pellTwoBase,pow_succ]

end MathLibrary.ClassicalNumberTheory
