import MathLibrary.ClassicalNumberTheory.SqrtCFPeriodTwo
import Mathlib.NumberTheory.Pell

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- Negative one is impossible by the residues of ordinary integer squares modulo three.
Math Workspace anchor: h-b4ba3c3d461eff05 -/
theorem pell_three_negative_impossible (u v : ℤ) : u^2-3*v^2≠ -1 := by
  intro h
  have hc := congrArg (fun z : ℤ => (z:ZMod 3)) h
  push_cast at hc
  have hu : (u:ZMod 3)^2=2 := by
    rw [show (3:ZMod 3)=0 by decide,zero_mul,sub_zero,show (-1:ZMod 3)=2 by decide] at hc
    exact hc
  revert hu
  generalize (u:ZMod 3)=a
  fin_cases a <;> decide

/-- Square root three has the actual digit period (1,2), of minimal length two.
Math Workspace anchor: h-b4ba3c3d461eff05 -/
theorem sqrt_three_actual_period :
    (GenContFract.of (Real.sqrt 3)).h=1 ∧
    cfCompleteQuotient (Real.sqrt 3) 1≠cfCompleteQuotient (Real.sqrt 3) 2 ∧
    cfCompleteQuotient (Real.sqrt 3) 1=cfCompleteQuotient (Real.sqrt 3) 3 ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt 3)).s.get? n=
      some ⟨1,if n%2=0 then 1 else 2⟩) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 3) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt 3) (n+k+1)⌋) → 2≤k) := by
  obtain ⟨h,hn,hr,_,hs,_,hm⟩ := sqrt_m_sq_add_two_period 1 (by decide)
  norm_num at h hn hr hs hm ⊢
  exact ⟨h,hn,hr,hs,hm⟩

/-- The actual positive fundamental Mathlib unit at parameter three.
Math Workspace anchor: h-b4ba3c3d461eff05 -/
def pellThreeBase : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by norm_num)

/-- The mathematical minimum in this specific case, using the exact Mathlib
definition rather than rebuilding its general classification.
Math Workspace anchor: h-b4ba3c3d461eff05 -/
theorem pell_three_fundamental : Pell.IsFundamental pellThreeBase := by
  refine ⟨by decide,by decide,?_⟩
  intro b hb
  change (2:ℤ)≤b.x
  omega

/-- All and only positive coordinate solutions are positive natural powers of
the actual fundamental element, using the existing Mathlib theorem.
Math Workspace anchor: h-b4ba3c3d461eff05 -/
theorem pell_three_all_positive (u v : ℤ) :
    (0<u ∧ 0<v ∧ u^2-3*v^2=1) ↔
    ∃ n : ℕ, 0<n ∧ u=(pellThreeBase^n).x ∧ v=(pellThreeBase^n).y := by
  constructor
  · rintro ⟨hu,hv,h⟩
    let a : Pell.Solution₁ 3 := Pell.Solution₁.mk u v h
    obtain ⟨n,hn⟩ := pell_three_fundamental.eq_pow_of_nonneg (a:=a) hu hv.le
    have hp : 0<n := by
      by_contra! hzero
      have hz : n=0 := by omega
      rw [hz,pow_zero] at hn
      have hy := congrArg Pell.Solution₁.y hn
      change v=0 at hy
      omega
    exact ⟨n,hp,congrArg Pell.Solution₁.x hn,congrArg Pell.Solution₁.y hn⟩
  · rintro ⟨n,hn,rfl,rfl⟩
    have hx : 0<pellThreeBase.x := by decide
    have hy : 0<pellThreeBase.y := by decide
    refine ⟨Pell.Solution₁.x_pow_pos hx n,?_,(pellThreeBase^n).prop⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact Pell.Solution₁.y_pow_succ_pos hx hy k

private theorem pell_three_value_mul (a b : Pell.Solution₁ 3) :
    ((a*b).x:ℝ)+((a*b).y:ℝ)*Real.sqrt 3=
      ((a.x:ℝ)+(a.y:ℝ)*Real.sqrt 3)*((b.x:ℝ)+(b.y:ℝ)*Real.sqrt 3) := by
  rw [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
  push_cast
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  linear_combination -((a.y:ℝ)*(b.y:ℝ))*hs

/-- Each unit power is exactly the real algebraic expression in the source answer.
Math Workspace anchor: h-b4ba3c3d461eff05 -/
theorem pell_three_real_power (n : ℕ) :
    ((pellThreeBase^n).x:ℝ)+((pellThreeBase^n).y:ℝ)*Real.sqrt 3=(2+Real.sqrt 3)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,pell_three_value_mul,ih]
    norm_num [pellThreeBase]

/-- First two positive powers and the literal integer norms.
Math Workspace anchor: h-b4ba3c3d461eff05 -/
theorem pell_three_first_two :
    pellThreeBase.x=2 ∧ pellThreeBase.y=1 ∧
    (pellThreeBase^2).x=7 ∧ (pellThreeBase^2).y=4 ∧
    (2:ℤ)^2-3*1^2=1 ∧ (7:ℤ)^2-3*4^2=1 := by
  norm_num [pow_two,pellThreeBase]

end MathLibrary.ClassicalNumberTheory
