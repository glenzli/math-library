import MathLibrary.AnalyticCombinatorics.DyckAreaExactMean
import Mathlib.Algebra.Polynomial.Derivative

namespace MathLibrary.AnalyticCombinatorics
open Finset
open scoped BigOperators
noncomputable section

/-- Actual uniform expectation on the finite Dyck-word sample space. Math Workspace anchor: h-930819eb2ef8ada2 -/
def dyckUniformMean (n:ℕ) (f:DyckAreaSized n→ℚ) : ℚ :=
  (∑ p:DyckAreaSized n,f p)/(Fintype.card (DyckAreaSized n):ℚ)

/-- True variance as the uniform expectation of the centered square. Math Workspace anchor: h-930819eb2ef8ada2 -/
def dyckUniformVariance (n:ℕ) (f:DyckAreaSized n→ℚ) : ℚ :=
  dyckUniformMean n (fun p=>(f p-dyckUniformMean n f)^2)

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckUniformVariance_eq (n:ℕ) (f:DyckAreaSized n→ℚ) :
    dyckUniformVariance n f=dyckUniformMean n (fun p=>(f p)^2)-(dyckUniformMean n f)^2 := by
  classical
  let c : ℚ := Fintype.card (DyckAreaSized n)
  let m : ℚ := dyckUniformMean n f
  have hc : c≠0:=by
    unfold c
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast (dyckAreaCatalan_pos n).ne'
  have hm : m=(∑ p:DyckAreaSized n,f p)/c:=rfl
  have hs : (∑ p:DyckAreaSized n,(f p-m)^2)=
      (∑ p:DyckAreaSized n,(f p)^2)-2*m*(∑ p:DyckAreaSized n,f p)+c*m^2 := by
    calc
      _ = ∑ p:DyckAreaSized n,((f p)^2-2*m*f p+m^2):=by
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = _:=by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
  change (∑ p:DyckAreaSized n,(f p-m)^2)/c=(∑ p:DyckAreaSized n,(f p)^2)/c-m^2
  rw [hs,hm]
  field_simp [hc]
  ring

/-- Actual second falling-factorial sum, not the raw square sum. Math Workspace anchor: h-930819eb2ef8ada2 -/
def dyckAreaFactorialTwoTotal (n:ℕ) : ℕ := ∑ p:DyckAreaSized n,
  dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1)

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
def dyckAreaReducedSquareTotal (n:ℕ) : ℕ := ∑ p:DyckAreaSized n,(dyckPathReducedArea p.val)^2

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
def dyckAreaSquareTotal (n:ℕ) : ℕ := ∑ p:DyckAreaSized n,(dyckPathArea p.val)^2

/-- The true second derivative of the actual area-weighted polynomial reads the falling factorial.
The equality includes words with B=0 or B=1. Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckAreaFactorialTwoTotal_derivative (n:ℕ) :
    (Polynomial.derivative (Polynomial.derivative (dyckAreaPolynomial n))).eval 1=dyckAreaFactorialTwoTotal n := by
  classical
  unfold dyckAreaPolynomial dyckAreaWeight dyckAreaFactorialTwoTotal
  rw [map_sum,map_sum,Polynomial.eval_finset_sum]
  simp [Polynomial.derivative_X_pow,Polynomial.eval_mul]

/-- Add back exactly the first moment to convert falling factorial to ordinary square. Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckAreaReducedSquareTotal_eq (n:ℕ) :
    dyckAreaReducedSquareTotal n=dyckAreaFactorialTwoTotal n+dyckAreaReducedTotal n := by
  classical
  unfold dyckAreaReducedSquareTotal dyckAreaFactorialTwoTotal dyckAreaReducedTotal
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases h:dyckPathReducedArea p.val with
  | zero=>simp
  | succ b=>simp; ring

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckAreaSquareTotal_eq (n:ℕ) : dyckAreaSquareTotal n=
    4*dyckAreaReducedSquareTotal n+4*n*dyckAreaReducedTotal n+n^2*Fintype.card (DyckAreaSized n) := by
  classical
  unfold dyckAreaSquareTotal dyckAreaReducedSquareTotal dyckAreaReducedTotal
  calc
    _ = ∑ p:DyckAreaSized n,(4*(dyckPathReducedArea p.val)^2+4*n*dyckPathReducedArea p.val+n^2):=by
      apply Finset.sum_congr rfl
      intro p _
      rw [dyckPathArea_exactNormalization,p.prop]
      ring
    _ = _:=by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp [Nat.mul_comm]

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckUniformMean_reduced (n:ℕ) : dyckUniformMean n (fun p=>(dyckPathReducedArea p.val:ℚ))=
    (dyckAreaReducedTotal n:ℚ)/(Fintype.card (DyckAreaSized n):ℚ) := by
  unfold dyckUniformMean dyckAreaReducedTotal
  push_cast
  rfl

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckUniformMean_factorial_two (n:ℕ) :
    dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ))=
      (dyckAreaFactorialTwoTotal n:ℚ)/(Fintype.card (DyckAreaSized n):ℚ) := by
  unfold dyckUniformMean dyckAreaFactorialTwoTotal
  push_cast
  rfl

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckUniformMean_reduced_square (n:ℕ) :
    dyckUniformMean n (fun p=>(dyckPathReducedArea p.val:ℚ)^2)=
      (dyckAreaReducedSquareTotal n:ℚ)/(Fintype.card (DyckAreaSized n):ℚ) := by
  unfold dyckUniformMean dyckAreaReducedSquareTotal
  push_cast
  rfl

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckUniformMean_area (n:ℕ) : dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ))=dyckAreaMean n := by
  unfold dyckUniformMean dyckAreaMean dyckAreaTotal
  push_cast
  rfl

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckUniformMean_area_square (n:ℕ) :
    dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2)=
      (dyckAreaSquareTotal n:ℚ)/(Fintype.card (DyckAreaSized n):ℚ) := by
  unfold dyckUniformMean dyckAreaSquareTotal
  push_cast
  rfl

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckAreaFactorialTwoTotal_three : dyckAreaFactorialTwoTotal 3=8 := by
  rw [←dyckAreaFactorialTwoTotal_derivative,dyckAreaPolynomial_three]
  norm_num [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckAreaReducedSquareTotal_three : dyckAreaReducedSquareTotal 3=15 := by
  rw [dyckAreaReducedSquareTotal_eq,dyckAreaFactorialTwoTotal_three,dyckAreaReducedTotal_three]

/-- Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckAreaSquareTotal_three : dyckAreaSquareTotal 3=189 := by
  rw [dyckAreaSquareTotal_eq,dyckAreaReducedSquareTotal_three,dyckAreaReducedTotal_three,dyckAreaCard_three]
  norm_num

/-- Ex29.1: both area moments and both true centered variances;
B(B−1) is explicitly converted by adding E B, yielding the exact requested values. Math Workspace anchor: h-930819eb2ef8ada2 -/
theorem dyckAreaThree_factorial_and_variance :
    dyckUniformMean 3 (fun p=>(dyckPathReducedArea p.val:ℚ))=7/5 ∧
    dyckUniformMean 3 (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ))=8/5 ∧
    dyckUniformMean 3 (fun p=>(dyckPathReducedArea p.val:ℚ)^2)=
      dyckUniformMean 3 (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ))+
        dyckUniformMean 3 (fun p=>(dyckPathReducedArea p.val:ℚ)) ∧
    dyckUniformMean 3 (fun p=>(dyckPathReducedArea p.val:ℚ)^2)=3 ∧
    dyckUniformVariance 3 (fun p=>(dyckPathReducedArea p.val:ℚ))=26/25 ∧
    dyckUniformVariance 3 (fun p=>(dyckPathArea p.val:ℚ))=104/25 := by
  have hmean : dyckAreaMean 3=29/5:=dyckAreaThree_formula.2.2
  simp only [dyckUniformVariance_eq,dyckUniformMean_reduced,dyckUniformMean_factorial_two,
    dyckUniformMean_reduced_square,dyckUniformMean_area,dyckUniformMean_area_square,
    dyckAreaReducedTotal_three,dyckAreaFactorialTwoTotal_three,dyckAreaReducedSquareTotal_three,
    dyckAreaSquareTotal_three,dyckAreaCard_three,hmean]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
