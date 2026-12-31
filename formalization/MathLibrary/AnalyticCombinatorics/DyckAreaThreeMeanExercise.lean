import MathLibrary.AnalyticCombinatorics.DyckAreaCatalanExercise
import MathLibrary.AnalyticCombinatorics.DyckAreaExtremaExercise
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MathLibrary.AnalyticCombinatorics
open Finset Polynomial
open scoped BigOperators
noncomputable section

/-- The genuine finite sums over all actual Dyck paths at each semilength. Math Workspace anchor: h-70908abbe92aae3d -/
def dyckAreaReducedTotal (n:ℕ) : ℕ := ∑ p:DyckAreaSized n,dyckPathReducedArea p.val

/-- Math Workspace anchor: h-70908abbe92aae3d -/
def dyckAreaTotal (n:ℕ) : ℕ := ∑ p:DyckAreaSized n,dyckPathArea p.val

/-- Uniform probability mean, with the actual finite sample space cardinal. Math Workspace anchor: h-70908abbe92aae3d -/
def dyckAreaMean (n:ℕ) : ℚ := (dyckAreaTotal n:ℚ)/(Fintype.card (DyckAreaSized n):ℚ)

/-- Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaTotal_normalization (n:ℕ) :
    dyckAreaTotal n=n*Fintype.card (DyckAreaSized n)+2*dyckAreaReducedTotal n := by
  classical
  unfold dyckAreaTotal dyckAreaReducedTotal
  calc
    _ = ∑ p:DyckAreaSized n,(n+2*dyckPathReducedArea p.val) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [dyckPathArea_exactNormalization,p.prop]
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]; simp [Nat.mul_comm]

/-- Derivative of the actual area-weighted polynomial at q=1, not a stipulated moment. Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaReducedTotal_derivative (n:ℕ) :
    (derivative (dyckAreaPolynomial n)).eval 1=dyckAreaReducedTotal n := by
  classical
  unfold dyckAreaPolynomial dyckAreaWeight dyckAreaReducedTotal
  rw [map_sum,Polynomial.eval_finset_sum]
  simp [Polynomial.derivative_X_pow,Polynomial.eval_mul]

/-- Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaPolynomial_three : dyckAreaPolynomial 3=1+2*Polynomial.X+Polynomial.X^2+Polynomial.X^3 :=
  dyckAreaWeight_three Polynomial.X

/-- Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaCard_three : Fintype.card (DyckAreaSized 3)=5 := by
  have h : dyckAreaWeight (1:ℕ) 3=5:=by rw [dyckAreaWeight_three]; norm_num
  exact (DyckWord.card_dyckWord_semilength_eq_catalan 3).trans ((dyckAreaWeight_at_one 3).symm.trans h)

/-- Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaReducedTotal_three : dyckAreaReducedTotal 3=7 := by
  rw [←dyckAreaReducedTotal_derivative,dyckAreaPolynomial_three]
  norm_num [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X_pow,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]

/-- The n=3 evaluation of both exact finite expressions in (28.6):
we first calculate the true first area moment via the actual derivative. Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaThree_formula :
    (dyckAreaReducedTotal 3:ℚ)=(1/2:ℚ)*4^3-(3/2:ℚ)*(Nat.choose 6 3:ℚ)+Fintype.card (DyckAreaSized 3) ∧
    dyckAreaMean 3=(4^3:ℚ)/(Fintype.card (DyckAreaSized 3):ℚ)-2*3-1 ∧
    dyckAreaMean 3=(29/5:ℚ) := by
  have ht : dyckAreaTotal 3=29:=by rw [dyckAreaTotal_normalization,dyckAreaCard_three,dyckAreaReducedTotal_three]
  unfold dyckAreaMean
  rw [ht,dyckAreaReducedTotal_three,dyckAreaCard_three]
  norm_num [Nat.choose]

/-- The actual number of paths with each given normalized area. Math Workspace anchor: h-70908abbe92aae3d -/
def dyckAreaReducedCount (n b:ℕ) : ℕ :=
  ((univ : Finset (DyckAreaSized n)).filter (fun p=>dyckPathReducedArea p.val=b)).card

/-- Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaReducedCount_coeff (n b:ℕ) : (dyckAreaPolynomial n).coeff b=dyckAreaReducedCount n b := by
  classical
  unfold dyckAreaPolynomial dyckAreaWeight dyckAreaReducedCount
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  trans (∑ p:DyckAreaSized n,if dyckPathReducedArea p.val=b then 1 else 0)
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hp:b=dyckPathReducedArea p.val
    · simp [hp]
    · simp [hp,Ne.symm hp]
  · exact Finset.sum_boole _ _

/-- Every coefficient counts actual words, and the precise four weights are recovered from C3(q). Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaReducedCount_three (b:ℕ) : dyckAreaReducedCount 3 b=
    (if b=0 then 1 else 0)+2*(if b=1 then 1 else 0)+(if b=2 then 1 else 0)+(if b=3 then 1 else 0) := by
  rw [←dyckAreaReducedCount_coeff,dyckAreaPolynomial_three]
  simp [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  by_cases h:b=1
  · simp [h]
  · simp [h,Ne.symm h]

/-- Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaReducedCount_three_values :
    dyckAreaReducedCount 3 0=1 ∧ dyckAreaReducedCount 3 1=2 ∧
    dyckAreaReducedCount 3 2=1 ∧ dyckAreaReducedCount 3 3=1 ∧
    (∀ b>3,dyckAreaReducedCount 3 b=0) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [dyckAreaReducedCount_three]
  · norm_num [dyckAreaReducedCount_three]
  · norm_num [dyckAreaReducedCount_three]
  · norm_num [dyckAreaReducedCount_three]
  · intro b hb
    rw [dyckAreaReducedCount_three]
    simp [show b≠0 by omega,show b≠1 by omega,show b≠2 by omega,show b≠3 by omega]

/-- No other area can occur: the finite set of actual paths is partitioned by B=0,1,2,3. Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaReduced_three_bounded (p:DyckAreaSized 3) : dyckPathReducedArea p.val∈range 4 := by
  have h:=dyckPathArea_exactNormalization p.val
  have hp:=dyckPathArea_upper p.val
  rw [p.prop] at h hp
  norm_num at hp
  exact mem_range.mpr (by omega)

/-- Independent coefficient grouping of the actual finite expectation, with all weights. Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaTotal_three_partition :
    dyckAreaTotal 3=∑ b∈range 4,(2*b+3)*dyckAreaReducedCount 3 b := by
  classical
  unfold dyckAreaTotal
  have he (p:DyckAreaSized 3) : dyckPathArea p.val=2*dyckPathReducedArea p.val+3:=by
    have h:=dyckPathArea_exactNormalization p.val
    rw [p.prop] at h
    omega
  simp_rw [he]
  rw [←Finset.sum_fiberwise_of_maps_to' (s:=(univ:Finset (DyckAreaSized 3))) (t:=range 4)
    (g:=fun p=>dyckPathReducedArea p.val) (fun p _=>dyckAreaReduced_three_bounded p) (fun b=>2*b+3)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold dyckAreaReducedCount
  exact Nat.mul_comm _ _

/-- Original second computation using all four actual area values: 3,5,7,9 with frequencies 1,2,1,1. Math Workspace anchor: h-70908abbe92aae3d -/
theorem dyckAreaThree_weighted :
    dyckAreaReducedCount 3 0=1 ∧ dyckAreaReducedCount 3 1=2 ∧
    dyckAreaReducedCount 3 2=1 ∧ dyckAreaReducedCount 3 3=1 ∧
    dyckAreaMean 3=(3+2*5+7+9:ℚ)/5 := by
  obtain ⟨h0,h1,h2,h3,_⟩:=dyckAreaReducedCount_three_values
  refine ⟨h0,h1,h2,h3,?_⟩
  unfold dyckAreaMean
  rw [dyckAreaTotal_three_partition,dyckAreaCard_three]
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3]

end
end MathLibrary.AnalyticCombinatorics
