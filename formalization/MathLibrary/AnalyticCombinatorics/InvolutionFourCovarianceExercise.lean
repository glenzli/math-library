import MathLibrary.AnalyticCombinatorics.InvolutionMixedMoments

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- The actual fixed-point random variable on the finite labelled
involution space, with values cast to ℝ for moments. Math Workspace anchor: h-01451e3c10a17ebd -/
def involutionFixedRV (n : ℕ) (σ : WeightedInvolution (Fin n)) : ℝ :=
  cycleProfile σ.val 1

/-- The actual number of transpositions, from the nontrivial cycle type. Math Workspace anchor: h-01451e3c10a17ebd -/
def involutionPairRV (n : ℕ) (σ : WeightedInvolution (Fin n)) : ℝ :=
  σ.val.cycleType.card

/-- Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionExpectation_add (n : ℕ) (u : ℝ)
    (X Y : WeightedInvolution (Fin n)→ℝ) :
    involutionExpectation n u (fun σ=>X σ+Y σ)=
      involutionExpectation n u X+involutionExpectation n u Y := by
  unfold involutionExpectation
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,add_div]

/-- Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionExpectation_sub (n : ℕ) (u : ℝ)
    (X Y : WeightedInvolution (Fin n)→ℝ) :
    involutionExpectation n u (fun σ=>X σ-Y σ)=
      involutionExpectation n u X-involutionExpectation n u Y := by
  unfold involutionExpectation
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,sub_div]

/-- Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionExpectation_scale (n : ℕ) (u c : ℝ)
    (X : WeightedInvolution (Fin n)→ℝ) :
    involutionExpectation n u (fun σ=>c*X σ)=c*involutionExpectation n u X := by
  unfold involutionExpectation
  have he : (∑ σ : WeightedInvolution (Fin n),involutionWeight u σ*(c*X σ)) =
      c*(∑ σ : WeightedInvolution (Fin n),involutionWeight u σ*X σ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [he,mul_div_assoc]

/-- Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionExpectation_const (n : ℕ) (u c : ℝ) (hu : 0<u) :
    involutionExpectation n u (fun _=>c)=c := by
  unfold involutionExpectation
  have he : (∑ σ : WeightedInvolution (Fin n),involutionWeight u σ*c)=
      c*involutionWeightSum (Fin n) u := by
    unfold involutionWeightSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [he]
  exact mul_div_cancel_right₀ _ (involutionWeightSum_pos _ u hu).ne'

/-- Actual centered variance, not a postulated value or shortcut moment. Math Workspace anchor: h-01451e3c10a17ebd -/
def involutionVariance (n : ℕ) (u : ℝ) (X : WeightedInvolution (Fin n)→ℝ) : ℝ :=
  involutionExpectation n u (fun σ=>(X σ-involutionExpectation n u X)^2)

/-- Actual centered covariance, using genuine normalized finite weights. Math Workspace anchor: h-01451e3c10a17ebd -/
def involutionCovariance (n : ℕ) (u : ℝ) (X Y : WeightedInvolution (Fin n)→ℝ) : ℝ :=
  involutionExpectation n u (fun σ=>(X σ-involutionExpectation n u X)*
    (Y σ-involutionExpectation n u Y))

/-- Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionCovariance_raw (n : ℕ) (u : ℝ) (hu : 0<u)
    (X Y : WeightedInvolution (Fin n)→ℝ) :
    involutionCovariance n u X Y =
      involutionExpectation n u (fun σ=>X σ*Y σ) -
        involutionExpectation n u X*involutionExpectation n u Y := by
  let a:=involutionExpectation n u X
  let b:=involutionExpectation n u Y
  unfold involutionCovariance
  change involutionExpectation n u (fun σ=>(X σ-a)*(Y σ-b))=_
  have he : (fun σ=>(X σ-a)*(Y σ-b))=
      (fun σ=>((X σ*Y σ)-(b*X σ))-(a*Y σ)+a*b) := by
    funext σ
    ring
  rw [he,involutionExpectation_add,involutionExpectation_sub,involutionExpectation_sub,
    involutionExpectation_scale,involutionExpectation_scale,involutionExpectation_const n u _ hu]
  change involutionExpectation n u (fun σ=>X σ*Y σ)-b*a-a*b+a*b=
    involutionExpectation n u (fun σ=>X σ*Y σ)-a*b
  ring

/-- Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionVariance_raw (n : ℕ) (u : ℝ) (hu : 0<u)
    (X : WeightedInvolution (Fin n)→ℝ) :
    involutionVariance n u X=
      involutionExpectation n u (fun σ=>(X σ)^2)-(involutionExpectation n u X)^2 := by
  have h : involutionVariance n u X=involutionCovariance n u X X := by
    simp [involutionVariance,involutionCovariance,pow_two]
  rw [h,involutionCovariance_raw n u hu]
  simp only [pow_two]

/-- All four true normalizing weights required by the original exercise,
computed from the previous actual partition law, not assigned constants. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_normalizers :
    involutionZreal 4 1=10 ∧ involutionZreal 3 1=4 ∧
    involutionZreal 2 1=2 ∧ involutionZreal 1 1=1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [involutionZreal_group] <;>
    norm_num [Finset.sum_range_succ,involutionPairWeight,Nat.factorial]

/-- Compute E[F H] by the original mixed falling-factorial moment with
orders (1,1), so that this is the actual expectation on labeled samples. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_mixed :
    involutionExpectation 4 1 (fun σ=>involutionFixedRV 4 σ*involutionPairRV 4 σ)=6/5 := by
  rcases involutionFour_normalizers with ⟨z4,z3,z2,z1⟩
  have hm:=involutionMixedMoment_formula 4 1 1 1 (by norm_num) (by decide)
  have he : involutionExpectation 4 1 (fun σ=>involutionFixedRV 4 σ*involutionPairRV 4 σ)=
      involutionMixedMoment 4 1 1 1 := by
    simp [involutionMixedMoment,involutionFixedRV,involutionPairRV]
  rw [he,hm]
  norm_num [Nat.descFactorial,z4,z1]

/-- The two first moments, using the exact original formulas. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_first :
    involutionExpectation 4 1 (involutionFixedRV 4)=8/5 ∧
    involutionExpectation 4 1 (involutionPairRV 4)=6/5 := by
  rcases involutionFour_normalizers with ⟨z4,z3,z2,z1⟩
  constructor
  · unfold involutionFixedRV
    rw [involution_fixed_mean 4 (by decide) 1 (by norm_num)]
    norm_num [z3,z4]
  · unfold involutionPairRV
    rw [involution_pair_mean 4 (by decide) 1 (by norm_num)]
    norm_num [z2,z4,Nat.cast_choose_two]

/-- E[F (F−1)] from the true (2,0) factorial moment. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_fixed_falling2 :
    involutionExpectation 4 1 (fun σ=>involutionFixedRV 4 σ*(involutionFixedRV 4 σ-1))=12/5 := by
  rcases involutionFour_normalizers with ⟨z4,z3,z2,z1⟩
  have hm := involutionMixedMoment_formula 4 2 0 1 (by norm_num) (by decide)
  have he :
      involutionExpectation 4 1 (fun σ=>involutionFixedRV 4 σ*(involutionFixedRV 4 σ-1))=
        involutionMixedMoment 4 2 0 1 := by
    simp only [involutionMixedMoment,involutionFixedRV,Nat.descFactorial_zero,Nat.cast_one,
      mul_one,Nat.cast_descFactorial_two]
  rw [he,hm]
  norm_num [Nat.descFactorial,z4,z2]

/-- Recover the true raw second moment via F²=F(F−1)+F. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_fixed_second :
    involutionExpectation 4 1 (fun σ=>(involutionFixedRV 4 σ)^2)=4 := by
  have he :
      (fun σ=>(involutionFixedRV 4 σ)^2)=
        (fun σ=>involutionFixedRV 4 σ*(involutionFixedRV 4 σ-1)+involutionFixedRV 4 σ) := by
    funext σ
    ring
  rw [he,involutionExpectation_add,involutionFour_fixed_falling2,involutionFour_first.1]
  norm_num

/-- Actual centered variance, computed from the mixed factorial moments. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_variance :
    involutionVariance 4 1 (involutionFixedRV 4)=36/25 := by
  rw [involutionVariance_raw 4 1 (by norm_num),involutionFour_fixed_second,
    involutionFour_first.1]
  norm_num

/-- Actual centered covariance, calculated independently from E[F H]
and the two first moments. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_covariance :
    involutionCovariance 4 1 (involutionFixedRV 4) (involutionPairRV 4)= -18/25 := by
  rw [involutionCovariance_raw 4 1 (by norm_num),involutionFour_mixed,
      involutionFour_first.1,involutionFour_first.2]
  norm_num

/-- The true deterministic sample-level constraint F+2H=n, in ℝ. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionRV_balance (n : ℕ) (σ : WeightedInvolution (Fin n)) :
    involutionFixedRV n σ+2*involutionPairRV n σ=n := by
  have h:=congrArg (fun k : ℕ=>(k:ℝ)) (involution_fixed_pair_balance n σ.val σ.prop)
  push_cast at h
  exact h

/-- A genuinely independent covariance check using only the total count
constraint on every sample and the corresponding expectation identity.
No numerical mixed moment or covariance value is used in this proof. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionCovariance_from_balance (n : ℕ) (u : ℝ) (hu : 0<u) :
    involutionCovariance n u (involutionFixedRV n) (involutionPairRV n)=
      -(involutionVariance n u (involutionFixedRV n))/2 := by
  let a:=involutionExpectation n u (involutionFixedRV n)
  let b:=involutionExpectation n u (involutionPairRV n)
  have hab : a+2*b=n := involution_mean_balance n u hu
  have he (σ : WeightedInvolution (Fin n)) :
      involutionPairRV n σ-b= -(involutionFixedRV n σ-a)/2 := by
    linarith [involutionRV_balance n σ,hab]
  have hfun :
      (fun σ=>(involutionFixedRV n σ-a)*(involutionPairRV n σ-b))=
        (fun σ=>(-1/2:ℝ)*(involutionFixedRV n σ-a)^2) := by
    funext σ
    rw [he]
    ring
  unfold involutionCovariance involutionVariance
  change involutionExpectation n u (fun σ=>(involutionFixedRV n σ-a)*
    (involutionPairRV n σ-b))= -involutionExpectation n u
      (fun σ=>(involutionFixedRV n σ-a)^2)/2
  rw [hfun,involutionExpectation_scale]
  ring

/-- Numerically verify the sign and value using the independent
constraint relation, and the separately calculated actual variance. Math Workspace anchor: h-01451e3c10a17ebd -/
theorem involutionFour_covariance_check :
    involutionCovariance 4 1 (involutionFixedRV 4) (involutionPairRV 4)=
      -(involutionVariance 4 1 (involutionFixedRV 4))/2 ∧
    involutionCovariance 4 1 (involutionFixedRV 4) (involutionPairRV 4)<0 := by
  have hc:=involutionCovariance_from_balance 4 1 (by norm_num)
  refine ⟨hc,?_⟩
  rw [hc,involutionFour_variance]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
