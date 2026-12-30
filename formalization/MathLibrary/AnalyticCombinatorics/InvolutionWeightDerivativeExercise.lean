import MathLibrary.AnalyticCombinatorics.InvolutionFourCovarianceExercise
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- The symbolic derivative of the actual weighted involution polynomial,
inductively from its previously proved true recurrence. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionZ_derivative_succ (n : ℕ) :
    (involutionZ (n+1)).derivative=((n+1:ℕ):Polynomial ℚ)*involutionZ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [involutionZ_zero,involutionZ_one]
  | one =>
    rw [involutionZ_recurrence 0,involutionZ_one,involutionZ_zero]
    simp [Polynomial.derivative_add,Polynomial.derivative_mul]
    ring
  | more n ih₁ ih₂ =>
    rw [involutionZ_recurrence (n+1),Polynomial.derivative_add,
      Polynomial.derivative_mul,Polynomial.derivative_X,
      Polynomial.derivative_natCast_mul,ih₂,ih₁,involutionZ_recurrence n]
    push_cast
    ring

/-- The ordinary real derivative of the same genuine normalizing
polynomial, not merely formal differentiation of a proposed formula. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionZreal_hasDerivAt_succ (n : ℕ) (u : ℝ) :
    HasDerivAt (involutionZreal (n+1))
      (((n+1:ℕ):ℝ)*involutionZreal n u) u := by
  have h:=(involutionZ (n+1)).hasDerivAt_aeval u
  rw [involutionZ_derivative_succ] at h
  simpa [involutionZreal,Polynomial.aeval_def,Polynomial.eval₂_mul,Polynomial.eval₂_natCast] using h

/-- Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionZreal_derivative (n : ℕ) (hn : 1≤n) (u : ℝ) :
    deriv (involutionZreal n) u=n*involutionZreal (n-1) u := by
  cases n with
  | zero => omega
  | succ n => simpa using (involutionZreal_hasDerivAt_succ n u).deriv

/-- True, unnormalized moment of the fixed-point random variable,
summing over all actual labelled involutions. Math Workspace anchor: h-3f841d64b33062ec -/
def involutionFixedWeightedMoment (n j : ℕ) (u : ℝ) : ℝ :=
  ∑ σ : WeightedInvolution (Fin n),
    u^(cycleProfile σ.val 1)*(cycleProfile σ.val 1:ℝ)^j

/-- Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedWeightedMoment_zero (n : ℕ) (u : ℝ) :
    involutionFixedWeightedMoment n 0 u=involutionZreal n u := by
  rw [←involutionWeightSum_fin]
  unfold involutionFixedWeightedMoment involutionWeightSum
  simp [involutionWeight,cycleProfile_fixedPoints]

/-- The real normalized moments are precisely true expectations of
powers of the actual fixed-point random variable. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedWeightedMoment_expectation (n j : ℕ) (u : ℝ) :
    involutionExpectation n u (fun σ=>(involutionFixedRV n σ)^j)=
      involutionFixedWeightedMoment n j u/involutionZreal n u := by
  unfold involutionExpectation involutionFixedRV involutionFixedWeightedMoment
  rw [involutionWeightSum_fin]
  simp_rw [involutionWeight,cycleProfile_fixedPoints]

/-- Euler differentiation u·d/du multiplies each actual sample's weight
by its actual fixed-point count, also at general moment order. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedWeightedMoment_hasDerivAt (n j : ℕ) (u : ℝ) (hu : 0<u) :
    HasDerivAt (involutionFixedWeightedMoment n j)
      (involutionFixedWeightedMoment n (j+1) u/u) u := by
  unfold involutionFixedWeightedMoment
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro σ _
  let k:=cycleProfile σ.val 1
  change HasDerivAt (fun u=>u^k*(k:ℝ)^j) (u^k*(k:ℝ)^(j+1)/u) u
  have hd:=(hasDerivAt_pow k u).mul_const ((k:ℝ)^j)
  have he : (k:ℝ)*u^(k-1)*(k:ℝ)^j=u^k*(k:ℝ)^(j+1)/u := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,pow_succ]
      field_simp [hu.ne']
  rw [he] at hd
  exact hd

/-- Actual mean of F_n as a function of the positive real weight. Math Workspace anchor: h-3f841d64b33062ec -/
def involutionFixedMean (n : ℕ) (u : ℝ) : ℝ :=
  involutionExpectation n u (involutionFixedRV n)

/-- Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedMean_ratio (n : ℕ) (u : ℝ) :
    involutionFixedMean n u=involutionFixedWeightedMoment n 1 u/
      involutionFixedWeightedMoment n 0 u := by
  rw [involutionFixedWeightedMoment_zero]
  simpa [involutionFixedMean] using involutionFixedWeightedMoment_expectation n 1 u

/-- The original mean= u Z'_n(u)/Z_n(u) identity for the true mean and
the ordinary derivative of the actual normalizer. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedMean_derivativeZ (n : ℕ) (u : ℝ) (hu : 0<u) :
    involutionFixedMean n u=u*deriv (involutionZreal n) u/involutionZreal n u := by
  have hd:=(involutionFixedWeightedMoment_hasDerivAt n 0 u hu).deriv
  have hfun : involutionFixedWeightedMoment n 0=involutionZreal n :=
    funext (involutionFixedWeightedMoment_zero n)
  rw [hfun] at hd
  rw [involutionFixedMean_ratio,involutionFixedWeightedMoment_zero,hd]
  have hz : involutionZreal n u≠0 := by
    rw [←involutionWeightSum_fin]
    exact (involutionWeightSum_pos _ u hu).ne'
  field_simp [hu.ne',hz]

/-- The quotient rule gives the ordinary derivative of the actual
mean; its numerator is exactly the centered variance. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedMean_hasDerivAt (n : ℕ) (u : ℝ) (hu : 0<u) :
    HasDerivAt (involutionFixedMean n)
      (involutionVariance n u (involutionFixedRV n)/u) u := by
  let A:=involutionFixedWeightedMoment n 0 u
  let B:=involutionFixedWeightedMoment n 1 u
  let C:=involutionFixedWeightedMoment n 2 u
  have hA : A≠0 := by
    dsimp [A]
    rw [involutionFixedWeightedMoment_zero,←involutionWeightSum_fin]
    exact (involutionWeightSum_pos _ u hu).ne'
  have hd0:=involutionFixedWeightedMoment_hasDerivAt n 0 u hu
  have hd1:=involutionFixedWeightedMoment_hasDerivAt n 1 u hu
  have hd:=hd1.div hd0 hA
  have hmean : involutionFixedMean n u=B/A := involutionFixedMean_ratio n u
  have hsecond : involutionExpectation n u (fun σ=>(involutionFixedRV n σ)^2)=C/A := by
    dsimp [C,A]
    rw [involutionFixedWeightedMoment_zero]
    exact involutionFixedWeightedMoment_expectation n 2 u
  have he : (C/u*A-B*(B/u))/A^2=
      involutionVariance n u (involutionFixedRV n)/u := by
    rw [involutionVariance_raw n u hu,hsecond]
    change (C/u*A-B*(B/u))/A^2=(C/A-(involutionFixedMean n u)^2)/u
    rw [hmean]
    field_simp [hA,hu.ne']
  change HasDerivAt (fun u=>involutionFixedWeightedMoment n 1 u/
    involutionFixedWeightedMoment n 0 u) ((C/u*A-B*(B/u))/A^2) u at hd
  rw [he] at hd
  have hfun : (fun u=>involutionFixedWeightedMoment n 1 u/
    involutionFixedWeightedMoment n 0 u)=involutionFixedMean n :=
    funext (fun v=>(involutionFixedMean_ratio n v).symm)
  rw [hfun] at hd
  exact hd

/-- The exact derivative identity in the exercise, for the actual
centered variance of the realized fixed-point count. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedMean_variance_derivative (n : ℕ) (u : ℝ) (hu : 0<u) :
    u*deriv (involutionFixedMean n) u=
      involutionVariance n u (involutionFixedRV n) := by
  rw [(involutionFixedMean_hasDerivAt n u hu).deriv]
  field_simp [hu.ne']

/-- Actual distinct samples: every label fixed, and exactly one
transposition between two distinct labels (n≥2). Their fixed counts
are n and n−2. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedRV_distinct_samples (n : ℕ) (hn : 2≤n) :
    ∃ s t : WeightedInvolution (Fin n),
      involutionFixedRV n s=n ∧ involutionFixedRV n t=(n-2:ℕ) := by
  let a : Fin n:=⟨0,by omega⟩
  let b : Fin n:=⟨1,by omega⟩
  have hab : a≠b:=by
    intro he
    have hh:=congrArg Fin.val he
    change 0=1 at hh
    omega
  let s : WeightedInvolution (Fin n):=⟨1,by simp⟩
  let t : WeightedInvolution (Fin n):=⟨Equiv.swap a b,by rw [pow_two,Equiv.swap_mul_self]⟩
  have hs:=involution_fixed_pair_balance n s.val s.prop
  have ht:=involution_fixed_pair_balance n t.val t.prop
  have hc : t.val.cycleType.card=1 := by
    have hswap : t.val.IsSwap:=⟨a,b,hab,rfl⟩
    rw [Perm.isSwap_iff_cycleType.mp hswap]
    simp
  have hs0 : s.val.cycleType.card=0:=by simp [s]
  rw [hs0] at hs
  rw [hc] at ht
  refine ⟨s,t,?_,?_⟩
  · unfold involutionFixedRV
    exact_mod_cast (show cycleProfile s.val 1=n by omega)
  · unfold involutionFixedRV
    exact_mod_cast (show cycleProfile t.val 1=n-2 by omega)

/-- Every actual sample carries positive weight, and the preceding two
distinct fixed-point counts cannot both equal their same mean.
Therefore the true centered variance is strictly positive. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedVariance_pos (n : ℕ) (hn : 2≤n) (u : ℝ) (hu : 0<u) :
    0 < involutionVariance n u (involutionFixedRV n) := by
  rcases involutionFixedRV_distinct_samples n hn with ⟨s,t,hs,ht⟩
  let a:=involutionExpectation n u (involutionFixedRV n)
  have hne : involutionFixedRV n s≠involutionFixedRV n t := by
    rw [hs,ht]
    exact_mod_cast (show n≠n-2 by omega)
  have hex : ∃ σ : WeightedInvolution (Fin n),involutionFixedRV n σ≠a := by
    by_cases hh : involutionFixedRV n s=a
    · exact ⟨t,fun ht=>hne (hh.trans ht.symm)⟩
    · exact ⟨s,hh⟩
  rcases hex with ⟨σ,hσ⟩
  unfold involutionVariance involutionExpectation
  change 0 < (∑ τ : WeightedInvolution (Fin n),involutionWeight u τ*
    (involutionFixedRV n τ-a)^2)/involutionWeightSum (Fin n) u
  apply div_pos _ (involutionWeightSum_pos _ u hu)
  apply Finset.sum_pos' (fun τ _=>mul_nonneg (pow_nonneg hu.le _) (sq_nonneg _))
  exact ⟨σ,mem_univ _,mul_pos (pow_pos hu _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hσ))⟩

/-- Strict increase, on all positive real u for every n≥2, from the
genuine positive centered variance and the real derivative criterion. Math Workspace anchor: h-3f841d64b33062ec -/
theorem involutionFixedMean_strictMono (n : ℕ) (hn : 2≤n) :
    StrictMonoOn (involutionFixedMean n) (Set.Ioi (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
  · intro u hu
    exact (involutionFixedMean_hasDerivAt n u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(involutionFixedMean_hasDerivAt n u hu).deriv]
    exact div_pos (involutionFixedVariance_pos n hn u hu) hu

end
end MathLibrary.AnalyticCombinatorics
