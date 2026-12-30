import MathLibrary.AnalyticCombinatorics.InvolutionMixedMoments
import Mathlib.Probability.Distributions.Poisson.Basic

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv ProbabilityTheory
open scoped Classical ENNReal NNReal
noncomputable section

/-- Actual product of the two unrestricted Mathlib Poisson PMFs. Math Workspace anchor: h-b2359699cf83691f -/
def twoPoissonWeight (rate₁ rate₂ : ℝ≥0) (p : ℕ×ℕ) : ℝ≥0∞ :=
  poissonPMF rate₁ p.1 * poissonPMF rate₂ p.2

/-- Math Workspace anchor: h-b2359699cf83691f -/
theorem twoPoissonWeight_sum (rate₁ rate₂ : ℝ≥0) : (∑' p : ℕ×ℕ,twoPoissonWeight rate₁ rate₂ p)=1 := by
  unfold twoPoissonWeight
  rw [ENNReal.tsum_prod (f:=fun f h=>poissonPMF rate₁ f*poissonPMF rate₂ h)]
  simp_rw [ENNReal.tsum_mul_left,PMF.tsum_coe,mul_one]
  exact PMF.tsum_coe _

/-- Genuine normalized PMF on the entire product ℕ², not a prior
restricted to the total-count constraint. Math Workspace anchor: h-b2359699cf83691f -/
def twoPoissonPMF (rate₁ rate₂ : ℝ≥0) : PMF (ℕ×ℕ) :=
  ⟨twoPoissonWeight rate₁ rate₂,by
    rw [←twoPoissonWeight_sum rate₁ rate₂]
    exact ENNReal.summable.hasSum⟩

/-- Unrestricted independence on arbitrary rectangular events:
marginalizing either coordinate also recovers its stated Poisson law. Math Workspace anchor: h-b2359699cf83691f -/
theorem twoPoisson_independent_rectangles (rate₁ rate₂ : ℝ≥0) (S T : Set ℕ) :
    (∑' p : ℕ×ℕ,if p.1∈S ∧ p.2∈T then twoPoissonPMF rate₁ rate₂ p else 0)=
      (∑' f : ℕ,if f∈S then poissonPMF rate₁ f else 0)*
      (∑' h : ℕ,if h∈T then poissonPMF rate₂ h else 0) := by
  have he (p : ℕ×ℕ) :
      (if p.1∈S ∧ p.2∈T then twoPoissonPMF rate₁ rate₂ p else 0)=
      (if p.1∈S then poissonPMF rate₁ p.1 else 0)*
      (if p.2∈T then poissonPMF rate₂ p.2 else 0) := by
    change (if p.1∈S ∧ p.2∈T then poissonPMF rate₁ p.1*poissonPMF rate₂ p.2 else 0)=_
    by_cases hs : p.1∈S <;> by_cases ht : p.2∈T <;> simp [hs,ht]
  simp_rw [he]
  rw [ENNReal.tsum_prod (f:=fun f h=>(if f∈S then poissonPMF rate₁ f else 0)*
    (if h∈T then poissonPMF rate₂ h else 0))]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

/-- Real atom probabilities from the actual product PMF with rates
ur and r²/2. Nonnegative reals include every positive real rate/weight. Math Workspace anchor: h-b2359699cf83691f -/
def involutionPoissonMass (u r : ℝ≥0) (p : ℕ×ℕ) : ℝ :=
  (twoPoissonPMF (u*r) (r^2/2) p).toReal

/-- Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionPoissonMass_formula (u r : ℝ≥0) (f h : ℕ) :
    involutionPoissonMass u r (f,h)=
      Real.exp (-(u:ℝ)*(r:ℝ)-(r:ℝ)^2/2)*
        ((u:ℝ)*(r:ℝ))^f*((r:ℝ)^2/2)^h/(f.factorial*h.factorial:ℝ) := by
  change (poissonPMF (u*r) f*poissonPMF (r^2/2) h).toReal=_
  rw [ENNReal.toReal_mul,←poissonPMFReal_ofReal_eq_poissonPMF,
    ←poissonPMFReal_ofReal_eq_poissonPMF,
    ENNReal.toReal_ofReal poissonPMFReal_nonneg,
    ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  simp only [poissonPMFReal,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,
    NNReal.coe_ofNat]
  rw [show -(u:ℝ)*(r:ℝ)-(r:ℝ)^2/2= -((u:ℝ)*(r:ℝ))+-((r:ℝ)^2/2) by ring,
    Real.exp_add]
  ring

/-- The actual conditioning event on the unrestricted product, with its
probability summed over the entire countable pair space. Math Workspace anchor: h-b2359699cf83691f -/
def involutionPoissonTotal (n : ℕ) (u r : ℝ≥0) : ℝ :=
  ∑' p : ℕ×ℕ,if p.1+2*p.2=n then involutionPoissonMass u r p else 0

/-- All actual pairs on the conditioning plane, with no missing or
duplicate points; its projection to the second coordinate is bijective. Math Workspace anchor: h-b2359699cf83691f -/
def involutionTotalPairs (n : ℕ) : Finset (ℕ×ℕ) :=
  (range (n/2+1)).image (fun h=>(n-2*h,h))

/-- Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionTotalPairs_iff (n : ℕ) (p : ℕ×ℕ) :
    p∈involutionTotalPairs n ↔ p.1+2*p.2=n := by
  rcases p with ⟨f,h⟩
  simp only [involutionTotalPairs,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,hf,rfl⟩
    omega
  · intro hs
    exact ⟨h,by omega,by omega,rfl⟩

/-- Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionPoissonTotal_finite (n : ℕ) (u r : ℝ≥0) :
    involutionPoissonTotal n u r =
      ∑ h∈range (n/2+1),involutionPoissonMass u r (n-2*h,h) := by
  unfold involutionPoissonTotal
  rw [tsum_eq_sum (s:=involutionTotalPairs n) (by
    intro p hp
    exact if_neg fun h=>hp ((involutionTotalPairs_iff n p).mpr h))]
  rw [Finset.sum_congr rfl (fun p hp=>if_pos ((involutionTotalPairs_iff n p).mp hp))]
  unfold involutionTotalPairs
  rw [Finset.sum_image (fun h _ k _ he=>congrArg Prod.snd he)]

/-- The common positive exponential/radial factor after restriction to
the true weighted total n. Math Workspace anchor: h-b2359699cf83691f -/
def involutionPoissonFactor (n : ℕ) (u r : ℝ≥0) : ℝ :=
  Real.exp (-(u:ℝ)*(r:ℝ)-(r:ℝ)^2/2)*(r:ℝ)^n/n.factorial

/-- Exact true atom factorization on the conditioning plane, in terms of
the actual involution fiber weight proved from the labelled permutations. Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionPoisson_factorization (n f h : ℕ) (u r : ℝ≥0)
    (hn : f+2*h=n) :
    involutionPoissonMass u r (f,h)=
      involutionPoissonFactor n u r*involutionPairWeight n h u := by
  have hf : n-2*h=f:=by omega
  rw [involutionPoissonMass_formula,involutionPoissonFactor,involutionPairWeight,hf,
    mul_pow,div_pow,←pow_mul,←hn]
  rw [pow_add]
  have hfac (j : ℕ) : (j.factorial:ℝ)≠0:=by positivity
  have hpow (j : ℕ) : (2:ℝ)^j≠0:=by positivity
  field_simp [hfac,hpow]

/-- Original exact conditioning-event probability, with the original
Z_n(u) normalizer from the genuine finite weighted involution sum. Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionPoissonTotal_formula (n : ℕ) (u r : ℝ≥0) :
    involutionPoissonTotal n u r =
      Real.exp (-(u:ℝ)*(r:ℝ)-(r:ℝ)^2/2)*(r:ℝ)^n*
        involutionZreal n u/(n.factorial:ℝ) := by
  rw [involutionPoissonTotal_finite]
  have he : (∑ h∈range (n/2+1),involutionPoissonMass u r (n-2*h,h)) =
      involutionPoissonFactor n u r*involutionZreal n u := by
    rw [involutionZreal_group,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    apply involutionPoisson_factorization
    have hk:=mem_range.mp hh
    omega
  rw [he,involutionPoissonFactor]
  ring

/-- The full true conditioning event is strictly positive for every
positive real weight and radial parameter, including n=0. Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionPoissonTotal_pos (n : ℕ) (u r : ℝ≥0) (hu : 0<u) (hr : 0<r) :
    0 < involutionPoissonTotal n u r := by
  rw [involutionPoissonTotal_formula]
  have hz : 0 < involutionZreal n u := by
    rw [←involutionWeightSum_fin]
    exact involutionWeightSum_pos _ _ (by exact_mod_cast hu)
  have hr' : 0<(r:ℝ):=by exact_mod_cast hr
  positivity

/-- Actual joint mass of fixed-point count and transposition count of the
weighted random labelled involution, using the true finite event law. Math Workspace anchor: h-b2359699cf83691f -/
def involutionCountMass (n : ℕ) (u : ℝ) (f h : ℕ) : ℝ :=
  involutionProbability u (fun σ : WeightedInvolution (Fin n)=>
    cycleProfile σ.val 1=f ∧ σ.val.cycleType.card=h)

/-- Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionCountMass_group (n : ℕ) (u : ℝ) (f h : ℕ) :
    involutionCountMass n u f h=
      (if f+2*h=n then involutionPairWeight n h u/involutionZreal n u else 0) := by
  unfold involutionCountMass involutionProbability involutionEventWeight
  rw [involutionWeightSum_fin]
  let P : WeightedInvolution (Fin n)→Prop:=fun σ=>
    cycleProfile σ.val 1=f ∧ σ.val.cycleType.card=h
  have he :
      (∑ σ : {σ : WeightedInvolution (Fin n)//P σ},involutionWeight u σ.val)=
      ∑ σ : WeightedInvolution (Fin n),involutionWeight u σ*
        (if P σ then 1 else 0) := by
    simp_rw [mul_ite,mul_one,mul_zero]
    rw [←Finset.sum_filter,Finset.sum_subtype (p:=P) _ (by intro σ; simp)]
  have hs :
      (∑ σ : {σ : WeightedInvolution (Fin n)//P σ},involutionWeight u σ.val)=
      ∑ k∈range (n/2+1),involutionPairWeight n k u*
        (if n-2*k=f ∧ k=h then 1 else 0) := by
    rw [he]
    exact involutionWeighted_profile_sum n u (fun j k=>if j=f ∧ k=h then 1 else 0)
  change (∑ σ : {σ : WeightedInvolution (Fin n)//P σ},involutionWeight u σ.val)/
    involutionZreal n u=_
  rw [hs]
  by_cases hvalid : f+2*h=n
  · rw [if_pos hvalid,Finset.sum_eq_single h]
    · rw [if_pos ⟨by omega,rfl⟩,mul_one]
    · intro k hk hne
      rw [if_neg (fun hh=>hne hh.2),mul_zero]
    · intro hn
      exact False.elim (hn (mem_range.mpr (by omega)))
  · rw [if_neg hvalid]
    have hz :
        (∑ k∈range (n/2+1),involutionPairWeight n k u*
          (if n-2*k=f ∧ k=h then 1 else 0))=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply mul_eq_zero_of_right
      apply if_neg
      intro he
      have hh:=mem_range.mp hk
      omega
    rw [hz,zero_div]

/-- Genuine pointwise conditional mass, from the full normalized
independent pair law restricted to A+2B=n. Math Workspace anchor: h-b2359699cf83691f -/
def involutionPoissonConditional (n : ℕ) (u r : ℝ≥0) (p : ℕ×ℕ) : ℝ :=
  if p.1+2*p.2=n then involutionPoissonMass u r p/involutionPoissonTotal n u r else 0

/-- Theorem 24.3, every atom of the conditional pair law equals that of
the true fixed-point/transposition count law, for arbitrary positive u,r.
The exact event probability and strict positivity were proved above. Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionPoisson_conditional_law (n : ℕ) (u r : ℝ≥0)
    (hu : 0<u) (hr : 0<r) (f h : ℕ) :
    involutionPoissonConditional n u r (f,h)=involutionCountMass n u f h := by
  rw [involutionPoissonConditional,involutionCountMass_group]
  change (if f+2*h=n then involutionPoissonMass u r (f,h)/involutionPoissonTotal n u r else 0)=_
  by_cases hn : f+2*h=n
  · rw [if_pos hn,if_pos hn,involutionPoisson_factorization n f h u r hn,
      involutionPoissonTotal_formula]
    have hf : involutionPoissonFactor n u r≠0 := by
      unfold involutionPoissonFactor
      have hr' : 0<(r:ℝ):=by exact_mod_cast hr
      positivity
    have hz : involutionZreal n u≠0 := by
      rw [←involutionWeightSum_fin]
      exact (involutionWeightSum_pos _ _ (by exact_mod_cast hu)).ne'
    have he : Real.exp (-(u:ℝ)*(r:ℝ)-(r:ℝ)^2/2)*(r:ℝ)^n*
        involutionZreal n u/(n.factorial:ℝ)=
      involutionPoissonFactor n u r*involutionZreal n u := by
      unfold involutionPoissonFactor
      ring
    rw [he]
    field_simp [hf,hz]
  · rw [if_neg hn,if_neg hn]

/-- In particular this is equality of distributions on all events, not
just equality of selected moments or unnormalized coefficients. Math Workspace anchor: h-b2359699cf83691f -/
theorem involutionPoisson_conditional_events (n : ℕ) (u r : ℝ≥0)
    (hu : 0<u) (hr : 0<r) (S : Set (ℕ×ℕ)) :
    (∑' p,if p∈S then involutionPoissonConditional n u r p else 0) =
      ∑' p,if p∈S then involutionCountMass n u p.1 p.2 else 0 := by
  apply tsum_congr
  rintro ⟨f,h⟩
  rw [involutionPoisson_conditional_law n u r hu hr f h]

end
end MathLibrary.AnalyticCombinatorics
