import MathLibrary.AnalyticCombinatorics.InvolutionDeletionWeighted
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Nat.Choose.Cast

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- Finite real expectation over all actual weighted involutions,
with no assumed distribution on the two numbers of cycles. Math Workspace anchor: h-6b21263e9593c2c1 -/
def involutionExpectation (n : ℕ) (u : ℝ)
    (g : WeightedInvolution (Fin n)→ℝ) : ℝ :=
  (∑ σ,involutionWeight u σ*g σ)/involutionWeightSum (Fin n) u

/-- Unnormalized weight of the h-transposition fiber, as given by its
actual previously proved cardinality. Math Workspace anchor: h-6b21263e9593c2c1 -/
def involutionPairWeight (n h : ℕ) (u : ℝ) : ℝ :=
  (n.factorial:ℝ)/((n-2*h).factorial * (2:ℝ)^h * h.factorial)*u^(n-2*h)

/-- Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionPairFiber_realCard (n h : ℕ) (hh : 2*h≤n) :
    ((involutionPairFiber n h).card:ℝ) =
      (n.factorial:ℝ)/((n-2*h).factorial * (2:ℝ)^h * h.factorial) := by
  have he := congrArg (fun k : ℕ=>(k:ℝ)) (involutionPairFiber_card_mul n h hh)
  push_cast at he
  exact (eq_div_iff (by positivity)).mpr he

/-- The joint finite weighted law of the real fixed-label count and
transposition count, grouped over actual fibers. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionWeighted_profile_sum (n : ℕ) (u : ℝ) (g : ℕ→ℕ→ℝ) :
    (∑ σ : WeightedInvolution (Fin n),
      involutionWeight u σ*g (cycleProfile σ.val 1) σ.val.cycleType.card)=
      ∑ h∈range (n/2+1),involutionPairWeight n h u*g (n-2*h) h := by
  calc
    _ = ∑ σ∈involutionPerms n,u^(cycleProfile σ 1)*g (cycleProfile σ 1) σ.cycleType.card := by
      rw [Finset.sum_subtype (p:=fun σ : Perm (Fin n)=>σ^2=1)
        (s:=involutionPerms n) (F:=inferInstanceAs (Fintype (WeightedInvolution (Fin n))))
        (by intro σ; simp [involutionPerms])]
      simp_rw [involutionWeight,cycleProfile_fixedPoints]
    _ = ∑ σ∈involutionPerms n,u^(n-2*σ.cycleType.card)*g (n-2*σ.cycleType.card) σ.cycleType.card := by
      apply Finset.sum_congr rfl
      intro σ hσ
      have hb:=involution_fixed_pair_balance n σ (Finset.mem_filter.mp hσ).2
      rw [show cycleProfile σ 1=n-2*σ.cycleType.card by omega]
    _ = _ := by
      rw [←Finset.sum_fiberwise_of_maps_to' (s:=involutionPerms n) (t:=range (n/2+1))
        (g:=fun σ=>σ.cycleType.card) (fun σ hσ=>mem_range.mpr (by
          have hb:=involution_fixed_pair_balance n σ (Finset.mem_filter.mp hσ).2
          change σ.cycleType.card<n/2+1
          omega)) (fun h=>u^(n-2*h)*g (n-2*h) h)]
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.sum_const,nsmul_eq_mul]
      change ((involutionPairFiber n h).card:ℝ)*(u^(n-2*h)*g (n-2*h) h)=_
      rw [involutionPairFiber_realCard n h (by have hh':=mem_range.mp hh; omega)]
      unfold involutionPairWeight
      ring

/-- The original normalizer agrees with the actual grouped mass sum. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionZreal_group (n : ℕ) (u : ℝ) :
    involutionZreal n u=∑ h∈range (n/2+1),involutionPairWeight n h u := by
  have h:=involutionWeighted_profile_sum n u (fun _ _=>1)
  simp only [mul_one] at h
  rw [←involutionWeightSum_fin]
  exact h

/-- Falling factorials of the actual fixed-point and transposition
counts, with the weight normalized over actual labelled permutations. Math Workspace anchor: h-6b21263e9593c2c1 -/
def involutionMixedMoment (n a b : ℕ) (u : ℝ) : ℝ :=
  involutionExpectation n u
    (fun σ=>(cycleProfile σ.val 1).descFactorial a *
      (σ.val.cycleType.card.descFactorial b:ℝ))

/-- Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionMixedMoment_group (n a b : ℕ) (u : ℝ) :
    involutionMixedMoment n a b u =
      (∑ h∈range (n/2+1),involutionPairWeight n h u*
        ((n-2*h).descFactorial a * (h.descFactorial b:ℝ)))/involutionZreal n u := by
  unfold involutionMixedMoment involutionExpectation
  rw [involutionWeightSum_fin]
  rw [involutionWeighted_profile_sum n u (fun f h=>(f.descFactorial a:ℝ)*(h.descFactorial b:ℝ))]

/-- Cast the standard exact integer falling-factorial cancellation into
the coefficient field. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involution_descFactorial_real (n k : ℕ) (hk : k≤n) :
    (n.descFactorial k:ℝ)=(n.factorial:ℝ)/(n-k).factorial := by
  have h:=congrArg (fun z : ℕ=>(z:ℝ)) (Nat.factorial_mul_descFactorial hk)
  push_cast at h
  exact (eq_div_iff (by positivity)).mpr (by simpa only [mul_comm] using h)

/-- For the original feasible orders the only nonzero summands are
exactly the translated feasible residual sizes. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionMixed_support (n a b : ℕ) (hab : a+2*b≤n) :
    (range ((n-a-2*b)/2+1)).image (fun k=>k+b)=
      (range (n/2+1)).filter (fun h=>a≤n-2*h ∧ b≤h) := by
  ext h
  simp only [mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · rintro ⟨hh,ha,hb⟩
    exact ⟨h-b,by omega,by omega⟩

/-- Once a singleton count or pair count is too small, the corresponding
falling factorial vanishes, without excluding any actual sample. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionMixed_term_zero (n a b h : ℕ) (u : ℝ)
    (hbad : ¬(a≤n-2*h ∧ b≤h)) :
    involutionPairWeight n h u*
        ((n-2*h).descFactorial a * (h.descFactorial b:ℝ))=0 := by
  by_cases ha : a≤n-2*h
  · have hb : h<b:=by omega
    rw [Nat.descFactorial_of_lt hb]
    simp
  · have ha' : n-2*h<a:=by omega
    rw [Nat.descFactorial_of_lt ha']
    simp

/-- True per-fiber cancellation after marking a ordered singletons and b
ordered transpositions. Factor 2^b reflects only the two orders of each
marked pair, not an extra factor for ordering distinct pairs. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionMixed_term_shift (n a b k : ℕ) (u : ℝ)
    (hab : a+2*b≤n) (hk : 2*k≤n-a-2*b) :
    involutionPairWeight n (k+b) u*
      ((n-2*(k+b)).descFactorial a * ((k+b).descFactorial b:ℝ)) =
    ((n.descFactorial (a+2*b):ℝ)/(2:ℝ)^b*u^a) *
      involutionPairWeight (n-a-2*b) k u := by
  have ha : a≤n-2*(k+b):=by omega
  have hb : b≤k+b:=by omega
  have h1 : n-2*(k+b)=a+(n-a-2*b-2*k):=by omega
  have h2 : n-2*(k+b)-a=n-a-2*b-2*k:=by omega
  have h3 : n-(a+2*b)=n-a-2*b:=by omega
  rw [involution_descFactorial_real _ _ ha,
    involution_descFactorial_real _ _ hb,involution_descFactorial_real _ _ hab]
  unfold involutionPairWeight
  rw [h2,h3,show k+b-b=k by omega,pow_add (2:ℝ) k b]
  have hp : u^(n-2*(k+b))=u^a*u^(n-a-2*b-2*k) := by rw [h1,pow_add]
  rw [hp]
  have hfac (j : ℕ) : (j.factorial:ℝ)≠0:=by positivity
  have hpow (j : ℕ) : (2:ℝ)^j≠0:=by positivity
  field_simp [hfac,hpow]

/-- Proposition 24.2, feasible orders: full positive-weight mixed
falling-factorial expectation over actual labelled involutions. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionMixedMoment_formula (n a b : ℕ) (u : ℝ)
    (hu : 0<u) (hab : a+2*b≤n) :
    involutionMixedMoment n a b u =
      (n.descFactorial (a+2*b):ℝ)/(2:ℝ)^b*
        (u^a*involutionZreal (n-a-2*b) u/involutionZreal n u) := by
  rw [involutionMixedMoment_group]
  have he :
      (∑ h∈range (n/2+1),involutionPairWeight n h u*
        ((n-2*h).descFactorial a*(h.descFactorial b:ℝ))) =
      ∑ h∈(range (n/2+1)).filter (fun h=>a≤n-2*h ∧ b≤h),
        involutionPairWeight n h u*((n-2*h).descFactorial a*(h.descFactorial b:ℝ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro h hh hnot
    apply involutionMixed_term_zero
    intro hg
    exact hnot (mem_filter.mpr ⟨hh,hg⟩)
  rw [he,←involutionMixed_support n a b hab,Finset.sum_image
    (fun k _ l _ h=>add_right_cancel h)]
  have hs :
      (∑ k∈range ((n-a-2*b)/2+1),involutionPairWeight n (k+b) u*
        ((n-2*(k+b)).descFactorial a*((k+b).descFactorial b:ℝ))) =
        ((n.descFactorial (a+2*b):ℝ)/(2:ℝ)^b*u^a)*
          involutionZreal (n-a-2*b) u := by
    rw [involutionZreal_group,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply involutionMixed_term_shift n a b k u hab
    have hh:=mem_range.mp hk
    omega
  rw [hs]
  have hz : 0 < involutionZreal n u := by
    rw [←involutionWeightSum_fin]
    exact involutionWeightSum_pos _ u hu
  field_simp [hz.ne']

/-- The entire impossible-order case, on every actual labelled sample:
not enough labels implies at least one marked-cycle factorial is zero. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involutionMixedMoment_overweight (n a b : ℕ) (u : ℝ)
    (hbad : n<a+2*b) :
    involutionMixedMoment n a b u=0 := by
  unfold involutionMixedMoment involutionExpectation
  have hz :
      (∑ σ : WeightedInvolution (Fin n),involutionWeight u σ*
        ((cycleProfile σ.val 1).descFactorial a*(σ.val.cycleType.card.descFactorial b:ℝ)))=0 := by
    apply Finset.sum_eq_zero
    intro σ _
    have hb:=involution_fixed_pair_balance n σ.val σ.prop
    by_cases ha : a≤cycleProfile σ.val 1
    · have hlt : σ.val.cycleType.card<b:=by omega
      rw [Nat.descFactorial_of_lt hlt]
      simp
    · have hlt : cycleProfile σ.val 1<a:=by omega
      rw [Nat.descFactorial_of_lt hlt]
      simp
  rw [hz,zero_div]

/-- The two individual expectation formulas are the first mixed moments
of the same genuine finite sample law. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involution_fixed_mean (n : ℕ) (hn : 1≤n) (u : ℝ) (hu : 0<u) :
    involutionExpectation n u (fun σ=>(cycleProfile σ.val 1:ℝ)) =
      n*u*involutionZreal (n-1) u/involutionZreal n u := by
  have h:=involutionMixedMoment_formula n 1 0 u hu (by omega)
  simp only [involutionMixedMoment,Nat.descFactorial_one,Nat.descFactorial_zero,
    Nat.cast_one,mul_one,mul_zero,add_zero,Nat.sub_zero,pow_zero,div_one,pow_one] at h
  rw [h]
  ring

/-- Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involution_pair_mean (n : ℕ) (hn : 2≤n) (u : ℝ) (hu : 0<u) :
    involutionExpectation n u (fun σ=>(σ.val.cycleType.card:ℝ)) =
      (n.choose 2:ℝ)*involutionZreal (n-2) u/involutionZreal n u := by
  have h:=involutionMixedMoment_formula n 0 1 u hu (by omega)
  simp only [involutionMixedMoment,Nat.descFactorial_zero,Nat.descFactorial_one,
    Nat.cast_one,one_mul,mul_one,zero_add,Nat.sub_zero,pow_zero,pow_one,
    Nat.cast_descFactorial_two] at h
  rw [h,Nat.cast_choose_two]
  ring

/-- Independent check of the deterministic total-count constraint at
expectation level. Math Workspace anchor: h-6b21263e9593c2c1 -/
theorem involution_mean_balance (n : ℕ) (u : ℝ) (hu : 0<u) :
    involutionExpectation n u (fun σ=>(cycleProfile σ.val 1:ℝ)) +
      2*involutionExpectation n u (fun σ=>(σ.val.cycleType.card:ℝ))=n := by
  unfold involutionExpectation
  rw [mul_div,Finset.mul_sum,←add_div,←Finset.sum_add_distrib]
  have he :
      (∑ σ : WeightedInvolution (Fin n),
        ((involutionWeight u σ * (cycleProfile σ.val 1:ℝ))+
          2*(involutionWeight u σ*(σ.val.cycleType.card:ℝ)))) =
      (n:ℝ)*involutionWeightSum (Fin n) u := by
    unfold involutionWeightSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have hc:=congrArg (fun k : ℕ=>(k:ℝ)) (involution_fixed_pair_balance n σ.val σ.prop)
    push_cast at hc
    rw [←hc]
    ring
  rw [he,mul_div_cancel_right₀ _ (involutionWeightSum_pos _ u hu).ne']

end
end MathLibrary.AnalyticCombinatorics
