import MathLibrary.AnalyticCombinatorics.CycleMarkedEGF
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- The actual labelled involutions, including the identity. Math Workspace anchor: h-1e91fb4314d8c762 -/
def involutionPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  univ.filter (fun σ=>σ^2=1)

/-- The actual nontrivial cycles of an involution are all transpositions.
Use Mathlib's prime-order cycle theorem, rather than reproving it. Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involution_cycleType (n : ℕ) (σ : Perm (Fin n)) (hσ : σ^2=1) :
    σ.cycleType=Multiset.replicate σ.cycleType.card 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Perm.cycleType_of_pow_prime_eq_one hσ

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involution_cycleType_iff (n : ℕ) (σ : Perm (Fin n)) (h : ℕ) :
    σ^2=1 ∧ σ.cycleType.card=h ↔ σ.cycleType=Multiset.replicate h 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hi,hc⟩
    rw [involution_cycleType n σ hi,hc]
  · intro he
    refine ⟨Perm.pow_prime_eq_one_iff.mpr ?_,?_⟩
    · intro j hj
      rw [he] at hj
      exact Multiset.eq_of_mem_replicate hj
    · rw [he,Multiset.card_replicate]

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involution_fixed_pair_balance (n : ℕ) (σ : Perm (Fin n)) (hσ : σ^2=1) :
    cycleProfile σ 1+2*σ.cycleType.card=n := by
  have htype := involution_cycleType n σ hσ
  have hs : σ.cycleType.sum=2*σ.cycleType.card := by
    conv_lhs => rw [htype]
    rw [Multiset.sum_replicate,nsmul_eq_mul,mul_comm]
    rfl
  have hle := σ.sum_cycleType_le
  rw [hs,Fintype.card_fin] at hle
  rw [cycleProfile_fixedPoints,Perm.card_fixedPoints,hs,Fintype.card_fin]
  omega

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involution_profile_support (n : ℕ) (σ : Perm (Fin n)) :
    σ^2=1 ↔ ∀ j∈(cycleProfile σ).support,j=1∨j=2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hσ j hj
    have hm : j∈fullCycleType σ := Multiset.count_pos.mp (Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp hj))
    rw [fullCycleType_decomposition,involution_cycleType n σ hσ] at hm
    rcases Multiset.mem_add.mp hm with h|h
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
  · intro h
    apply Perm.pow_prime_eq_one_iff.mpr
    intro j hj
    have hm : j∈fullCycleType σ := by
      rw [fullCycleType_decomposition]
      exact Multiset.mem_add.mpr (Or.inl hj)
    have hsup : j∈(cycleProfile σ).support :=
      Finsupp.mem_support_iff.mpr ((Multiset.count_pos.mpr hm).ne')
    have hge := Perm.two_le_of_mem_cycleType hj
    exact (h j hsup).resolve_left (by omega)

/-- Actual fiber of those involutions with exactly h disjoint transpositions. Math Workspace anchor: h-1e91fb4314d8c762 -/
def involutionPairFiber (n h : ℕ) : Finset (Perm (Fin n)) :=
  (involutionPerms n).filter (fun σ=>σ.cycleType.card=h)

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionPairFiber_type (n h : ℕ) :
    involutionPairFiber n h=univ.filter (fun σ : Perm (Fin n)=>σ.cycleType=Multiset.replicate h 2) := by
  ext σ
  simp only [involutionPairFiber,involutionPerms,mem_filter,mem_univ,true_and]
  exact involution_cycleType_iff n σ h

/-- Mathlib's exact type cardinality specialized to h disjoint pairs, with
the missing singleton factorial retained. Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionPairFiber_card_mul (n h : ℕ) (hh : 2*h≤n) :
    (involutionPairFiber n h).card*((n-2*h).factorial*2^h*h.factorial)=n.factorial := by
  rw [involutionPairFiber_type]
  let p := Multiset.replicate h (2:ℕ)
  have hp : p.sum=2*h := by simp [p,Multiset.sum_replicate,mul_comm]
  have hprod : p.prod=2^h := by simp [p,Multiset.prod_replicate]
  have hpFact : ∏ i∈p.toFinset,(p.count i).factorial=h.factorial := by
    have hs : p.toFinset⊆{2} := by
      intro j hj
      exact mem_singleton.mpr (Multiset.eq_of_mem_replicate (Multiset.mem_toFinset.mp hj))
    rw [Finset.prod_subset hs (by
      intro i hi hni
      have hz : p.count i=0 := Multiset.count_eq_zero.mpr (fun hm=>hni (Multiset.mem_toFinset.mpr hm))
      simp [hz])]
    simp [p]
  have hc := Perm.card_of_cycleType_mul_eq (Fin n) p
  have hgood : p.sum≤Fintype.card (Fin n) ∧ ∀ j ∈ p,2≤j := by
    refine ⟨by simpa [hp] using hh,?_⟩
    intro j hj
    have hj2 : j=2 := Multiset.eq_of_mem_replicate hj
    omega
  rw [if_pos hgood,Fintype.card_fin,hp,hprod,hpFact] at hc
  exact hc

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionPairFiber_card_real_formula (n h : ℕ) (hh : 2*h≤n) :
    ((involutionPairFiber n h).card:ℚ)=
      (n.factorial:ℚ)/((n-2*h).factorial*2^h*h.factorial:ℚ) := by
  have he := congrArg (fun k : ℕ=>(k:ℚ)) (involutionPairFiber_card_mul n h hh)
  push_cast at he
  apply (eq_div_iff (by positivity : ((n-2*h).factorial*2^h*h.factorial:ℚ)≠0)).mpr
  exact he

/-- Z_n(u) is the true weighted polynomial over the symbolic coefficient
ring ℚ[u], not a sequence defined by the desired recurrence. Math Workspace anchor: h-1e91fb4314d8c762 -/
def involutionZ (n : ℕ) : Polynomial ℚ :=
  ∑ σ∈involutionPerms n,Polynomial.X^(cycleProfile σ 1)

/-- Exact original factorial polynomial formula, writing f=n−2h with
h in the actual feasible range. Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionZ_factorial_formula (n : ℕ) :
    involutionZ n=∑ h∈range (n/2+1),Polynomial.C
      ((n.factorial:ℚ)/((n-2*h).factorial*2^h*h.factorial:ℚ))*Polynomial.X^(n-2*h) := by
  unfold involutionZ
  have he : (∑ σ∈involutionPerms n,(Polynomial.X : Polynomial ℚ)^(cycleProfile σ 1))=
      ∑ σ∈involutionPerms n,Polynomial.X^(n-2*σ.cycleType.card) := by
    apply sum_congr rfl
    intro σ hσ
    have hb := involution_fixed_pair_balance n σ (mem_filter.mp hσ).2
    rw [show cycleProfile σ 1=n-2*σ.cycleType.card by omega]
  rw [he,←sum_fiberwise_of_maps_to' (s:=involutionPerms n) (t:=range (n/2+1))
    (g:=fun σ=>σ.cycleType.card) (fun σ hσ=>mem_range.mpr (by
    have hb := involution_fixed_pair_balance n σ (mem_filter.mp hσ).2
    change σ.cycleType.card<n/2+1
    omega)) (fun h : ℕ=>(Polynomial.X : Polynomial ℚ)^(n-2*h))]
  apply sum_congr rfl
  intro h hh
  have hh' : 2*h≤n := by have ht:=mem_range.mp hh; omega
  rw [sum_const,nsmul_eq_mul]
  change ((involutionPairFiber n h).card:Polynomial ℚ)*Polynomial.X^(n-2*h)=_
  rw [←map_natCast Polynomial.C,involutionPairFiber_card_real_formula n h hh']

/-- Marker substitution at length 1=u, length 2=1, and every other
length zero. Keeps the actual symbolic variable, not one chosen value. Math Workspace anchor: h-1e91fb4314d8c762 -/
def involutionMarker : MvPolynomial ℕ ℚ→+*Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j=>if j=1 then Polynomial.X else if j=2 then 1 else 0)

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionMarker_monomial (m : ℕ→₀ℕ) (a : ℚ) :
    involutionMarker (MvPolynomial.monomial m a)=
      if ∀ j∈m.support,j=1∨j=2 then Polynomial.C a*Polynomial.X^(m 1) else 0 := by
  rw [involutionMarker,MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
  by_cases h : ∀ j∈m.support,j=1∨j=2
  · rw [if_pos h]
    congr 1
    by_cases h1 : 1∈m.support
    · rw [Finset.prod_eq_single 1]
      · simp
      · intro j hj hj1
        have hj2 := (h j hj).resolve_left hj1
        simp [hj2]
      · exact fun hh=>(hh h1).elim
    · have hz : m 1=0 := Finsupp.notMem_support_iff.mp h1
      rw [hz,pow_zero]
      apply prod_eq_one
      intro j hj
      have hn : j≠1 := fun he=>h1 (he ▸ hj)
      have hj2 := (h j hj).resolve_left hn
      simp [hj2]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j,hj,hj1,hj2⟩:=h
    have hz : (∏ i∈m.support,(if i=1 then (Polynomial.X : Polynomial ℚ) else if i=2 then 1 else 0)^(m i))=0 := by
      apply prod_eq_zero hj
      rw [if_neg hj1,if_neg hj2,zero_pow (Finsupp.mem_support_iff.mp hj)]
    rw [hz,mul_zero]

/-- True formal EGF with polynomial coefficients. Math Workspace anchor: h-1e91fb4314d8c762 -/
def involutionEGF : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk (fun n=>Polynomial.C (1/(n.factorial:ℚ))*involutionZ n)

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGF_coeff (n : ℕ) :
    PowerSeries.coeff n involutionEGF=Polynomial.C (1/(n.factorial:ℚ))*involutionZ n :=
  PowerSeries.coeff_mk _ _

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGF_map_marked : cycleMarkedSeries.map involutionMarker=involutionEGF := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,cycleMarkedSeries,PowerSeries.coeff_mk,cycleMarkedPolynomial,
    map_sum,involutionEGF_coeff,involutionZ,mul_sum]
  simp_rw [involutionMarker_monomial,←involution_profile_support]
  rw [←sum_filter]
  rfl

/-- The precise symbolic exponent u z+z²/2. Math Workspace anchor: h-1e91fb4314d8c762 -/
def involutionEGFArgument : PowerSeries (Polynomial ℚ) :=
  PowerSeries.C Polynomial.X*PowerSeries.X+
    PowerSeries.C (Polynomial.C (1/2:ℚ))*PowerSeries.X^2

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGFArgument_coeff (n : ℕ) :
    PowerSeries.coeff n involutionEGFArgument=
      if n=1 then Polynomial.X else if n=2 then Polynomial.C (1/2:ℚ) else 0 := by
  unfold involutionEGFArgument
  rw [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,PowerSeries.coeff_X]
  by_cases h : n=1
  · subst n; norm_num
  · by_cases h2 : n=2
    · subst n; norm_num
    · simp [h,h2]

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGFArgument_map_marked :
    cycleMarkedArgument.map involutionMarker=involutionEGFArgument := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,cycleMarkedArgument_coeff,involutionEGFArgument_coeff]
  by_cases hz : n=0
  · subst n; simp
  rw [if_neg hz,map_mul,involutionMarker,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  by_cases h1 : n=1
  · subst n; simp
  · by_cases h2 : n=2
    · subst n; norm_num
    · simp [h1,h2]

/-- Actual polynomial coefficient EGF from the general genuine marked
cycles result: exp(u z+z²/2). Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGF_exponential :
    involutionEGF=(PowerSeries.exp (Polynomial ℚ)).subst involutionEGFArgument := by
  have h := congrArg (PowerSeries.map involutionMarker) cycleMarked_exponential
  rw [involutionEGF_map_marked] at h
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero cycleMarkedArgument_constant_zero
  have hm := PowerSeries.map_subst hs (h:=involutionMarker) (PowerSeries.exp (MvPolynomial ℕ ℚ))
  change PowerSeries.map involutionMarker ((PowerSeries.exp (MvPolynomial ℕ ℚ)).subst cycleMarkedArgument)=
    ((PowerSeries.exp (MvPolynomial ℕ ℚ)).map involutionMarker).subst (cycleMarkedArgument.map involutionMarker) at hm
  rw [hm,PowerSeries.map_exp,involutionEGFArgument_map_marked] at h
  exact h

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGFArgument_constant_zero : involutionEGFArgument.constantCoeff=0 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff,involutionEGFArgument_coeff]
  simp

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGFArgument_derivative :
    PowerSeries.derivative (Polynomial ℚ) involutionEGFArgument=
      PowerSeries.C Polynomial.X+PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,involutionEGFArgument_coeff,map_add,PowerSeries.coeff_C,PowerSeries.coeff_X]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      norm_num
      rw [show (2:Polynomial ℚ)=Polynomial.C 2 by exact (map_ofNat Polynomial.C 2).symm,←map_mul]
      norm_num
    | succ n => simp

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionEGF_derivative :
    PowerSeries.derivative (Polynomial ℚ) involutionEGF=
      (PowerSeries.C Polynomial.X+PowerSeries.X)*involutionEGF := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero involutionEGFArgument_constant_zero
  have h := congrArg (PowerSeries.derivative (Polynomial ℚ)) involutionEGF_exponential
  rw [PowerSeries.derivative_subst _ hs,PowerSeries.derivative_exp,
    involutionEGFArgument_derivative,←involutionEGF_exponential,mul_comm] at h
  exact h

/-- Exact original initial conditions, independently from the recurrence. Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionZ_zero : involutionZ 0=1 := by
  rw [involutionZ_factorial_formula]
  norm_num

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionZ_one : involutionZ 1=Polynomial.X := by
  rw [involutionZ_factorial_formula]
  norm_num

/-- The polynomial recurrence on the actual Z_n, deduced from the true
formal EGF via the coefficient and factorial identities. Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionZ_recurrence (n : ℕ) :
    involutionZ (n+2)=Polynomial.X*involutionZ (n+1)+((n+1:ℕ):Polynomial ℚ)*involutionZ n := by
  have h := congrArg (PowerSeries.coeff (n+1)) involutionEGF_derivative
  rw [PowerSeries.coeff_derivative,add_mul,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul] at h
  simp only [involutionEGF_coeff] at h
  let c (k : ℕ) := Polynomial.C (1/(k.factorial:ℚ))
  have hL : c (n+2)*((n+2:ℕ):Polynomial ℚ)=c (n+1) := by
    unfold c
    rw [←map_natCast Polynomial.C,←map_mul]
    congr 1
    rw [Nat.factorial_succ,Nat.cast_mul]
    field_simp
  have hR : c (n+1)*((n+1:ℕ):Polynomial ℚ)=c n := by
    unfold c
    rw [←map_natCast Polynomial.C,←map_mul]
    congr 1
    rw [Nat.factorial_succ,Nat.cast_mul]
    field_simp
  have h' : (c (n+2)*involutionZ (n+2))*((n+2:ℕ):Polynomial ℚ)=
      Polynomial.X*(c (n+1)*involutionZ (n+1))+c n*involutionZ n := by
    simpa only [c,Nat.cast_succ] using h
  apply mul_left_cancel₀ (show c (n+1)≠0 by
    unfold c
    exact Polynomial.C_ne_zero.mpr (by positivity))
  calc
    _ = (c (n+2)*involutionZ (n+2))*((n+2:ℕ):Polynomial ℚ) := by rw [←hL]; ring
    _ = _ := h'
    _ = _ := by rw [←hR]; ring

/-- Math Workspace anchor: h-1e91fb4314d8c762 -/
theorem involutionZ_four : involutionZ 4=Polynomial.X^4+6*Polynomial.X^2+3 := by
  rw [involutionZ_recurrence 2,involutionZ_recurrence 1,involutionZ_recurrence 0,
    involutionZ_zero,involutionZ_one]
  ring

end
end MathLibrary.AnalyticCombinatorics
