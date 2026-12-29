import MathLibrary.AnalyticCombinatorics.FullCycleType
import MathLibrary.AnalyticCombinatorics.LabelledBlocks
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv
open scoped Classical

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleProfileWeight_add (m t : ℕ →₀ ℕ) :
    cycleProfileWeight (m+t) = cycleProfileWeight m+cycleProfileWeight t := by
  change (m+t).sum (fun j k => j*k) = m.sum (fun j k => j*k) + t.sum (fun j k => j*k)
  exact Finsupp.sum_add_index' (fun j => mul_zero j) (fun j a b => mul_add j a b)

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleProfileWeight_single (j : ℕ) :
    cycleProfileWeight (Finsupp.single j 1) = j := by
  change (Finsupp.single j 1).sum (fun a k => a*k) = _
  rw [Finsupp.sum_single_index (mul_zero j),mul_one]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleProfileWeight_remove (m : ℕ →₀ ℕ) (j : ℕ) (hj : 0 < m j) :
    cycleProfileWeight (m-Finsupp.single j 1) + j = cycleProfileWeight m := by
  calc
    _ = cycleProfileWeight (m-Finsupp.single j 1) + cycleProfileWeight (Finsupp.single j 1) := by rw [cycleProfileWeight_single]
    _ = _ := by rw [← cycleProfileWeight_add,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleProfileDenominator_remove (m : ℕ →₀ ℕ) (j : ℕ) (hj : 0 < m j) :
    cycleProfileDenominator m =
      (j*m j)*cycleProfileDenominator (m-Finsupp.single j 1) := by
  let a := m-Finsupp.single j 1
  have hjs : j ∈ m.support := Finsupp.mem_support_iff.mpr (ne_of_gt hj)
  have ha : a.support ⊆ m.support := Finsupp.support_tsub
  have hden : cycleProfileDenominator a =
      ∏ i ∈ m.support, i^(a i)*(a i).factorial := by
    change a.prod (fun i k => i^k*k.factorial) = _
    exact Finsupp.prod_of_support_subset a ha _ (by intro i _; simp)
  have hother : (∏ i ∈ m.support.erase j, i^(m i)*(m i).factorial) =
      ∏ i ∈ m.support.erase j, i^(a i)*(a i).factorial := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne := (mem_erase.mp hi).1
    have he : a i=m i := by
      simp [a,Finsupp.tsub_apply,Finsupp.single_eq_of_ne hne]
    rw [he]
  have hja : m j = a j+1 := by
    change m j = ((m-Finsupp.single j 1 : ℕ →₀ ℕ) j)+1
    rw [Finsupp.tsub_apply,Finsupp.single_eq_same]
    omega
  change cycleProfileDenominator m = (j*m j)*cycleProfileDenominator a
  rw [hden,cycleProfileDenominator,
    ← Finset.prod_erase_mul _ (fun i => i^(m i)*(m i).factorial) hjs,
    ← Finset.prod_erase_mul _ (fun i => i^(a i)*(a i).factorial) hjs,
    hother,hja,pow_succ,Nat.factorial_succ]
  ring

/-- Probability of the actual complete cycle-profile fiber in the finite
uniform permutation sample space. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
noncomputable def normalizedCycleProfile (n : ℕ) (m : ℕ →₀ ℕ) : ℚ :=
  (cycleProfileCard n m : ℚ)/(n.factorial : ℚ)

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem normalizedCycleProfile_exact (n : ℕ) (m : ℕ →₀ ℕ) (hm : m 0=0) :
    normalizedCycleProfile n m =
      if cycleProfileWeight m=n then (cycleProfileDenominator m:ℚ)⁻¹ else 0 :=
  cycleProfileCard_normalized n m hm

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem normalizedCycleProfile_zero_length (n : ℕ) (m : ℕ →₀ ℕ) (hm : m 0≠0) :
    normalizedCycleProfile n m=0 := by
  rw [normalizedCycleProfile,cycleProfile_card_zero_length n m hm,Nat.cast_zero,zero_div]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem normalizedCycleProfile_zero_weight (n : ℕ) (m : ℕ →₀ ℕ)
    (h : cycleProfileWeight m≠n) : normalizedCycleProfile n m=0 := by
  by_cases h0 : m 0=0
  · rw [normalizedCycleProfile_exact n m h0,if_neg h]
  · exact normalizedCycleProfile_zero_length n m h0

/-- Removing one j-cycle changes the normalized actual fiber by exactly
the factor j*m_j. This is derived from the actual full-profile formula. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
theorem normalizedCycleProfile_remove (n j : ℕ) (hjn : j≤n) (hj0 : 0<j)
    (m : ℕ →₀ ℕ) (hj : 0<m j) :
    normalizedCycleProfile (n-j) (m-Finsupp.single j 1) =
      ((j*m j:ℕ):ℚ)*normalizedCycleProfile n m := by
  let a := m-Finsupp.single j 1
  have ha0 : a 0=m 0 := by
    simp [a,Finsupp.tsub_apply,Finsupp.single_eq_of_ne (ne_of_lt hj0)]
  change normalizedCycleProfile (n-j) a = _
  by_cases hm0 : m 0=0
  · have ha0' : a 0=0 := ha0.trans hm0
    have hw : cycleProfileWeight a+j=cycleProfileWeight m := cycleProfileWeight_remove m j hj
    rw [normalizedCycleProfile_exact _ _ ha0',normalizedCycleProfile_exact _ _ hm0]
    by_cases hw' : cycleProfileWeight m=n
    · have haW : cycleProfileWeight a=n-j := by omega
      rw [if_pos haW,if_pos hw']
      have hden : cycleProfileDenominator m =
          (j*m j)*cycleProfileDenominator a := cycleProfileDenominator_remove m j hj
      rw [hden,Nat.cast_mul]
      have hpos : 0 < cycleProfileDenominator a := by
        rw [cycleProfileDenominator_multiset]
        exact fullCycleTypeDenominator_pos _ (cycleProfileMultiset_positive _ ha0')
      have hjm : (((j*m j):ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
        (ne_of_gt hj0) (ne_of_gt hj))
      have hda : (cycleProfileDenominator a:ℚ)≠0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
      field_simp
      push_cast
      ring
    · have haW : cycleProfileWeight a≠n-j := by omega
      rw [if_neg haW,if_neg hw',mul_zero]
  · rw [normalizedCycleProfile_zero_length n m hm0,
      normalizedCycleProfile_zero_length _ a (by rwa [ha0]),mul_zero]

/-- Actual probability generating polynomial with one independent variable
for each positive cycle length and one monomial for each actual permutation. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
noncomputable def cycleMarkedPolynomial (n : ℕ) : MvPolynomial ℕ ℚ :=
  ∑ σ : Equiv.Perm (Fin n),
    MvPolynomial.monomial (cycleProfile σ) (1/(n.factorial:ℚ))

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleProfile_support_range (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (cycleProfile σ).support ⊆ Icc 1 n := by
  intro j hj
  have hp : 0 < cycleProfile σ j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hj0 : 0 < j := by
    by_contra h
    have he : j=0 := by omega
    subst j
    rw [cycleProfile_zero_index] at hp
    omega
  have hle : j*cycleProfile σ j ≤ cycleProfileWeight (cycleProfile σ) := by
    unfold cycleProfileWeight
    exact Finset.single_le_sum (f := fun i => i*cycleProfile σ i) (fun _ _ => Nat.zero_le _) hj
  rw [cycleProfileWeight_actual,Fintype.card_fin] at hle
  have hle' : j ≤ j*cycleProfile σ j :=
    le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  exact mem_Icc.mpr ⟨by omega,hle'.trans hle⟩

/-- Explicit original product of markers, with all impossible lengths
excluded by a proved support bound, not a cutoff assumption. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
theorem cycleMarkedPolynomial_product (n : ℕ) :
    cycleMarkedPolynomial n =
      MvPolynomial.C (1/(n.factorial:ℚ)) *
        ∑ σ : Equiv.Perm (Fin n), ∏ j ∈ Icc 1 n, (MvPolynomial.X j)^(cycleProfile σ j) := by
  unfold cycleMarkedPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [MvPolynomial.monomial_eq]
  congr 1
  exact Finsupp.prod_of_support_subset _ (cycleProfile_support_range n σ) _ (fun j _ => by simp)

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedPolynomial_coeff (n : ℕ) (m : ℕ →₀ ℕ) :
    (cycleMarkedPolynomial n).coeff m = normalizedCycleProfile n m := by
  unfold cycleMarkedPolynomial
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,normalizedCycleProfile,cycleProfileCard,div_eq_mul_inv,one_mul]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
noncomputable def cycleMarkedSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk cycleMarkedPolynomial

/-- True formal sum of u_j z^j/j for positive j, in a ring with all
independent length variables. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
noncomputable def cycleMarkedArgument : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk (fun j => if j=0 then 0 else
    MvPolynomial.C ((j:ℚ)⁻¹) * MvPolynomial.X j)

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedSeries_coeff (n : ℕ) (m : ℕ →₀ ℕ) :
    (PowerSeries.coeff n cycleMarkedSeries).coeff m = normalizedCycleProfile n m := by
  rw [cycleMarkedSeries,PowerSeries.coeff_mk,cycleMarkedPolynomial_coeff]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedArgument_coeff (j : ℕ) :
    PowerSeries.coeff j cycleMarkedArgument = if j=0 then 0 else
      MvPolynomial.C ((j:ℚ)⁻¹) * MvPolynomial.X j := by
  simp [cycleMarkedArgument]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedArgument_constant_zero : cycleMarkedArgument.constantCoeff=0 := by
  simp [cycleMarkedArgument]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedArgument_derivative (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedArgument) =
      MvPolynomial.X (n+1) := by
  rw [PowerSeries.coeff_derivative,cycleMarkedArgument,PowerSeries.coeff_mk,if_neg (by omega)]
  have hn : ((n+1:ℕ):ℚ) ≠ 0 := by positivity
  rw [← Nat.cast_succ,← map_natCast MvPolynomial.C (n+1),mul_right_comm,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleProfileWeight_range (m : ℕ →₀ ℕ) (n : ℕ)
    (hn : cycleProfileWeight m=n+1) :
    ∑ i ∈ range (n+1), (i+1)*m (i+1) = n+1 := by
  have hs : m.support ⊆ range (n+2) := by
    intro j hj
    have hjm : 0<m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : j*m j ≤ cycleProfileWeight m := by
      unfold cycleProfileWeight
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (i*m i)) hj
    have hle' : j ≤ j*m j := by
      exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hjm))
    exact mem_range.mpr (by omega)
  have he : cycleProfileWeight m = ∑ j ∈ range (n+2), j*m j := by
    unfold cycleProfileWeight
    exact Finset.sum_subset hs (fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj,mul_zero])
  rw [Finset.sum_range_succ',zero_mul,add_zero] at he
  rw [← he,hn]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedSeries_ode (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedSeries) =
      PowerSeries.coeff n ((PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedArgument) *
        cycleMarkedSeries) := by
  apply MvPolynomial.ext
  intro m
  rw [PowerSeries.coeff_derivative, ← Nat.cast_succ,← map_natCast MvPolynomial.C (n+1),
    mul_comm, MvPolynomial.coeff_C_mul,cycleMarkedSeries_coeff,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,MvPolynomial.coeff_sum]
  simp_rw [cycleMarkedArgument_derivative,MvPolynomial.coeff_X_mul',cycleMarkedSeries_coeff]
  have hterm (i : ℕ) (hi : i ∈ range (n+1)) :
      (if i+1 ∈ m.support then normalizedCycleProfile (n-i) (m-Finsupp.single (i+1) 1) else 0) =
        (((i+1)*m (i+1):ℕ):ℚ)*normalizedCycleProfile (n+1) m := by
    by_cases hs : i+1 ∈ m.support
    · rw [if_pos hs]
      have hi' := mem_range.mp hi
      rw [← show n+1-(i+1)=n-i by omega]
      exact normalizedCycleProfile_remove _ _ (by omega) (by omega) m
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))
    · rw [if_neg hs,Finsupp.notMem_support_iff.mp hs,mul_zero,Nat.cast_zero,zero_mul]
  rw [Finset.sum_congr rfl hterm,← Finset.sum_mul,← Nat.cast_sum]
  by_cases h0 : m 0=0
  · by_cases hw : cycleProfileWeight m=n+1
    · rw [cycleProfileWeight_range m n hw]
    · rw [normalizedCycleProfile_zero_weight _ _ hw,mul_zero,mul_zero]
  · rw [normalizedCycleProfile_zero_length _ _ h0,mul_zero,mul_zero]


/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedSeries_derivative_eq :
    PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedSeries =
      (PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedArgument) * cycleMarkedSeries :=
  PowerSeries.ext cycleMarkedSeries_ode

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleProfile_empty (σ : Equiv.Perm (Fin 0)) : cycleProfile σ=0 := by
  apply Finsupp.ext
  intro j
  rw [Finsupp.zero_apply]
  by_contra h
  have hpos : 0 < cycleProfile σ j := Nat.pos_of_ne_zero h
  have hj : 0 < j := by
    by_contra hn
    have hj0 : j=0 := by omega
    subst j
    rw [cycleProfile_zero_index] at hpos
    omega
  have hmem : j ∈ (cycleProfile σ).support := Finsupp.mem_support_iff.mpr h
  have hle : j*cycleProfile σ j ≤ cycleProfileWeight (cycleProfile σ) := by
    unfold cycleProfileWeight
    exact Finset.single_le_sum (f := fun i => i*cycleProfile σ i) (fun _ _ => Nat.zero_le _) hmem
  rw [cycleProfileWeight_actual,Fintype.card_fin] at hle
  exact (Nat.not_lt_zero 0) (lt_of_lt_of_le (Nat.mul_pos hj hpos) hle)

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedSeries_constant : cycleMarkedSeries.constantCoeff=1 := by
  rw [cycleMarkedSeries,PowerSeries.constantCoeff_mk,cycleMarkedPolynomial]
  simp only [cycleProfile_empty,Nat.factorial_zero,Nat.cast_one,div_one,MvPolynomial.monomial_zero',
    MvPolynomial.C_1,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  simp

/-- The formal exponential substituted at the actual marked argument. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
noncomputable def cycleMarkedExp : PowerSeries (MvPolynomial ℕ ℚ) :=
  (PowerSeries.exp (MvPolynomial ℕ ℚ)).subst cycleMarkedArgument

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedExp_constant : cycleMarkedExp.constantCoeff=1 := by
  have hs : PowerSeries.HasSubst cycleMarkedArgument :=
    PowerSeries.HasSubst.of_constantCoeff_zero cycleMarkedArgument_constant_zero
  change MvPowerSeries.constantCoeff ((PowerSeries.exp (MvPolynomial ℕ ℚ)).subst cycleMarkedArgument) = 1
  rw [PowerSeries.constantCoeff_subst hs,finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_exp]
  · intro k hk
    rw [map_pow]
    change _ • cycleMarkedArgument.constantCoeff^k=0
    rw [cycleMarkedArgument_constant_zero,zero_pow hk,smul_zero]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkedExp_derivative :
    PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedExp =
      (PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedArgument)*cycleMarkedExp := by
  rw [cycleMarkedExp,PowerSeries.derivative_subst _
    (PowerSeries.HasSubst.of_constantCoeff_zero cycleMarkedArgument_constant_zero),
    PowerSeries.derivative_exp,mul_comm]

/-- Uniqueness for the formal first-order differential equation over the
coefficient ring with independent cycle marker variables. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
theorem cycleSeries_ode_unique
    (b f g : PowerSeries (MvPolynomial ℕ ℚ)) (h0 : f.constantCoeff=g.constantCoeff)
    (hf : PowerSeries.derivative (MvPolynomial ℕ ℚ) f=b*f)
    (hg : PowerSeries.derivative (MvPolynomial ℕ ℚ) g=b*g) : f=g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hF := congrArg (PowerSeries.coeff n) hf
      have hG := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative,PowerSeries.coeff_mul] at hF hG
      have he :
          ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 b * PowerSeries.coeff p.2 f =
          ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 b * PowerSeries.coeff p.2 g := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      have hn : (n : MvPolynomial ℕ ℚ)+1 ≠ 0 := by
        rw [← Nat.cast_succ,← map_natCast MvPolynomial.C (n+1)]
        intro h
        have hcast : ((n+1:ℕ):ℚ)=0 := MvPolynomial.C_injective ℕ ℚ (h.trans (map_zero MvPolynomial.C).symm)
        exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hcast
      exact mul_right_cancel₀ hn (hF.trans (he.trans hG.symm))

/-- Full genuine multivariable marked-cycle identity of theorem 7.1.
The coefficient of z^n is the actual uniform-permutation weighted
monomial sum divided by n!, with independent marker variables. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
theorem cycleMarked_exponential :
    cycleMarkedSeries = (PowerSeries.exp (MvPolynomial ℕ ℚ)).subst cycleMarkedArgument := by
  exact cycleSeries_ode_unique
    (PowerSeries.derivative (MvPolynomial ℕ ℚ) cycleMarkedArgument)
    cycleMarkedSeries cycleMarkedExp
    (cycleMarkedSeries_constant.trans cycleMarkedExp_constant.symm)
    cycleMarkedSeries_derivative_eq cycleMarkedExp_derivative

/-- The actual permitted-cycle-length family, with no imposed condition on
counts of permitted lengths. A zero-length marker never occurs. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
noncomputable def cycleRestrictedCount (L : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact (univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ j ∈ (cycleProfile σ).support, j ∈ L)).card

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
noncomputable def cycleMarkerEval (L : Set ℕ) : MvPolynomial ℕ ℚ →+* ℚ := by
  classical
  exact MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun j => if j ∈ L then 1 else 0)

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarkerEval_monomial (L : Set ℕ) (m : ℕ →₀ ℕ) (a : ℚ) :
    cycleMarkerEval L (MvPolynomial.monomial m a) =
      if ∀ j ∈ m.support, j ∈ L then a else 0 := by
  classical
  rw [cycleMarkerEval,MvPolynomial.eval₂Hom_monomial,RingHom.id_apply,Finsupp.prod]
  by_cases hm : ∀ j ∈ m.support, j ∈ L
  · rw [if_pos hm]
    have hp : ∏ j ∈ m.support, (if j ∈ L then (1:ℚ) else 0)^m j = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [if_pos (hm j hj),one_pow]
    rw [hp,mul_one]
  · rw [if_neg hm]
    push Not at hm
    obtain ⟨j,hj,hjL⟩ := hm
    have hprod : ∏ i ∈ m.support, (if i ∈ L then (1:ℚ) else 0)^m i = 0 := by
      apply Finset.prod_eq_zero hj
      rw [if_neg hjL,zero_pow (Finsupp.mem_support_iff.mp hj)]
    rw [hprod,mul_zero]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarked_evaluate_series (L : Set ℕ) :
    cycleMarkedSeries.map (cycleMarkerEval L) = countEGF (cycleRestrictedCount L) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,cycleMarkedSeries,PowerSeries.coeff_mk,
    cycleMarkedPolynomial,map_sum]
  simp_rw [cycleMarkerEval_monomial]
  rw [← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,cycleRestrictedCount,countEGF_coeff,div_eq_mul_inv,one_mul]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
noncomputable def cycleRestrictedArgument (L : Set ℕ) : PowerSeries ℚ := by
  classical
  exact PowerSeries.mk (fun j => if j=0 then 0 else if j ∈ L then (j:ℚ)⁻¹ else 0)

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleRestrictedArgument_coeff (L : Set ℕ) (j : ℕ) :
    PowerSeries.coeff j (cycleRestrictedArgument L) =
      if j=0 then 0 else if j ∈ L then (j:ℚ)⁻¹ else 0 := by
  simp [cycleRestrictedArgument]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleMarked_evaluate_argument (L : Set ℕ) :
    cycleMarkedArgument.map (cycleMarkerEval L) = cycleRestrictedArgument L := by
  classical
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_map,cycleMarkedArgument,PowerSeries.coeff_mk,
    cycleRestrictedArgument,PowerSeries.coeff_mk]
  by_cases h0 : j=0
  · simp [h0]
  · rw [if_neg h0,if_neg h0,map_mul,cycleMarkerEval,
      MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.id_apply]
    by_cases hj : j ∈ L <;> simp [hj]

/-- Setting forbidden markers to zero, and permitted markers to one, gives
the actual restricted count's EGF. 
Math Workspace anchor: h-ae5bb621eaa2f3aa
-/
theorem cycleRestricted_egf (L : Set ℕ) :
    countEGF (cycleRestrictedCount L) = (PowerSeries.exp ℚ).subst (cycleRestrictedArgument L) := by
  have h := congrArg (PowerSeries.map (cycleMarkerEval L)) cycleMarked_exponential
  rw [cycleMarked_evaluate_series] at h
  have hs : PowerSeries.HasSubst cycleMarkedArgument :=
    PowerSeries.HasSubst.of_constantCoeff_zero cycleMarkedArgument_constant_zero
  have hm := PowerSeries.map_subst hs (h := cycleMarkerEval L)
    (PowerSeries.exp (MvPolynomial ℕ ℚ))
  change PowerSeries.map (cycleMarkerEval L) ((PowerSeries.exp (MvPolynomial ℕ ℚ)).subst cycleMarkedArgument) =
    ((PowerSeries.exp (MvPolynomial ℕ ℚ)).map (cycleMarkerEval L)).subst
      (cycleMarkedArgument.map (cycleMarkerEval L)) at hm
  rw [hm,PowerSeries.map_exp,cycleMarked_evaluate_argument] at h
  exact h

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleRestricted_count_univ (n : ℕ) :
    cycleRestrictedCount Set.univ n=n.factorial := by
  classical
  simp [cycleRestrictedCount,Fintype.card_perm]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleRestricted_all_lengths :
    countEGF (cycleRestrictedCount Set.univ) = geometricOuter := by
  apply PowerSeries.ext
  intro n
  rw [countEGF_coeff,cycleRestricted_count_univ,geometricOuter,PowerSeries.coeff_mk,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Math Workspace anchor: h-ae5bb621eaa2f3aa -/
theorem cycleRestricted_all_exp_geometric :
    (PowerSeries.exp ℚ).subst (cycleRestrictedArgument Set.univ) = (1-(PowerSeries.X : PowerSeries ℚ)).invOfUnit 1 := by
  rw [← cycleRestricted_egf,cycleRestricted_all_lengths]
  have hi := PowerSeries.mul_invOfUnit (1 - (PowerSeries.X : PowerSeries ℚ)) 1 (by simp)
  calc
    _ = geometricOuter*((1-PowerSeries.X)*(1-(PowerSeries.X : PowerSeries ℚ)).invOfUnit 1) := by rw [hi,mul_one]
    _ = _ := by rw [← mul_assoc,geometricOuter_inv_identity,one_mul]

end MathLibrary.AnalyticCombinatorics
