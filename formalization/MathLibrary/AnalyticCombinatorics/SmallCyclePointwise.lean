import MathLibrary.AnalyticCombinatorics.CycleProbabilityExercises
import MathLibrary.AnalyticCombinatorics.OrderedPartitionPole
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv Filter
open scoped Classical Topology

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
def smallCycleMatches (r : ℕ) (m a : ℕ →₀ ℕ) : Prop :=
  ∀ j ∈ Icc 1 r, a j=m j

/-- Actual joint probability for specified counts on the first r positive cycle lengths.
The source profile is supported in Icc 1 r; the actual random profile is unrestricted. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
noncomputable def smallCycleProbability (n r : ℕ) (m : ℕ →₀ ℕ) : ℚ :=
  cycleProfileExpectation n (fun a => if smallCycleMatches r m a then 1 else 0)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_card (n r : ℕ) (m : ℕ →₀ ℕ) :
    smallCycleProbability n r m =
      (((univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => smallCycleMatches r m (cycleProfile σ))).card:ℚ)/(n.factorial:ℚ) := by
  unfold smallCycleProbability cycleProfileExpectation
  simp only []
  rw [← Finset.sum_filter]
  simp

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_group (n r : ℕ) (m : ℕ →₀ ℕ) :
    smallCycleProbability n r m =
      ∑ a ∈ (feasibleCycleProfiles n).filter (smallCycleMatches r m), normalizedCycleProfile n a := by
  rw [smallCycleProbability,cycleProfileExpectation_group,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : smallCycleMatches r m a <;> simp [h]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_zero_profile (n r : ℕ) :
    smallCycleProbability n r 0 =
      (cycleRestrictedCount {j : ℕ | r<j} n:ℚ)/(n.factorial:ℚ) := by
  rw [smallCycleProbability_card,cycleRestrictedCount]
  have hf :
      ((univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => smallCycleMatches r 0 (cycleProfile σ))) =
      (univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ j ∈ (cycleProfile σ).support, j ∈ ({j : ℕ | r<j} : Set ℕ))) := by
    ext σ
    simp only [mem_filter,mem_univ,true_and,smallCycleMatches,Finsupp.zero_apply]
    constructor
    · intro h j hj
      have hpos : 0<j := (mem_Icc.mp (cycleProfile_support_range n σ hj)).1
      by_contra hle
      have hjr : j ∈ Icc 1 r := by
        apply mem_Icc.mpr
        change ¬ r<j at hle
        omega
      exact Finsupp.mem_support_iff.mp hj (h j hjr)
    · intro h j hj
      by_contra hne
      have hh := h j (Finsupp.mem_support_iff.mpr hne)
      change r<j at hh
      exact (Nat.not_lt_of_ge (mem_Icc.mp hj).2) hh
  rw [hf]
  congr!

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_overweight (n r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) (hw : n<cycleProfileWeight m) :
    smallCycleProbability n r m=0 := by
  rw [smallCycleProbability_group]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨haF,haM⟩ := mem_filter.mp ha
  have hle : m≤a := by
    intro j
    by_cases hj : j∈m.support
    · rw [haM j (hm hj)]
    · rw [Finsupp.notMem_support_iff.mp hj]
      exact Nat.zero_le _
  have he := cycleProfileWeight_mono hle
  rw [(feasibleCycleProfiles_iff n a).mp haF |>.2] at he
  omega

/-- Exact reindexing of the real finite joint profile fiber by adding back
one j-cycle. No probabilistic independence assumption is involved. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
theorem smallCycleProfile_add_fiber (n r j : ℕ) (hj : j∈Icc 1 r) (hjn : j≤n)
    (m : ℕ →₀ ℕ) (hmj : 0<m j) :
    ((feasibleCycleProfiles (n-j)).filter (smallCycleMatches r (m-Finsupp.single j 1))).image
        (fun a => a+Finsupp.single j 1) =
      (feasibleCycleProfiles n).filter (smallCycleMatches r m) := by
  have hj0 : 0<j := (mem_Icc.mp hj).1
  ext a
  simp only [mem_image,mem_filter]
  constructor
  · rintro ⟨b,⟨hbF,hbM⟩,rfl⟩
    have h : b+Finsupp.single j 1 ∈
        (feasibleCycleProfiles (n-j)).image (fun t => t+Finsupp.single j 1) :=
      mem_image.mpr ⟨b,hbF,rfl⟩
    rw [feasibleCycleProfiles_add_single n j hj0 hjn] at h
    refine ⟨(mem_filter.mp h).1,?_⟩
    intro i hi
    rw [Finsupp.add_apply,hbM i hi,Finsupp.tsub_apply,
      Nat.sub_add_cancel (by by_cases h : i=j <;> simp [h]; omega)]
  · rintro ⟨haF,haM⟩
    have haJ : 0<a j := by rw [haM j hj]; exact hmj
    have ha : a∈(feasibleCycleProfiles n).filter (fun a => 0<a j) :=
      mem_filter.mpr ⟨haF,haJ⟩
    rw [← feasibleCycleProfiles_add_single n j hj0 hjn] at ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    refine ⟨b,⟨hb,?_⟩,rfl⟩
    intro i hi
    have h := haM i hi
    rw [Finsupp.add_apply] at h
    rw [Finsupp.tsub_apply,← h,Nat.add_sub_cancel]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_remove (n r j : ℕ) (hj : j∈Icc 1 r) (hjn : j≤n)
    (m : ℕ →₀ ℕ) (hmj : 0<m j) :
    smallCycleProbability (n-j) r (m-Finsupp.single j 1) =
      ((j*m j:ℕ):ℚ)*smallCycleProbability n r m := by
  have hj0 : 0<j := (mem_Icc.mp hj).1
  rw [smallCycleProbability_group,smallCycleProbability_group,
    ← smallCycleProfile_add_fiber n r j hj hjn m hmj,
    Finset.sum_image (fun a _ b _ h => add_right_cancel h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hM := (mem_filter.mp ha).2 j hj
  have hJ : ((a+Finsupp.single j 1 : ℕ →₀ ℕ) j)=m j := by
    rw [Finsupp.add_apply,hM,Finsupp.tsub_apply,Finsupp.single_eq_same,
      Nat.sub_add_cancel (by omega)]
  have h := normalizedCycleProfile_remove n j hjn hj0 (a+Finsupp.single j 1)
    (by rw [hJ]; exact hmj)
  rw [add_tsub_cancel_right,hJ] at h
  exact h

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_formula_feasible (n r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) (hw : cycleProfileWeight m≤n) :
    smallCycleProbability n r m =
      (cycleProfileDenominator m:ℚ)⁻¹ *
        ((cycleRestrictedCount {j : ℕ | r<j} (n-cycleProfileWeight m):ℕ):ℚ)/
        ((n-cycleProfileWeight m).factorial:ℚ) := by
  induction hW : cycleProfileWeight m using Nat.strong_induction_on generalizing n m with
  | h W ih =>
    rw [← hW]
    by_cases hz : m=0
    · subst m
      rw [smallCycleProbability_zero_profile]
      simp [cycleProfileDenominator,cycleProfileWeight]
    · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr
        (fun h => hz (Finsupp.support_eq_empty.mp h))
      have hjr := hm hj
      have hj0 : 0<j := (mem_Icc.mp hjr).1
      have hmj : 0<m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      let a : ℕ →₀ ℕ := m-Finsupp.single j 1
      have ha : a.support⊆Icc 1 r := by
        intro i hi
        apply hm
        apply Finsupp.mem_support_iff.mpr
        intro hz
        exact Finsupp.mem_support_iff.mp hi (by simp [a,Finsupp.tsub_apply,hz])
      have hwa := cycleProfileWeight_remove m j hmj
      change cycleProfileWeight a+j=cycleProfileWeight m at hwa
      have hlt : cycleProfileWeight a<W := by omega
      have hjn : j≤n := by omega
      have haw : cycleProfileWeight a≤n-j := by omega
      have hrec := ih (cycleProfileWeight a) hlt (n-j) a ha haw rfl
      have hprob := smallCycleProbability_remove n r j hjr hjn m hmj
      change smallCycleProbability (n-j) r a = _ at hprob
      rw [hrec] at hprob
      have hmass : n-j-cycleProfileWeight a=n-cycleProfileWeight m := by omega
      rw [hmass] at hprob
      have hd := cycleProfileDenominator_remove m j hmj
      change cycleProfileDenominator m = (j*m j)*cycleProfileDenominator a at hd
      have h0 : a 0=0 := by
        by_contra hn
        have hi := ha (Finsupp.mem_support_iff.mpr hn)
        exact (by simp : ¬(0:ℕ)∈Icc 1 r) hi
      have hda : (cycleProfileDenominator a:ℚ)≠0 := Nat.cast_ne_zero.mpr
        (ne_of_gt (by rw [cycleProfileDenominator_multiset]; exact
          fullCycleTypeDenominator_pos _ (cycleProfileMultiset_positive _ h0)))
      have hjm : ((j*m j:ℕ):ℚ)≠0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hj0) (ne_of_gt hmj))
      rw [hd,Nat.cast_mul]
      push_cast at hprob hjm ⊢
      field_simp at hprob ⊢
      linear_combination -hprob

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_formula (n r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) :
    smallCycleProbability n r m =
      if cycleProfileWeight m≤n then
        (cycleProfileDenominator m:ℚ)⁻¹ *
          ((cycleRestrictedCount {j : ℕ | r<j} (n-cycleProfileWeight m):ℕ):ℚ)/
          ((n-cycleProfileWeight m).factorial:ℚ)
      else 0 := by
  split_ifs with h
  · exact smallCycleProbability_formula_feasible n r m hm h
  · exact smallCycleProbability_overweight n r m hm (by omega)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleWeight_product (r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) :
    cycleProfileWeight m=∑ j ∈ Icc 1 r, j*m j := by
  change m.sum (fun j k => j*k)=_
  exact Finsupp.sum_of_support_subset m hm _ (by intro _ _; simp)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleDenominator_product (r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) :
    (cycleProfileDenominator m:ℚ)⁻¹ =
      ∏ j ∈ Icc 1 r, (1/((j:ℚ)^(m j)*((m j).factorial:ℚ))) := by
  rw [cycleProfileDenominator_inverse]
  change m.prod (fun j k => 1/((j:ℚ)^k*(k.factorial:ℚ)))=_
  exact Finsupp.prod_of_support_subset m hm _ (by intro _ _; simp)


/-- Actual restricted-cycle EGF: only lengths greater than r. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
noncomputable def longCycleEGF (r : ℕ) : PowerSeries ℚ :=
  countEGF (cycleRestrictedCount {j : ℕ | r<j})

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem longCycleEGF_coeff (r n : ℕ) :
    PowerSeries.coeff n (longCycleEGF r) =
      (cycleRestrictedCount {j : ℕ | r<j} n:ℚ)/(n.factorial:ℚ) :=
  countEGF_coeff _ _

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem longCycleArgument_derivative (r : ℕ) :
    PowerSeries.derivative ℚ (cycleRestrictedArgument {j : ℕ | r<j}) =
      PowerSeries.X^r*geometricOuter := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,cycleRestrictedArgument_coeff,
    PowerSeries.coeff_X_pow_mul']
  simp only [Nat.add_one_ne_zero,if_false,Set.mem_setOf_eq,geometricOuter,PowerSeries.coeff_mk,
    Nat.cast_succ,Nat.lt_add_one_iff]
  by_cases h : r≤n
  · rw [if_pos h,if_pos h,inv_mul_cancel₀ (by positivity)]
  · rw [if_neg h,if_neg h,zero_mul]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem longCycleEGF_derivative (r : ℕ) :
    PowerSeries.derivative ℚ (longCycleEGF r) =
      longCycleEGF r*(PowerSeries.X^r*geometricOuter) := by
  rw [longCycleEGF,cycleRestricted_egf,PowerSeries.derivative_subst _
    (PowerSeries.HasSubst.of_constantCoeff_zero (by
      change (cycleRestrictedArgument {j : ℕ | r<j}).constantCoeff=0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,cycleRestrictedArgument_coeff]
      simp)),PowerSeries.derivative_exp,longCycleArgument_derivative]

/-- Removal of the full simple pole, prior to identifying its entire factor. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
noncomputable def smallCycleFormalFactor (r : ℕ) : PowerSeries ℚ :=
  longCycleEGF r*(1-PowerSeries.X)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleFormalFactor_ode (r : ℕ) :
    PowerSeries.derivative ℚ (smallCycleFormalFactor r) =
      (-(∑ i ∈ range r, (PowerSeries.X:PowerSeries ℚ)^i))*smallCycleFormalFactor r := by
  rw [smallCycleFormalFactor,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    map_sub,PowerSeries.derivative_X,show PowerSeries.derivative ℚ 1=0 by simp,
    zero_sub,mul_neg,mul_one,longCycleEGF_derivative]
  calc
    _ = longCycleEGF r*(PowerSeries.X^r*(geometricOuter*(1-PowerSeries.X)))-longCycleEGF r := by ring
    _ = longCycleEGF r*(PowerSeries.X^r-1) := by rw [geometricOuter_inv_identity,mul_one,mul_sub,mul_one]
    _ = _ := by
      rw [show -(∑ i ∈ range r, (PowerSeries.X:PowerSeries ℚ)^i)*
          (longCycleEGF r*(1-PowerSeries.X)) =
          -longCycleEGF r*((∑ i ∈ range r, (PowerSeries.X:PowerSeries ℚ)^i)*(1-PowerSeries.X)) by ring,
        geom_sum_mul_neg]
      ring

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleFormalFactor_constant (r : ℕ) :
    (smallCycleFormalFactor r).constantCoeff=1 := by
  rw [smallCycleFormalFactor,map_mul,map_sub,map_one,PowerSeries.constantCoeff_X,sub_zero,mul_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff,longCycleEGF_coeff]
  have h : cycleRestrictedCount {j : ℕ | r<j} 0=1 := by
    classical
    simp [cycleRestrictedCount,cycleProfile_empty]
  simp [h]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleFormalFactor_geometric (r : ℕ) :
    longCycleEGF r=smallCycleFormalFactor r*geometricOuter := by
  calc
    _ = longCycleEGF r*(geometricOuter*(1-PowerSeries.X)) := by
      rw [geometricOuter_inv_identity,mul_one]
    _ = _ := by rw [smallCycleFormalFactor];ring

/-- The analytic entire function in the source, not an abstract power series. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
noncomputable def smallCycleEntire (r : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-∑ i ∈ range r, z^(i+1)/((i+1:ℕ):ℂ))

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_deriv (r : ℕ) (z : ℂ) :
    HasDerivAt (smallCycleEntire r)
      ((-∑ i ∈ range r, z^i)*smallCycleEntire r z) z := by
  have hterm (i : ℕ) :
      HasDerivAt (fun z:ℂ => z^(i+1)/((i+1:ℕ):ℂ)) (z^i) z := by
    have h := (hasDerivAt_pow (i+1) z).div_const ((i+1:ℕ):ℂ)
    simp only [Nat.add_sub_cancel] at h
    convert h using 1
    have hi : ((i+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp
  have ha := (HasDerivAt.fun_sum (u := range r) (fun i _ => hterm i)).neg
  have hb := (Complex.hasDerivAt_exp _).comp z ha
  change HasDerivAt (fun w : ℂ => Complex.exp (-∑ i ∈ range r, w^(i+1)/((i+1:ℕ):ℂ))) _ z
  simpa [smallCycleEntire,Function.comp_def,Pi.neg_apply,mul_comm] using hb

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_differentiable (r : ℕ) : Differentiable ℂ (smallCycleEntire r) :=
  fun z => (smallCycleEntire_deriv r z).differentiableAt

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_zero (r : ℕ) : smallCycleEntire r 0=1 := by
  simp [smallCycleEntire]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_contDiffAt (r : ℕ) :
    ContDiffAt ℂ ⊤ (smallCycleEntire r) 0 :=
  ((smallCycleEntire_differentiable r).analyticAt 0).contDiffAt

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem poleTaylor_derivative (f : ℂ → ℂ) :
    PowerSeries.derivative ℂ (poleTaylor f)=poleTaylor (deriv f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,poleTaylor_coeff,poleTaylor_coeff,
    iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem poleTaylor_negGeomPolynomial (r : ℕ) :
    poleTaylor (fun z : ℂ => -∑ i ∈ range r, z^i) =
      -(∑ i ∈ range r, (PowerSeries.X:PowerSeries ℂ)^i) := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,map_neg,iteratedDeriv_fun_neg,iteratedDeriv_fun_sum
      (fun i _ => (contDiff_id.pow i).contDiffAt),
    neg_div,Finset.sum_div,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_fun_pow_zero,PowerSeries.coeff_X_pow]
  by_cases h : n=i
  · subst i
    simp [Nat.factorial_ne_zero]
  · simp [h]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_taylor_ode (r : ℕ) :
    PowerSeries.derivative ℂ (poleTaylor (smallCycleEntire r)) =
      (-(∑ i ∈ range r, (PowerSeries.X:PowerSeries ℂ)^i))*poleTaylor (smallCycleEntire r) := by
  rw [poleTaylor_derivative]
  have he : deriv (smallCycleEntire r)=
      fun z => (-∑ i ∈ range r,z^i)*smallCycleEntire r z :=
    funext fun z => (smallCycleEntire_deriv r z).deriv
  rw [he,poleTaylor_mul (by fun_prop) (smallCycleEntire_contDiffAt r),poleTaylor_negGeomPolynomial]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem complexPowerSeries_derivative_map (f : PowerSeries ℚ) :
    PowerSeries.derivative ℂ (f.map (Rat.castHom ℂ)) =
      (PowerSeries.derivative ℚ f).map (Rat.castHom ℂ) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,PowerSeries.coeff_map,PowerSeries.coeff_map,
    PowerSeries.coeff_derivative,map_mul,map_add,map_natCast,map_one]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem complexFormalFactor_ode (r : ℕ) :
    PowerSeries.derivative ℂ ((smallCycleFormalFactor r).map (Rat.castHom ℂ)) =
      (-(∑ i ∈ range r, (PowerSeries.X:PowerSeries ℂ)^i))*
        ((smallCycleFormalFactor r).map (Rat.castHom ℂ)) := by
  rw [complexPowerSeries_derivative_map,smallCycleFormalFactor_ode,map_mul,map_neg,map_sum]
  simp

/-- Coefficient uniqueness for the actual formal scalar ODE over ℂ. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
theorem complexScalarSeries_ode_unique (b f g : PowerSeries ℂ)
    (hc : f.constantCoeff=g.constantCoeff)
    (hf : PowerSeries.derivative ℂ f=b*f)
    (hg : PowerSeries.derivative ℂ g=b*g) : f=g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have hF := congrArg (PowerSeries.coeff n) hf
      have hG := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative,PowerSeries.coeff_mul] at hF hG
      have he : (∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 b*PowerSeries.coeff p.2 f) =
          ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 b*PowerSeries.coeff p.2 g := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      exact mul_right_cancel₀ (by norm_cast : (n:ℂ)+1≠0) (hF.trans (he.trans hG.symm))

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_taylor_identity (r : ℕ) :
    poleTaylor (smallCycleEntire r)=(smallCycleFormalFactor r).map (Rat.castHom ℂ) := by
  apply complexScalarSeries_ode_unique
    (-(∑ i ∈ range r, (PowerSeries.X:PowerSeries ℂ)^i))
  · simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [poleTaylor_coeff,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff,
      smallCycleFormalFactor_constant]
    simp [smallCycleEntire_zero]
  · exact smallCycleEntire_taylor_ode r
  · exact complexFormalFactor_ode r

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem longCycleEGF_analytic_factor (r : ℕ) :
    (longCycleEGF r).map (Rat.castHom ℂ)=
      poleTaylor (smallCycleEntire r)*(geometricOuter.map (Rat.castHom ℂ)) := by
  rw [smallCycleFormalFactor_geometric,map_mul,smallCycleEntire_taylor_identity]

/-- The true restricted counts have coefficients of E_r/(1-z), where the
E_r coefficients are the actual analytic Taylor coefficients of the entire function. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
theorem longCycleEGF_analytic_coefficient (r n : ℕ) :
    (cycleRestrictedCount {j : ℕ | r<j} n:ℂ)/(n.factorial:ℂ) =
      ∑ k ∈ range (n+1), PowerSeries.coeff k (poleTaylor (smallCycleEntire r)) := by
  have h := congrArg (PowerSeries.coeff n) (longCycleEGF_analytic_factor r)
  rw [PowerSeries.coeff_map,longCycleEGF_coeff,map_div₀,map_natCast,map_natCast,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [PowerSeries.coeff_map,geometricOuter] using h


/-- Explicit Cauchy bound on the circle of radius R from the source proof. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
noncomputable def smallCycleCauchyM (r : ℕ) (R : ℝ) : ℝ :=
  Real.exp (∑ i ∈ range r, R^(i+1)/((i+1:ℕ):ℝ))

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_sphere_bound (r : ℕ) (R : ℝ) (z : ℂ)
    (hz : z∈Metric.sphere 0 R) : ‖smallCycleEntire r z‖≤smallCycleCauchyM r R := by
  have hnorm : ‖z‖=R := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
  unfold smallCycleEntire smallCycleCauchyM
  apply (Complex.norm_exp_le_exp_norm _).trans
  apply Real.exp_le_exp.mpr
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [norm_div,norm_pow,hnorm,Complex.norm_natCast]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleTaylor_cauchy (r n : ℕ) (R : ℝ) (hR : 0<R) :
    ‖PowerSeries.coeff n (poleTaylor (smallCycleEntire r))‖ ≤
      smallCycleCauchyM r R/R^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (smallCycleEntire_differentiable r).diffContOnCl
    (smallCycleEntire_sphere_bound r R)
  rw [poleTaylor_coeff,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (n.factorial:ℝ)>0)).2
  exact h.trans_eq (by ring)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleTaylor_hasSum (r : ℕ) :
    HasSum (fun n => PowerSeries.coeff n (poleTaylor (smallCycleEntire r)))
      (smallCycleEntire r 1) := by
  have h := Complex.hasSum_taylorSeries_of_entire (smallCycleEntire_differentiable r) 0 1
  convert h using 1
  ext n
  rw [poleTaylor_coeff]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleTaylor_norm_summable (r : ℕ) (R : ℝ) (hR : 1<R) :
    Summable (fun n => ‖PowerSeries.coeff n (poleTaylor (smallCycleEntire r))‖) := by
  have hq : 0≤R⁻¹ := by positivity
  have hq' : R⁻¹<1 := inv_lt_one_of_one_lt₀ hR
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one hq hq').mul_left (smallCycleCauchyM r R))
  simpa [div_eq_mul_inv,inv_pow] using smallCycleTaylor_cauchy r n R (by linarith)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleTaylor_tail_bound (r N : ℕ) (R : ℝ) (hR : 1<R) :
    ‖(∑ k ∈ range (N+1), PowerSeries.coeff k (poleTaylor (smallCycleEntire r))) -
      smallCycleEntire r 1‖ ≤
      smallCycleCauchyM r R/R^(N+1)/(1-R⁻¹) := by
  let e := fun n => PowerSeries.coeff n (poleTaylor (smallCycleEntire r))
  have hs : Summable e := (smallCycleTaylor_hasSum r).summable
  have ht := hs.sum_add_tsum_nat_add (N+1)
  rw [show (∑' n, e n)=smallCycleEntire r 1 from (smallCycleTaylor_hasSum r).tsum_eq] at ht
  change ‖(∑ k ∈ range (N+1),e k)-smallCycleEntire r 1‖≤_
  rw [← ht,sub_add_cancel_left,norm_neg]
  have hnorm : Summable (fun n => ‖e (n+(N+1))‖) :=
    (smallCycleTaylor_norm_summable r R hR).comp_injective (fun i j h => Nat.add_right_cancel h)
  have hgeometric : Summable (fun n : ℕ =>
      (smallCycleCauchyM r R / R^(N+1))*(R⁻¹)^n) := by
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)).mul_left _
  calc
    _ ≤ ∑' n, ‖e (n+(N+1))‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (smallCycleCauchyM r R / R^(N+1))*(R⁻¹)^n := by
      apply hnorm.tsum_mono hgeometric
      intro n
      have h := smallCycleTaylor_cauchy r (n+(N+1)) R (by linarith)
      apply h.trans_eq
      change smallCycleCauchyM r R/R^(n+(N+1)) =
        (smallCycleCauchyM r R/R^(N+1))*(R⁻¹)^n
      rw [pow_add,inv_pow]
      field_simp
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)]
      ring

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
noncomputable def smallCycleHarmonicReal (r : ℕ) : ℝ :=
  ∑ i ∈ range r, ((i+1:ℕ):ℝ)⁻¹

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleEntire_one (r : ℕ) :
    smallCycleEntire r 1=(Real.exp (-smallCycleHarmonicReal r):ℂ) := by
  rw [smallCycleEntire,Complex.ofReal_exp]
  congr 1
  unfold smallCycleHarmonicReal
  push_cast
  simp [one_div]

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem longCycle_probability_tail_bound (r N : ℕ) (R : ℝ) (hR : 1<R) :
    |(cycleRestrictedCount {j : ℕ | r<j} N:ℝ)/(N.factorial:ℝ) -
      Real.exp (-smallCycleHarmonicReal r)| ≤
      smallCycleCauchyM r R/R^(N+1)/(1-R⁻¹) := by
  have h := smallCycleTaylor_tail_bound r N R hR
  rw [← longCycleEGF_analytic_coefficient,smallCycleEntire_one,
    ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem longCycle_probability_tendsto (r : ℕ) :
    Tendsto (fun N => (cycleRestrictedCount {j : ℕ | r<j} N:ℝ)/(N.factorial:ℝ))
      atTop (𝓝 (Real.exp (-smallCycleHarmonicReal r))) := by
  have hs := (smallCycleTaylor_hasSum r).tendsto_sum_nat
  have hf : Tendsto (fun N => ∑ k ∈ range (N+1),
      PowerSeries.coeff k (poleTaylor (smallCycleEntire r))) atTop
      (𝓝 (smallCycleEntire r 1)) :=
    hs.comp (tendsto_add_atTop_nat 1)
  simp_rw [← longCycleEGF_analytic_coefficient,smallCycleEntire_one] at hf
  have hg := Complex.continuous_re.continuousAt.tendsto.comp hf
  change Tendsto (fun N => ((cycleRestrictedCount {j : ℕ | r<j} N:ℂ)/(N.factorial:ℂ)).re)
    atTop (𝓝 (Complex.ofReal (Real.exp (-smallCycleHarmonicReal r))).re) at hg
  simpa only [← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re] using hg

/-- The actual point probability equals the source analytic coefficient
when n contains enough labels, including all zero-profile cases. 
Math Workspace anchor: h-3dab5dccb8409b0f
-/
theorem smallCycleProbability_analytic_coefficient (n r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) (hw : cycleProfileWeight m≤n) :
    (smallCycleProbability n r m:ℂ) =
      (cycleProfileDenominator m:ℂ)⁻¹ *
        ∑ k ∈ range (n-cycleProfileWeight m+1),
          PowerSeries.coeff k (poleTaylor (smallCycleEntire r)) := by
  rw [smallCycleProbability_formula_feasible n r m hm hw]
  push_cast
  rw [← longCycleEGF_analytic_coefficient]
  ring

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_tail_bound (n r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) (hw : cycleProfileWeight m≤n) (R : ℝ) (hR : 1<R) :
    |(smallCycleProbability n r m:ℝ) -
      (cycleProfileDenominator m:ℝ)⁻¹*Real.exp (-smallCycleHarmonicReal r)| ≤
      (cycleProfileDenominator m:ℝ)⁻¹ *
        (smallCycleCauchyM r R/R^(n-cycleProfileWeight m+1)/(1-R⁻¹)) := by
  rw [smallCycleProbability_formula_feasible n r m hm hw]
  push_cast
  rw [mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (longCycle_probability_tail_bound r (n-cycleProfileWeight m) R hR) (by positivity)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_pointwise_tendsto (r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) :
    Tendsto (fun n => (smallCycleProbability n r m:ℝ)) atTop
      (𝓝 ((cycleProfileDenominator m:ℝ)⁻¹*Real.exp (-smallCycleHarmonicReal r))) := by
  have ht := (longCycle_probability_tendsto r).comp
    (tendsto_sub_atTop_nat (cycleProfileWeight m))
  have ht' := ht.const_mul ((cycleProfileDenominator m:ℝ)⁻¹)
  refine ht'.congr' ?_
  filter_upwards [eventually_ge_atTop (cycleProfileWeight m)] with n hn
  rw [smallCycleProbability_formula_feasible n r m hm hn]
  push_cast
  simp only [Function.comp_def,mul_div_assoc]


/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleHarmonicReal_shift (r : ℕ) :
    smallCycleHarmonicReal r=∑ j ∈ Icc 1 r, (j:ℝ)⁻¹ :=
  cycleHarmonic_shift r (fun j => (j:ℝ)⁻¹)

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleDenominator_real_product (r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) :
    (cycleProfileDenominator m:ℝ)⁻¹ =
      ∏ j ∈ Icc 1 r, (1/((j:ℝ)^(m j)*((m j).factorial:ℝ))) := by
  have h := congrArg (Rat.castHom ℝ) (smallCycleDenominator_product r m hm)
  push_cast at h
  simpa using h

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCyclePointLimit_product (r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) :
    (cycleProfileDenominator m:ℝ)⁻¹*Real.exp (-smallCycleHarmonicReal r) =
      ∏ j ∈ Icc 1 r, Real.exp (-(j:ℝ)⁻¹)*((j:ℝ)⁻¹)^(m j)/((m j).factorial:ℝ) := by
  rw [smallCycleDenominator_real_product r m hm,smallCycleHarmonicReal_shift,
    ← Finset.sum_neg_distrib,Real.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hj0 : (j:ℝ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (mem_Icc.mp hj).1
  rw [inv_pow]
  field_simp

/-- Math Workspace anchor: h-3dab5dccb8409b0f -/
theorem smallCycleProbability_pointwise_poisson (r : ℕ) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Icc 1 r) :
    Tendsto (fun n => (smallCycleProbability n r m:ℝ)) atTop
      (𝓝 (∏ j ∈ Icc 1 r, Real.exp (-(j:ℝ)⁻¹)*((j:ℝ)⁻¹)^(m j)/((m j).factorial:ℝ))) := by
  rw [← smallCyclePointLimit_product r m hm]
  exact smallCycleProbability_pointwise_tendsto r m hm

/-- Source exercise 7.5's actual small-cycle event. 
Math Workspace anchor: h-f229bddaaa5fede5
-/
noncomputable def singleTwoSmallProfile : ℕ →₀ ℕ := Finsupp.single 2 1

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProfile_support :
    singleTwoSmallProfile.support⊆Icc 1 3 := by
  rw [singleTwoSmallProfile,Finsupp.support_single_ne_zero _ (by decide)]
  simp

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProfile_weight : cycleProfileWeight singleTwoSmallProfile=2 := by
  rw [singleTwoSmallProfile,cycleProfileWeight_single_general]

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProfile_denominator : cycleProfileDenominator singleTwoSmallProfile=2 := by
  rw [cycleProfileDenominator,singleTwoSmallProfile,Finsupp.support_single_ne_zero _ (by decide)]
  simp

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
noncomputable def singleTwoSmallProbability (n : ℕ) : ℚ :=
  smallCycleProbability n 3 singleTwoSmallProfile

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProbability_event (n : ℕ) :
    singleTwoSmallProbability n =
      (((univ : Finset (Equiv.Perm (Fin n))).filter (fun σ =>
        cycleProfile σ 1=0 ∧ cycleProfile σ 2=1 ∧ cycleProfile σ 3=0)).card:ℚ)/
        (n.factorial:ℚ) := by
  rw [singleTwoSmallProbability,smallCycleProbability_card]
  have hf : ((univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => smallCycleMatches 3 singleTwoSmallProfile (cycleProfile σ))) =
      univ.filter (fun σ : Equiv.Perm (Fin n) =>
        cycleProfile σ 1=0 ∧ cycleProfile σ 2=1 ∧ cycleProfile σ 3=0) := by
    ext σ
    simp only [mem_filter,mem_univ,true_and,smallCycleMatches]
    constructor
    · intro h
      exact ⟨by simpa [singleTwoSmallProfile] using h 1 (by decide),
        by simpa [singleTwoSmallProfile] using h 2 (by decide),
        by simpa [singleTwoSmallProfile] using h 3 (by decide)⟩
    · rintro ⟨h1,h2,h3⟩ j hj
      obtain ⟨hj1,hj3⟩ := mem_Icc.mp hj
      interval_cases j <;> simp [singleTwoSmallProfile,h1,h2,h3]
  rw [hf]

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProbability_overweight (n : ℕ) (hn : n<2) :
    singleTwoSmallProbability n=0 := by
  apply smallCycleProbability_overweight n 3 _ singleTwoSmallProfile_support
  rwa [singleTwoSmallProfile_weight]

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProbability_coefficient (n : ℕ) (hn : 2≤n) :
    (singleTwoSmallProbability n:ℂ) =
      (1/2:ℂ)*∑ k ∈ range (n-2+1), PowerSeries.coeff k (poleTaylor (smallCycleEntire 3)) := by
  unfold singleTwoSmallProbability
  rw [smallCycleProbability_analytic_coefficient n 3 singleTwoSmallProfile
    singleTwoSmallProfile_support (by rwa [singleTwoSmallProfile_weight]),
    singleTwoSmallProfile_denominator,singleTwoSmallProfile_weight]
  norm_num

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem smallCycleHarmonic_three : smallCycleHarmonicReal 3=11/6 := by
  norm_num [smallCycleHarmonicReal,Finset.sum_range_succ]

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem smallCycleCauchyM_three_two : smallCycleCauchyM 3 2=Real.exp (20/3) := by
  norm_num [smallCycleCauchyM,Finset.sum_range_succ]

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem smallCycleEntire_three (z : ℂ) :
    smallCycleEntire 3 z=Complex.exp (-z-z^2/2-z^3/3) := by
  unfold smallCycleEntire
  congr 1
  norm_num [Finset.sum_range_succ]
  ring

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProbability_limit :
    Tendsto (fun n => (singleTwoSmallProbability n:ℝ)) atTop
      (𝓝 ((1/2:ℝ)*Real.exp (-11/6))) := by
  have h := smallCycleProbability_pointwise_tendsto 3 singleTwoSmallProfile singleTwoSmallProfile_support
  rw [singleTwoSmallProfile_denominator,smallCycleHarmonic_three] at h
  simpa [singleTwoSmallProbability,one_div,neg_div] using h

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProbability_error (n : ℕ) (hn : 2≤n) :
    |(singleTwoSmallProbability n:ℝ)-(1/2:ℝ)*Real.exp (-11/6)| ≤
      Real.exp (20/3)/(2:ℝ)^(n-1) := by
  have h := smallCycleProbability_tail_bound n 3 singleTwoSmallProfile singleTwoSmallProfile_support
    (by rwa [singleTwoSmallProfile_weight]) 2 (by norm_num)
  rw [singleTwoSmallProfile_denominator,smallCycleHarmonic_three,
    smallCycleCauchyM_three_two,singleTwoSmallProfile_weight,
    show n-2+1=n-1 by omega] at h
  unfold singleTwoSmallProbability
  norm_num at h ⊢
  exact h.trans_eq (by ring)

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem longCycle_geometric_inverse :
    geometricOuter.map (Rat.castHom ℂ)*(1-PowerSeries.X)=1 := by
  have h := congrArg (PowerSeries.map (Rat.castHom ℂ)) geometricOuter_inv_identity
  simpa using h

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProbability_original_coefficient (n : ℕ) (hn : 2≤n) :
    (singleTwoSmallProbability n:ℂ) =
      (1/2:ℂ)*PowerSeries.coeff (n-2)
        (poleTaylor (fun z : ℂ => Complex.exp (-z-z^2/2-z^3/3))*
          geometricOuter.map (Rat.castHom ℂ)) := by
  rw [singleTwoSmallProbability_coefficient n hn,
    ← show smallCycleEntire 3=(fun z : ℂ => Complex.exp (-z-z^2/2-z^3/3)) from
      funext smallCycleEntire_three,← longCycleEGF_analytic_factor,
    PowerSeries.coeff_map,longCycleEGF_coeff,map_div₀,map_natCast,map_natCast,
    longCycleEGF_analytic_coefficient]

/-- Math Workspace anchor: h-f229bddaaa5fede5 -/
theorem singleTwoSmallProbability_original_error (n : ℕ) (hn : 2≤n) :
    |(singleTwoSmallProbability n:ℝ)-(1/2:ℝ)*Real.exp (-11/6)| ≤
      Real.exp (20/3)*(2:ℝ)^(1-(n:ℤ)) := by
  have he : (1-(n:ℤ)) = -((n-1:ℕ):ℤ) := by omega
  rw [he,zpow_neg,zpow_natCast,← div_eq_mul_inv]
  exact singleTwoSmallProbability_error n hn

end MathLibrary.AnalyticCombinatorics
