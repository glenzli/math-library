import MathLibrary.AnalyticCombinatorics.CycleFactorialMoments
import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.AnalyticCombinatorics

open Finset BigOperators Equiv
open scoped Classical

/-- The exact uniform probability of having m cycles of length j,
computed over actual permutations, not a model distribution. 
Math Workspace anchor: h-be2f77305c0b4d8c
-/
noncomputable def exactCycleProbability (n j m : ℕ) : ℚ :=
  cycleProfileExpectation n (fun a => if a j=m then 1 else 0)

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactCycleProbability_card (n j m : ℕ) :
    exactCycleProbability n j m =
      (((univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => cycleProfile σ j=m)).card : ℚ)/(n.factorial:ℚ) := by
  unfold exactCycleProbability cycleProfileExpectation
  rw [← Finset.sum_filter]
  simp

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactCycleProbability_group (n j m : ℕ) :
    exactCycleProbability n j m =
      ∑ a ∈ (feasibleCycleProfiles n).filter (fun a => a j=m),
        normalizedCycleProfile n a := by
  rw [exactCycleProbability,cycleProfileExpectation_group,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a j=m <;> simp [ha]

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactCycleProbability_add_single_fiber (n j m : ℕ) (hj : 0<j) (hjn : j≤n) :
    ((feasibleCycleProfiles (n-j)).filter (fun a => a j=m)).image
      (fun a => a+Finsupp.single j 1) =
      (feasibleCycleProfiles n).filter (fun a => a j=m+1) := by
  ext a
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨a,⟨haF,ha⟩,rfl⟩
    refine ⟨?_,by simp [Finsupp.add_apply,ha]⟩
    have h : a+Finsupp.single j 1 ∈ (feasibleCycleProfiles (n-j)).image
        (fun a => a+Finsupp.single j 1) := Finset.mem_image.mpr ⟨a,haF,rfl⟩
    rw [feasibleCycleProfiles_add_single n j hj hjn] at h
    exact (Finset.mem_filter.mp h).1
  · rintro ⟨haF,ha⟩
    have h : a ∈ (feasibleCycleProfiles n).filter (fun a => 0<a j) :=
      Finset.mem_filter.mpr ⟨haF,by omega⟩
    rw [← feasibleCycleProfiles_add_single n j hj hjn] at h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    refine ⟨b,⟨hb,?_⟩,rfl⟩
    simp [Finsupp.add_apply] at ha
    omega

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactCycleProbability_remove (n j m : ℕ) (hj : 0<j) (hjn : j≤n) :
    exactCycleProbability (n-j) j m =
      (j:ℚ)*(m+1:ℚ)*exactCycleProbability n j (m+1) := by
  rw [exactCycleProbability_group,exactCycleProbability_group,
    ← exactCycleProbability_add_single_fiber n j m hj hjn,Finset.sum_image
      (fun a _ b _ h => add_right_cancel h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hma := (Finset.mem_filter.mp ha).2
  have hpos : 0<((a+Finsupp.single j 1 : ℕ →₀ ℕ) j) := by simp [Finsupp.add_apply]
  have h := normalizedCycleProfile_remove n j hjn hj (a+Finsupp.single j 1) hpos
  rw [add_tsub_cancel_right] at h
  simpa [Finsupp.add_apply,hma,Nat.cast_mul,Nat.cast_add] using h

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactCycleProbability_fixed_remove (n m : ℕ) (hm : m≤n) :
    exactCycleProbability n 1 m =
      exactCycleProbability (n-m) 1 0/(m.factorial:ℚ) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have h1 : 1≤n := by omega
    have h := exactCycleProbability_remove n 1 m (by decide) h1
    have hi := ih (n-1) (by omega)
    rw [hi] at h
    have he : n-1-m=n-(m+1) := by omega
    rw [he] at h
    have hfactor : (m.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hm1 : (m:ℚ)+1≠0 := by positivity
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    push_cast at h
    field_simp at h ⊢
    nlinarith

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactCycleProbability_fixed_overweight (n m : ℕ) (hm : n<m) :
    exactCycleProbability n 1 m=0 := by
  rw [exactCycleProbability_group]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨haF,hma⟩ := Finset.mem_filter.mp ha
  have hle : Finsupp.single 1 m≤a := Finsupp.single_le_iff.mpr (by rw [hma])
  have hw := cycleProfileWeight_mono hle
  have hwa : cycleProfileWeight (Finsupp.single 1 m)=m := by
    by_cases hm0 : m=0
    · simp [hm0,cycleProfileWeight]
    · rw [cycleProfileWeight,Finsupp.support_single_ne_zero _ hm0]
      simp
  rw [hwa, (feasibleCycleProfiles_iff n a).mp haF |>.2] at hw
  omega

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem cycleProfile_fixed_zero_iff_derangement (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleProfile σ 1=0 ↔ σ ∈ derangements (Fin n) := by
  rw [cycleProfile_fixedPoints,mem_derangements_iff_fixedPoints_eq_empty]
  simp only [Fintype.card_eq_zero_iff]
  exact Set.isEmpty_coe_sort

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactCycleProbability_derangement (n : ℕ) :
    exactCycleProbability n 1 0=(numDerangements n:ℚ)/(n.factorial:ℚ) := by
  rw [exactCycleProbability_card]
  simp only [cycleProfile_fixed_zero_iff_derangement]
  rw [← Fintype.card_of_finset' (p := derangements (Fin n))]
  · rw [card_derangements_eq_numDerangements,Fintype.card_fin]
  · simp

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem derangement_restricted_count (n : ℕ) :
    cycleRestrictedCount {j : ℕ | j≠1} n=numDerangements n := by
  classical
  unfold cycleRestrictedCount
  have h : ∀ σ : Equiv.Perm (Fin n),
      (∀ j ∈ (cycleProfile σ).support, j ∈ ({j : ℕ | j≠1} : Set ℕ)) ↔
        σ ∈ derangements (Fin n) := by
    intro σ
    rw [← cycleProfile_fixed_zero_iff_derangement]
    constructor
    · intro hh
      by_contra hne
      exact hh 1 (Finsupp.mem_support_iff.mpr hne) rfl
    · intro hz j hj he
      subst j
      exact Finsupp.mem_support_iff.mp hj hz
  simp_rw [h]
  rw [← Fintype.card_of_finset' (p := derangements (Fin n))]
  · rw [card_derangements_eq_numDerangements,Fintype.card_fin]
  · simp

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem derangement_alternating_sum (n : ℕ) :
    (numDerangements n:ℝ)/(n.factorial:ℝ) =
      ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k/(k.factorial:ℝ) := by
  rw [← Int.cast_natCast,numDerangements_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h_le : k≤n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div,add_tsub_cancel_of_le h_le]
  push_cast [Nat.factorial_dvd_factorial h_le]
  field_simp

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactFixedPointProbability (n m : ℕ) (hm : m≤n) :
    (exactCycleProbability n 1 m : ℝ) =
      (1/(m.factorial:ℝ))*
      ∑ k ∈ Finset.range (n-m+1), (-1:ℝ)^k/(k.factorial:ℝ) := by
  rw [exactCycleProbability_fixed_remove n m hm,exactCycleProbability_derangement]
  push_cast
  rw [derangement_alternating_sum]
  ring

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem derangement_alternating_error (n : ℕ) :
    |(∑ k ∈ Finset.range (n+1), (-1:ℝ)^k/(k.factorial:ℝ)) - Real.exp (-1)| ≤
      1/((n+1).factorial:ℝ) := by
  have hs : Summable (fun k : ℕ => (1:ℝ)/(k.factorial:ℝ)) := by
    simpa [one_pow] using (NormedSpace.expSeries_div_hasSum_exp (1:ℝ)).summable
  have ha : Antitone (fun k : ℕ => (1:ℝ)/(k.factorial:ℝ)) := by
    intro a b hab
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le hab)
  have hx := alternating_series_error_bound _ ha hs (n+1)
  have he : (∑' k : ℕ, (-1:ℝ)^k * (1/(k.factorial:ℝ)))=Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv] using (NormedSpace.expSeries_div_hasSum_exp (-1:ℝ)).tsum_eq
  rw [he,abs_sub_comm] at hx
  simpa [div_eq_mul_inv] using hx

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem exactFixedPointProbability_error (n m : ℕ) (hm : m≤n) :
    |(exactCycleProbability n 1 m : ℝ)-Real.exp (-1)/(m.factorial:ℝ)| ≤
      1/((m.factorial:ℝ)*((n-m+1).factorial:ℝ)) := by
  rw [exactFixedPointProbability n m hm]
  have he := derangement_alternating_error (n-m)
  rw [show Real.exp (-1)/(m.factorial:ℝ)=(1/(m.factorial:ℝ))*Real.exp (-1) by ring,
    ← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1/(m.factorial:ℝ))*(1/((n-m+1).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

/-- Math Workspace anchor: h-be2f77305c0b4d8c -/
theorem derangement_four : exactCycleProbability 4 1 0=3/8 := by
  rw [exactCycleProbability_derangement]
  norm_num [numDerangements,Nat.factorial]


/-- The genuine derangement count generating series. 
Math Workspace anchor: h-086622b778c41367
-/
noncomputable def derangementEGF : PowerSeries ℚ := countEGF numDerangements

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_egf_from_cycles :
    derangementEGF =
      (PowerSeries.exp ℚ).subst (cycleRestrictedArgument {j : ℕ | j≠1}) := by
  rw [derangementEGF,← cycleRestricted_egf]
  congr
  funext n
  exact (derangement_restricted_count n).symm

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_argument_derivative :
    PowerSeries.derivative ℚ (cycleRestrictedArgument {j : ℕ | j≠1}) =
      PowerSeries.X*geometricOuter := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,cycleRestrictedArgument_coeff]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [geometricOuter]
    field_simp

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_egf_derivative :
    PowerSeries.derivative ℚ derangementEGF =
      derangementEGF*(PowerSeries.X*geometricOuter) := by
  rw [derangement_egf_from_cycles,PowerSeries.derivative_subst _
    (PowerSeries.HasSubst.of_constantCoeff_zero (by
      change (cycleRestrictedArgument {j : ℕ | j≠1}).constantCoeff=0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,cycleRestrictedArgument_coeff]
      simp)),PowerSeries.derivative_exp,derangement_argument_derivative]

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_egf_ode :
    (1-PowerSeries.X)*PowerSeries.derivative ℚ derangementEGF =
      PowerSeries.X*derangementEGF := by
  rw [derangement_egf_derivative]
  calc
    _ = PowerSeries.X * derangementEGF *
          (geometricOuter*(1-PowerSeries.X)) := by ring
    _ = _ := by rw [geometricOuter_inv_identity,mul_one]

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_negative_factor_derivative :
    PowerSeries.derivative ℚ (derangementEGF*(1-PowerSeries.X)) =
      -(derangementEGF*(1-PowerSeries.X)) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    map_sub,PowerSeries.derivative_X,show PowerSeries.derivative ℚ 1=0 by simp,
    zero_sub,mul_neg,mul_one,derangement_egf_ode]
  ring

/-- e^{-X} is the actual negated-input exponential series. 
Math Workspace anchor: h-086622b778c41367
-/
noncomputable def negativeExpSeries : PowerSeries ℚ :=
  PowerSeries.evalNegHom (PowerSeries.exp ℚ)

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem negativeExpSeries_coeff (n : ℕ) :
    PowerSeries.coeff n negativeExpSeries = (-1:ℚ)^n/(n.factorial:ℚ) := by
  simp [negativeExpSeries,PowerSeries.evalNegHom,PowerSeries.rescale,PowerSeries.exp,
    div_eq_mul_inv]

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem negativeExpSeries_derivative :
    PowerSeries.derivative ℚ negativeExpSeries = -negativeExpSeries := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,map_neg,negativeExpSeries_coeff,
    negativeExpSeries_coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_egf_negative_factor :
    derangementEGF*(1-PowerSeries.X)=negativeExpSeries := by
  apply PowerSeries.ext
  intro n
  induction n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff,map_mul,map_sub,map_one,
      PowerSeries.constantCoeff_X,sub_zero,mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff,derangementEGF,countEGF_coeff,
      negativeExpSeries_coeff]
    simp
  | succ n ih =>
    have h1 := congrArg (PowerSeries.coeff n) derangement_negative_factor_derivative
    have h2 := congrArg (PowerSeries.coeff n) negativeExpSeries_derivative
    rw [PowerSeries.coeff_derivative,map_neg,ih] at h1
    rw [PowerSeries.coeff_derivative,map_neg] at h2
    exact mul_right_cancel₀ (by positivity : (n:ℚ)+1≠0) (h1.trans h2.symm)

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_egf_product :
    derangementEGF=negativeExpSeries*geometricOuter := by
  calc
    derangementEGF = derangementEGF*(geometricOuter*(1-PowerSeries.X)) := by
      rw [geometricOuter_inv_identity,mul_one]
    _ = negativeExpSeries*geometricOuter := by rw [← derangement_egf_negative_factor]; ring

/-- The recurrence independently obtained by differentiating the actual EGF,
without using the already available combinatorial Mathlib recurrence. 
Math Workspace anchor: h-086622b778c41367
-/
theorem derangement_egf_recurrence (n : ℕ) :
    numDerangements (n+2)=(n+1)*(numDerangements (n+1)+numDerangements n) := by
  have h := congrArg (PowerSeries.coeff (n+1)) derangement_egf_ode
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul] at h
  simp only [PowerSeries.coeff_derivative,derangementEGF,countEGF_coeff,Nat.cast_succ] at h
  rw [Nat.factorial_succ (n+1),Nat.factorial_succ n] at h
  push_cast at h
  have hf : (n.factorial:ℚ)≠0 := by positivity
  have hn : (n:ℚ)+1≠0 := by positivity
  have hn' : (n:ℚ)+1+1≠0 := by positivity
  field_simp at h
  have hr : (numDerangements (n+2):ℚ) =
      ((n:ℚ)+1)*((numDerangements (n+1):ℚ)+(numDerangements n:ℚ)) := by
    nlinarith
  exact_mod_cast hr

/-- Math Workspace anchor: h-086622b778c41367 -/
theorem derangement_egf_values :
    numDerangements 0=1 ∧ numDerangements 1=0 ∧
    numDerangements 2=1 ∧ numDerangements 3=2 ∧ numDerangements 4=9 ∧
    numDerangements 5=44 ∧ numDerangements 6=265 := by
  have h0 : numDerangements 0=1 := numDerangements_zero
  have h1 : numDerangements 1=0 := numDerangements_one
  have h2 : numDerangements 2=1 := by
    have h := derangement_egf_recurrence 0
    rw [h1,h0] at h
    exact h
  have h3 : numDerangements 3=2 := by
    have h := derangement_egf_recurrence 1
    rw [h2,h1] at h
    exact h
  have h4 : numDerangements 4=9 := by
    have h := derangement_egf_recurrence 2
    rw [h3,h2] at h
    exact h
  have h5 : numDerangements 5=44 := by
    have h := derangement_egf_recurrence 3
    rw [h4,h3] at h
    exact h
  have h6 : numDerangements 6=265 := by
    have h := derangement_egf_recurrence 4
    rw [h5,h4] at h
    exact h
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

/-- Independent evaluation by the alternating partial sum, not the EGF recurrence. 
Math Workspace anchor: h-086622b778c41367
-/
theorem derangement_six_alternating : numDerangements 6=265 := by
  have h := derangement_alternating_sum 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hp : (numDerangements 6:ℝ)=265 := by linarith
  exact_mod_cast hp

end MathLibrary.AnalyticCombinatorics
