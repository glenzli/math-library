import MathLibrary.AnalyticCombinatorics.FixedPointLaw
import MathLibrary.AnalyticCombinatorics.TotalCycleBernoulli

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv
open scoped Classical

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem cycleProfileWeight_single_general (j k : ℕ) :
    cycleProfileWeight (Finsupp.single j k)=j*k := by
  by_cases hk : k=0
  · simp [hk,cycleProfileWeight]
  · rw [cycleProfileWeight,Finsupp.support_single_ne_zero _ hk]
    simp

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem cycleProfile_coordinate_mass (a : ℕ →₀ ℕ) (j : ℕ) :
    j*a j≤cycleProfileWeight a := by
  rw [← cycleProfileWeight_single_general]
  exact cycleProfileWeight_mono (Finsupp.single_le_iff.mpr le_rfl)

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem cycleProfile_zero_mass (a : ℕ →₀ ℕ) (h0 : a 0=0)
    (hw : cycleProfileWeight a=0) : a=0 := by
  ext j
  by_cases hj : j=0
  · simpa [hj] using h0
  · have h := cycleProfile_coordinate_mass a j
    rw [hw,Nat.le_zero,Nat.mul_eq_zero] at h
    simpa [hj] using h

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem cycleProfile_complete_mass (n : ℕ) (a b : ℕ →₀ ℕ)
    (ha0 : a 0=0) (hle : b≤a)
    (ha : cycleProfileWeight a=n) (hb : cycleProfileWeight b=n) : a=b := by
  have hsum : a-b+b=a := tsub_add_cancel_of_le hle
  have hw := congrArg cycleProfileWeight hsum
  rw [cycleProfileWeight_add,ha,hb] at hw
  have hzero : cycleProfileWeight (a-b)=0 := by omega
  have hz : (a-b) 0=0 := by simp [Finsupp.tsub_apply,ha0]
  rw [cycleProfile_zero_mass _ hz hzero,zero_add] at hsum
  exact hsum.symm

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
noncomputable def eight224Profile : ℕ →₀ ℕ :=
  Finsupp.single 2 2+Finsupp.single 4 1

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight224Profile_support : eight224Profile.support={2,4} := by
  ext j
  by_cases h2 : j=2
  · subst j
    simp [eight224Profile,Finsupp.mem_support_iff,Finsupp.add_apply]
  · by_cases h4 : j=4
    · subst j
      simp [eight224Profile,Finsupp.mem_support_iff,Finsupp.add_apply]
    · simp [eight224Profile,Finsupp.mem_support_iff,Finsupp.add_apply,
        Finsupp.single_eq_of_ne h2,Finsupp.single_eq_of_ne h4,h2,h4]

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight224Profile_weight : cycleProfileWeight eight224Profile=8 := by
  rw [eight224Profile,cycleProfileWeight_add,cycleProfileWeight_single_general,
    cycleProfileWeight_single_general]

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight224Profile_exact_event (σ : Equiv.Perm (Fin 8)) :
    (cycleProfile σ 2=2 ∧ cycleProfile σ 4=1) ↔ cycleProfile σ=eight224Profile := by
  constructor
  · rintro ⟨h2,h4⟩
    have hle : eight224Profile≤cycleProfile σ := by
      intro j
      by_cases hj2 : j=2
      · subst j
        simp [eight224Profile,Finsupp.add_apply,h2]
      · by_cases hj4 : j=4
        · subst j
          simp [eight224Profile,Finsupp.add_apply,h4]
        · simp [eight224Profile,Finsupp.add_apply,Finsupp.single_eq_of_ne hj2,
            Finsupp.single_eq_of_ne hj4]
    exact cycleProfile_complete_mass 8 _ _ (cycleProfile_zero_index σ) hle
      (by rw [cycleProfileWeight_actual,Fintype.card_fin]) eight224Profile_weight
  · intro h
    rw [h]
    simp [eight224Profile,Finsupp.add_apply]

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight224_count :
    ((univ : Finset (Equiv.Perm (Fin 8))).filter (fun σ =>
      cycleProfile σ 2=2 ∧ cycleProfile σ 4=1)).card=1260 := by
  simp_rw [eight224Profile_exact_event]
  change cycleProfileCard 8 eight224Profile=1260
  rw [cycleProfile_card_exact _ _ (by simp [eight224Profile,Finsupp.add_apply]),
    eight224Profile_weight,if_pos rfl,cycleProfileDenominator,eight224Profile_support]
  norm_num [eight224Profile,Finsupp.add_apply,Nat.factorial]

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem actual_cycle_coordinate_mass (n j : ℕ) (σ : Equiv.Perm (Fin n)) :
    j*cycleProfile σ j≤n := by
  simpa [cycleProfileWeight_actual,Fintype.card_fin] using
    cycleProfile_coordinate_mass (cycleProfile σ) j

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem two_no_three : exactCycleProbability 2 3 0=1 := by
  rw [exactCycleProbability]
  have hz (a : Equiv.Perm (Fin 2)) : cycleProfile a 3=0 := by
    have h := actual_cycle_coordinate_mass 2 3 a
    omega
  unfold cycleProfileExpectation
  simp [hz,Fintype.card_perm,Nat.factorial]

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem five_three_one : exactCycleProbability 5 3 1=1/3 := by
  have h := exactCycleProbability_remove 5 3 0 (by decide) (by decide)
  norm_num at h
  rw [two_no_three] at h
  linarith

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem five_no_three : exactCycleProbability 5 3 0=2/3 := by
  have hsum : exactCycleProbability 5 3 0+exactCycleProbability 5 3 1=1 := by
    unfold exactCycleProbability cycleProfileExpectation
    rw [← add_div,← Finset.sum_add_distrib]
    have hh (σ : Equiv.Perm (Fin 5)) :
        (if cycleProfile σ 3=0 then (1:ℚ) else 0)+
          (if cycleProfile σ 3=1 then 1 else 0)=1 := by
      have h := actual_cycle_coordinate_mass 5 3 σ
      have h' : cycleProfile σ 3=0 ∨ cycleProfile σ 3=1 := by omega
      rcases h' with h'|h' <;> simp [h']
    simp [hh,Fintype.card_perm,Nat.factorial]
  rw [five_three_one] at hsum
  linarith

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight_three_one : exactCycleProbability 8 3 1=2/9 := by
  have h := exactCycleProbability_remove 8 3 0 (by decide) (by decide)
  norm_num at h
  rw [five_no_three] at h
  linarith

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight_three_two : exactCycleProbability 8 3 2=1/18 := by
  have h := exactCycleProbability_remove 8 3 1 (by decide) (by decide)
  norm_num at h
  rw [five_three_one] at h
  linarith

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem five_three_one_count :
    ((univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => cycleProfile σ 3=1)).card=40 := by
  have h := five_three_one
  rw [exactCycleProbability_card] at h
  norm_num [Nat.factorial] at h
  have hr : ((((univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => cycleProfile σ 3=1)).card):ℚ)=40 := by linarith
  exact_mod_cast hr

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem five_no_three_count :
    ((univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => cycleProfile σ 3=0)).card=80 := by
  have h := five_no_three
  rw [exactCycleProbability_card] at h
  norm_num [Nat.factorial] at h
  have hr : ((((univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => cycleProfile σ 3=0)).card):ℚ)=80 := by linarith
  exact_mod_cast hr

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight_three_one_count :
    ((univ : Finset (Equiv.Perm (Fin 8))).filter
      (fun σ => cycleProfile σ 3=1)).card=8960 := by
  have h := eight_three_one
  rw [exactCycleProbability_card] at h
  norm_num [Nat.factorial] at h
  have hr : ((((univ : Finset (Equiv.Perm (Fin 8))).filter
      (fun σ => cycleProfile σ 3=1)).card):ℚ)=8960 := by linarith
  exact_mod_cast hr

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight_three_two_count :
    ((univ : Finset (Equiv.Perm (Fin 8))).filter
      (fun σ => cycleProfile σ 3=2)).card=2240 := by
  have h := eight_three_two
  rw [exactCycleProbability_card] at h
  norm_num [Nat.factorial] at h
  have hr : ((((univ : Finset (Equiv.Perm (Fin 8))).filter
      (fun σ => cycleProfile σ 3=2)).card):ℚ)=2240 := by linarith
  exact_mod_cast hr

/-- A genuinely marked occurrence is a permutation and an index among
its actual length-three cycles; its fiber has exactly C3(σ) choices. 
Math Workspace anchor: h-3eeaa992e3b56d74
-/
abbrev MarkedThreeCycle (n : ℕ) : Type := Σ σ : Equiv.Perm (Fin n), Fin (cycleProfile σ 3)

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem markedThreeCycle_card (n : ℕ) (hn : 3≤n) :
    (Fintype.card (MarkedThreeCycle n):ℚ)=(n.factorial:ℚ)/3 := by
  unfold MarkedThreeCycle
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Nat.cast_sum]
  have h := cycleExpectedCount n 3 (by decide)
  rw [if_pos hn,cycleProfileExpectation] at h
  field_simp at h ⊢
  norm_num only [Nat.cast_ofNat] at h
  linarith

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight_marked_overcount :
    Fintype.card (MarkedThreeCycle 8)=13440 ∧
      Fintype.card (MarkedThreeCycle 8) =
      ((univ : Finset (Equiv.Perm (Fin 8))).filter
        (fun σ => cycleProfile σ 3=1)).card+
      2*((univ : Finset (Equiv.Perm (Fin 8))).filter
        (fun σ => cycleProfile σ 3=2)).card := by
  have h := markedThreeCycle_card 8 (by decide)
  have hn : ((Nat.factorial 8:ℚ)/3)=13440 := by norm_num [Nat.factorial]
  rw [hn] at h
  have hc : Fintype.card (MarkedThreeCycle 8)=13440 := by exact_mod_cast h
  constructor
  · exact hc
  · rw [hc,eight_three_one_count,eight_three_two_count]

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem eight_three_count_matches_choice :
    ((univ : Finset (Equiv.Perm (Fin 8))).filter
      (fun σ => cycleProfile σ 3=1)).card =
      Nat.choose 8 3 * 2 *
      ((univ : Finset (Equiv.Perm (Fin 5))).filter
        (fun σ => cycleProfile σ 3=0)).card := by
  rw [eight_three_one_count,five_no_three_count]
  norm_num [Nat.choose]

/-- Math Workspace anchor: h-3eeaa992e3b56d74 -/
theorem five_bad_and_unrestricted_counts :
    ((univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => cycleProfile σ 3=1)).card =
      Nat.choose 5 3*2*Nat.factorial 2 ∧
    ((univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => cycleProfile σ 3=0)).card =
      Nat.factorial 5-Nat.choose 5 3*2*Nat.factorial 2 ∧
    Fintype.card (MarkedThreeCycle 8) =
      Nat.choose 8 3*2*Nat.factorial 5 := by
  rw [five_three_one_count,five_no_three_count,eight_marked_overcount.1]
  norm_num [Nat.choose,Nat.factorial]

/-- Actual uniform mass of the integer total cycle count. 
Math Workspace anchor: h-ae48988153bbeb69
-/
noncomputable def totalCycleProbability (n k : ℕ) : ℚ :=
  (((univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => totalCycleCount σ=k)).card:ℚ)/(n.factorial:ℚ)

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleProbability_coeff (n k : ℕ) :
    totalCycleProbability n k=(totalCyclePGF n).coeff k := by
  unfold totalCycleProbability totalCyclePGF
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- Product after removing the obligatory first cycle factor. 
Math Workspace anchor: h-ae48988153bbeb69
-/
noncomputable def residualCyclePGF (n : ℕ) : Polynomial ℚ :=
  ∏ i ∈ range n, (1+Polynomial.C (((i+1:ℕ):ℚ)⁻¹)*Polynomial.X)

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem residualCyclePGF_step (n : ℕ) :
    residualCyclePGF (n+1) =
      residualCyclePGF n*(1+Polynomial.C (((n+1:ℕ):ℚ)⁻¹)*Polynomial.X) := by
  rw [residualCyclePGF,prod_range_succ,residualCyclePGF]

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCyclePGF_extracted (n : ℕ) :
    totalCyclePGF (n+1)=
      Polynomial.C (((n+1:ℕ):ℚ)⁻¹)*Polynomial.X*residualCyclePGF n := by
  induction n with
  | zero =>
    rw [totalCyclePGF_step,totalCyclePGF_zero,one_mul,cycleBernoulliFactor_ratio,
      residualCyclePGF,prod_range_zero,mul_one]
    simp
  | succ n ih =>
    rw [totalCyclePGF_step,ih,residualCyclePGF_step,cycleBernoulliFactor_ratio]
    have he : Polynomial.X+Polynomial.C ((n+1:ℕ):ℚ) =
        Polynomial.C ((n+1:ℕ):ℚ)*
          (1+Polynomial.C (((n+1:ℕ):ℚ)⁻¹)*Polynomial.X) := by
      rw [mul_add,mul_one,← mul_assoc,← map_mul,mul_inv_cancel₀ (by positivity),
        map_one,one_mul,add_comm]
    rw [he]
    have hc : Polynomial.C (((n+1:ℕ):ℚ)⁻¹)*Polynomial.C ((n+1:ℕ):ℚ)=1 := by
      rw [← map_mul,inv_mul_cancel₀ (by positivity),map_one]
    calc
      _ = (Polynomial.C (((n+1:ℕ):ℚ)⁻¹)*Polynomial.C ((n+1:ℕ):ℚ))*
          (Polynomial.C (((n+1+1:ℕ):ℚ)⁻¹)*Polynomial.X*
            (residualCyclePGF n*(1+Polynomial.C (((n+1:ℕ):ℚ)⁻¹)*Polynomial.X))) := by
              ring
      _ = _ := by rw [hc,one_mul]

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem residualCyclePGF_constant (n : ℕ) : (residualCyclePGF n).coeff 0=1 := by
  induction n with
  | zero => simp [residualCyclePGF]
  | succ n ih =>
    rw [residualCyclePGF_step,Polynomial.coeff_mul,Finset.Nat.antidiagonal_zero]
    simp [ih]

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem residualCyclePGF_linear (n : ℕ) :
    (residualCyclePGF n).coeff 1=cycleHarmonic n := by
  induction n with
  | zero => simp [residualCyclePGF,cycleHarmonic,Polynomial.coeff_one]
  | succ n ih =>
    rw [residualCyclePGF_step,mul_add,mul_one,← mul_assoc,Polynomial.coeff_add,
      Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,ih,residualCyclePGF_constant,one_mul,
      cycleHarmonic,cycleHarmonic]
    rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by
      ext j
      simp only [mem_Icc,mem_insert]
      omega,Finset.sum_insert (by simp)]
    ring

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleProbability_one (n : ℕ) :
    totalCycleProbability (n+1) 1=1/(n+1:ℚ) := by
  rw [totalCycleProbability_coeff,totalCyclePGF_extracted,mul_assoc,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul,residualCyclePGF_constant,mul_one]
  simp [one_div]

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleProbability_two (n : ℕ) :
    totalCycleProbability (n+1) 2=cycleHarmonic n/(n+1:ℚ) := by
  rw [totalCycleProbability_coeff,totalCyclePGF_extracted,mul_assoc,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul,residualCyclePGF_linear]
  push_cast
  ring

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
noncomputable def totalCycleParityProbability (n : ℕ) (even : Bool) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), if (Even (totalCycleCount σ) ↔ even=true) then 1 else 0)/
    (n.factorial:ℚ)

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleParity_true_false (n : ℕ) :
    totalCycleParityProbability n true+totalCycleParityProbability n false=1 := by
  unfold totalCycleParityProbability
  rw [← add_div,← Finset.sum_add_distrib]
  have h (σ : Equiv.Perm (Fin n)) :
      (if (Even (totalCycleCount σ) ↔ true=true) then (1:ℚ) else 0)+
      (if (Even (totalCycleCount σ) ↔ false=true) then 1 else 0)=1 := by
    by_cases h : Even (totalCycleCount σ) <;> simp [h]
  calc
    _ = (∑ _σ : Equiv.Perm (Fin n), (1:ℚ))/(n.factorial:ℚ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      exact h σ
    _ = 1 := by simp [Fintype.card_perm,Nat.factorial_ne_zero]

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleParity_eval_neg_one (n : ℕ) :
    (totalCyclePGF n).eval (-1)=
      totalCycleParityProbability n true-totalCycleParityProbability n false := by
  rw [totalCyclePGF_eval]
  unfold totalCycleParityProbability
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rcases Nat.even_or_odd (totalCycleCount σ) with h|h
  · simp [h,h.neg_pow]
  · have hne := Nat.not_even_iff_odd.mpr h
    simp [hne,h.neg_pow]

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCyclePGF_neg_one_zero (n : ℕ) (hn : 2≤n) :
    (totalCyclePGF n).eval (-1)=0 := by
  rw [totalCyclePGF_eval,totalCycle_scalarPGF_rising]
  have h : (∏ i ∈ range n, ((-1:ℚ)+(i:ℚ)))=0 := by
    apply Finset.prod_eq_zero (i := 1) (mem_range.mpr (by omega))
    norm_num
  rw [h,zero_div]

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleParity_equal (n : ℕ) (hn : 2≤n) :
    totalCycleParityProbability n true=1/2 ∧
    totalCycleParityProbability n false=1/2 := by
  have h1 := totalCycleParity_true_false n
  have h2 := totalCycleParity_eval_neg_one n
  rw [totalCyclePGF_neg_one_zero n hn] at h2
  constructor <;> linarith

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleProbability_original (n : ℕ) (hn : 2≤n) :
    totalCycleProbability n 1=1/(n:ℚ) ∧
    totalCycleProbability n 2=cycleHarmonic (n-1)/(n:ℚ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  constructor
  · simpa using totalCycleProbability_one m
  · simpa using totalCycleProbability_two m

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleParity_even_event (n : ℕ) :
    totalCycleParityProbability n true =
      (((univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => Even (totalCycleCount σ))).card:ℚ)/(n.factorial:ℚ) := by
  unfold totalCycleParityProbability
  congr 1
  simp only [iff_true]
  rw [← Finset.sum_filter]
  simp

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleParity_odd_event (n : ℕ) :
    totalCycleParityProbability n false =
      (((univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => Odd (totalCycleCount σ))).card:ℚ)/(n.factorial:ℚ) := by
  unfold totalCycleParityProbability
  congr 1
  simp only [Bool.false_eq_true,iff_false,Nat.not_even_iff_odd]
  rw [← Finset.sum_filter]
  simp

/-- Math Workspace anchor: h-ae48988153bbeb69 -/
theorem totalCycleParity_one :
    totalCycleParityProbability 1 true=0 ∧
    totalCycleParityProbability 1 false=1 := by
  have h1 := totalCycleParity_true_false 1
  have h2 := totalCycleParity_eval_neg_one 1
  have hv : (totalCyclePGF 1).eval (-1) = -1 := by
    rw [totalCyclePGF_eval,totalCycle_scalarPGF_rising]
    norm_num [Finset.prod_range_one,Nat.factorial]
  rw [hv] at h2
  constructor <;> linarith

end MathLibrary.AnalyticCombinatorics
