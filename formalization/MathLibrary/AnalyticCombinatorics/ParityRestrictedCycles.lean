import MathLibrary.AnalyticCombinatorics.SmallCyclePointwise
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv Filter
open scoped Classical Topology Asymptotics

/-- Actual uniform-permutation event masses, not merely candidate coefficients. 
Math Workspace anchor: h-f90d19397b84398f
-/
noncomputable def allEvenCycleProbability (n : ℕ) : ℚ :=
  (cycleRestrictedCount {j : ℕ | Even j} n:ℚ)/(n.factorial:ℚ)

/-- Math Workspace anchor: h-f90d19397b84398f -/
noncomputable def allOddCycleProbability (n : ℕ) : ℚ :=
  (cycleRestrictedCount {j : ℕ | Odd j} n:ℚ)/(n.factorial:ℚ)

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem allEvenCycleProbability_event (n : ℕ) :
    allEvenCycleProbability n =
      (((univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => ∀ j ∈ (cycleProfile σ).support, Even j)).card:ℚ)/(n.factorial:ℚ) := by
  rw [allEvenCycleProbability,cycleRestrictedCount]
  congr!

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem allOddCycleProbability_event (n : ℕ) :
    allOddCycleProbability n =
      (((univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => ∀ j ∈ (cycleProfile σ).support, Odd j)).card:ℚ)/(n.factorial:ℚ) := by
  rw [allOddCycleProbability,cycleRestrictedCount]
  congr!

/-- Math Workspace anchor: h-f90d19397b84398f -/
noncomputable def evenCycleEGF : PowerSeries ℚ :=
  countEGF (cycleRestrictedCount {j : ℕ | Even j})

/-- Math Workspace anchor: h-f90d19397b84398f -/
noncomputable def oddCycleEGF : PowerSeries ℚ :=
  countEGF (cycleRestrictedCount {j : ℕ | Odd j})

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_coeff (n : ℕ) :
    PowerSeries.coeff n evenCycleEGF=allEvenCycleProbability n := countEGF_coeff _ _

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem oddCycleEGF_coeff (n : ℕ) :
    PowerSeries.coeff n oddCycleEGF=allOddCycleProbability n := countEGF_coeff _ _

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem restrictedCycleCount_zero (L : Set ℕ) : cycleRestrictedCount L 0=1 := by
  simp [cycleRestrictedCount,cycleProfile_empty]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_constant : evenCycleEGF.constantCoeff=1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,evenCycleEGF_coeff,allEvenCycleProbability,restrictedCycleCount_zero]
  simp

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem oddCycleEGF_constant : oddCycleEGF.constantCoeff=1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,oddCycleEGF_coeff,allOddCycleProbability,restrictedCycleCount_zero]
  simp

/-- Genuine formal geometric series 1/(1-X^2). 
Math Workspace anchor: h-f90d19397b84398f
-/
noncomputable def parityGeometric : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if Even n then 1 else 0)

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem parityGeometric_coeff (n : ℕ) :
    PowerSeries.coeff n parityGeometric=if Even n then (1:ℚ) else 0 := PowerSeries.coeff_mk _ _

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem parityGeometric_inverse : parityGeometric*(1-PowerSeries.X^2)=1 := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_one,
    parityGeometric_coeff,parityGeometric_coeff]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [show 2≤n+1+1 by omega,if_true,show n+1+1-2=n by omega,
        Nat.succ_ne_zero,if_false,Nat.even_add_one,not_not,sub_self]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleArgument_derivative :
    PowerSeries.derivative ℚ (cycleRestrictedArgument {j : ℕ | Even j}) =
      PowerSeries.X*parityGeometric := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,cycleRestrictedArgument_coeff]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,parityGeometric_coeff]
    simp only [Nat.add_one_ne_zero,if_false,Set.mem_setOf_eq,Nat.even_add_one,not_not,
      Nat.cast_succ]
    by_cases h : Even n
    · rw [if_pos h,if_pos h,inv_mul_cancel₀ (by positivity)]
    · rw [if_neg h,if_neg h,zero_mul]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem oddCycleArgument_derivative :
    PowerSeries.derivative ℚ (cycleRestrictedArgument {j : ℕ | Odd j})=parityGeometric := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative,cycleRestrictedArgument_coeff,parityGeometric_coeff]
  simp only [Nat.add_one_ne_zero,if_false,Set.mem_setOf_eq,Nat.odd_add_one,Nat.not_odd_iff_even,Nat.cast_succ]
  by_cases h : Even n
  · rw [if_pos h,if_pos h,inv_mul_cancel₀ (by positivity)]
  · rw [if_neg h,if_neg h,zero_mul]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_derivative :
    PowerSeries.derivative ℚ evenCycleEGF=
      evenCycleEGF*(PowerSeries.X*parityGeometric) := by
  rw [evenCycleEGF,cycleRestricted_egf,PowerSeries.derivative_subst _
    (PowerSeries.HasSubst.of_constantCoeff_zero (by
      change (cycleRestrictedArgument {j : ℕ | Even j}).constantCoeff=0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,cycleRestrictedArgument_coeff]
      simp)),PowerSeries.derivative_exp,evenCycleArgument_derivative]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem oddCycleEGF_derivative :
    PowerSeries.derivative ℚ oddCycleEGF=oddCycleEGF*parityGeometric := by
  rw [oddCycleEGF,cycleRestricted_egf,PowerSeries.derivative_subst _
    (PowerSeries.HasSubst.of_constantCoeff_zero (by
      change (cycleRestrictedArgument {j : ℕ | Odd j}).constantCoeff=0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,cycleRestrictedArgument_coeff]
      simp)),PowerSeries.derivative_exp,oddCycleArgument_derivative]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_ode :
    (1-PowerSeries.X^2)*PowerSeries.derivative ℚ evenCycleEGF =
      PowerSeries.X*evenCycleEGF := by
  rw [evenCycleEGF_derivative]
  calc
    _ = PowerSeries.X*evenCycleEGF*(parityGeometric*(1-PowerSeries.X^2)) := by ring
    _ = _ := by rw [parityGeometric_inverse,mul_one]

/-- The actual even-cycle EGF is the constant-one inverse square root
of 1-X² (the branch at zero appearing in the source). 
Math Workspace anchor: h-f90d19397b84398f
-/
theorem evenCycleEGF_inverse_square_root :
    (1-PowerSeries.X^2)*evenCycleEGF^2=1 := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,
      PowerSeries.derivative_pow,PowerSeries.derivative_pow,
      PowerSeries.derivative_X,show PowerSeries.derivative ℚ 1=0 by simp]
    norm_num
    calc
      _ = 2*evenCycleEGF*((1-PowerSeries.X^2)*PowerSeries.derivative ℚ evenCycleEGF-
        PowerSeries.X*evenCycleEGF) := by ring
      _ = 0 := by rw [evenCycleEGF_ode,sub_self,mul_zero]
  · simp [evenCycleEGF_constant]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_inverse_square_root_unique (S : PowerSeries ℚ)
    (hc : S.constantCoeff=1) (hs : (1-PowerSeries.X^2)*S^2=1) :
    S=evenCycleEGF := by
  have h1 : S^2=evenCycleEGF^2 := by
    apply mul_left_cancel₀ (by
      intro hz
      have := congrArg PowerSeries.constantCoeff hz
      simp at this : (1-PowerSeries.X^2 : PowerSeries ℚ)≠0)
    rw [hs,evenCycleEGF_inverse_square_root]
  have h2 : (S-evenCycleEGF)*(S+evenCycleEGF)=0 := by
    rw [mul_comm,← sq_sub_sq,h1,sub_self]
  rcases mul_eq_zero.mp h2 with h|h
  · exact sub_eq_zero.mp h
  · have hh := congrArg PowerSeries.constantCoeff h
    simp [hc,evenCycleEGF_constant] at hh

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem oddCycleEGF_product_derivative :
    PowerSeries.derivative ℚ ((1+PowerSeries.X)*evenCycleEGF) =
      ((1+PowerSeries.X)*evenCycleEGF)*parityGeometric := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,PowerSeries.derivative_X,
    show PowerSeries.derivative ℚ 1=0 by simp,zero_add,mul_one,evenCycleEGF_derivative]
  have he : evenCycleEGF=evenCycleEGF*(parityGeometric*(1-PowerSeries.X^2)) := by
    rw [parityGeometric_inverse,mul_one]
  calc
    _ = evenCycleEGF*(parityGeometric*(1-PowerSeries.X^2))+
      (1+PowerSeries.X)*(evenCycleEGF*(PowerSeries.X*parityGeometric)) := by rw [← he]; ring
    _ = _ := by ring

/-- The actual odd-length EGF is (1+X) times the genuine even-length EGF. 
Math Workspace anchor: h-f90d19397b84398f
-/
theorem oddCycleEGF_product :
    oddCycleEGF=(1+PowerSeries.X)*evenCycleEGF := by
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.cast_injective (α := ℂ))
  apply complexScalarSeries_ode_unique (parityGeometric.map (Rat.castHom ℂ))
  · simp only [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map]
    simp [PowerSeries.coeff_zero_eq_constantCoeff,oddCycleEGF_constant,evenCycleEGF_constant]
  · rw [complexPowerSeries_derivative_map,oddCycleEGF_derivative,map_mul,mul_comm]
  · rw [complexPowerSeries_derivative_map,oddCycleEGF_product_derivative,map_mul]
    exact mul_comm _ _

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_coeff_zero : PowerSeries.coeff 0 evenCycleEGF=1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff,evenCycleEGF_constant]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_coeff_one : PowerSeries.coeff 1 evenCycleEGF=0 := by
  have h := congrArg (PowerSeries.coeff 0) evenCycleEGF_ode
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_derivative] at h
  simpa using h

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_coeff_recurrence (n : ℕ) :
    PowerSeries.coeff (n+2) evenCycleEGF =
      ((n+1:ℚ)/(n+2:ℚ))*PowerSeries.coeff n evenCycleEGF := by
  have h := congrArg (PowerSeries.coeff (n+1)) evenCycleEGF_ode
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative] at h
  have hstep : PowerSeries.coeff (n+2) evenCycleEGF*(n+2:ℚ) =
      (n+1:ℚ)*PowerSeries.coeff n evenCycleEGF := by
    cases n with
    | zero => norm_num at h ⊢; exact h
    | succ n =>
      rw [if_pos (by omega),show n+1+1-2=n by omega,PowerSeries.coeff_derivative] at h
      push_cast at h
      push_cast
      linarith
  have hn : (n+2:ℚ)≠0 := by positivity
  field_simp
  nlinarith

/-- Math Workspace anchor: h-f90d19397b84398f -/
noncomputable def centralCycleCoefficient (m : ℕ) : ℚ :=
  (m.centralBinom:ℚ)/4^m

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem centralCycleCoefficient_zero : centralCycleCoefficient 0=1 := by
  norm_num [centralCycleCoefficient,Nat.centralBinom]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem centralCycleCoefficient_recurrence (m : ℕ) :
    centralCycleCoefficient (m+1) =
      ((2*(m:ℚ)+1)/(2*(m:ℚ)+2))*centralCycleCoefficient m := by
  have h : ((m+1:ℕ):ℚ)*((m+1).centralBinom:ℚ)=
      2*(2*(m:ℚ)+1)*(m.centralBinom:ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [centralCycleCoefficient,centralCycleCoefficient,pow_succ]
  push_cast at h
  field_simp
  nlinarith

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_even_coeff (m : ℕ) :
    PowerSeries.coeff (2*m) evenCycleEGF=centralCycleCoefficient m := by
  induction m with
  | zero => simp [evenCycleEGF_coeff_zero,centralCycleCoefficient_zero]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,evenCycleEGF_coeff_recurrence,ih,
      centralCycleCoefficient_recurrence]
    push_cast
    ring

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem evenCycleEGF_odd_coeff (m : ℕ) :
    PowerSeries.coeff (2*m+1) evenCycleEGF=0 := by
  induction m with
  | zero => simp [evenCycleEGF_coeff_one]
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+2 by omega,evenCycleEGF_coeff_recurrence,ih,mul_zero]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem oddCycleEGF_even_coeff (m : ℕ) :
    PowerSeries.coeff (2*m) oddCycleEGF=centralCycleCoefficient m := by
  rw [oddCycleEGF_product,add_mul,one_mul,map_add,evenCycleEGF_even_coeff]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2*(m+1)=2*m+1+1 by omega,PowerSeries.coeff_succ_X_mul,evenCycleEGF_odd_coeff,add_zero]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem oddCycleEGF_odd_coeff (m : ℕ) :
    PowerSeries.coeff (2*m+1) oddCycleEGF=centralCycleCoefficient m := by
  rw [oddCycleEGF_product,add_mul,one_mul,map_add,PowerSeries.coeff_succ_X_mul,
    evenCycleEGF_odd_coeff,evenCycleEGF_even_coeff,zero_add]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem parityRestrictedCycleProbabilities (m : ℕ) :
    allEvenCycleProbability (2*m)=((2*m).choose m:ℚ)/4^m ∧
    allEvenCycleProbability (2*m+1)=0 ∧
    allOddCycleProbability (2*m)=((2*m).choose m:ℚ)/4^m ∧
    allOddCycleProbability (2*m+1)=((2*m).choose m:ℚ)/4^m := by
  simp only [← evenCycleEGF_coeff,← oddCycleEGF_coeff,evenCycleEGF_even_coeff,
    evenCycleEGF_odd_coeff,oddCycleEGF_even_coeff,oddCycleEGF_odd_coeff,
    centralCycleCoefficient,Nat.centralBinom_eq_two_mul_choose,and_self]


/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem centralCycleCoefficient_real_factorials (m : ℕ) :
    (centralCycleCoefficient m:ℝ) =
      ((2*m).factorial:ℝ)/(m.factorial:ℝ)^2/4^m := by
  have hn : m≤2*m := by omega
  have h := Nat.choose_mul_factorial_mul_factorial hn
  rw [show 2*m-m=m by omega,← Nat.centralBinom_eq_two_mul_choose] at h
  have hr : (m.centralBinom:ℝ)*(m.factorial:ℝ)*(m.factorial:ℝ)=
      ((2*m).factorial:ℝ) := by exact_mod_cast h
  rw [centralCycleCoefficient]
  push_cast
  field_simp
  nlinarith

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem stirlingSeq_square_coeff (m : ℕ) :
    Stirling.stirlingSeq m^2 =
      (m.factorial:ℝ)^2/(2*(m:ℝ)*(((m:ℝ)/Real.exp 1)^m)^2) := by
  rw [Stirling.stirlingSeq,div_pow,mul_pow,Real.sq_sqrt (by positivity)]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem stirlingSeq_double_coeff (m : ℕ) :
    Stirling.stirlingSeq (2*m) =
      ((2*m).factorial:ℝ)/( (2*Real.sqrt (m:ℝ))*(4^m*(((m:ℝ)/Real.exp 1)^m)^2)) := by
  have hs : Real.sqrt (2*((2*m:ℕ):ℝ)) = 2*Real.sqrt (m:ℝ) := by
    push_cast
    rw [show 2*(2*(m:ℝ))=4*(m:ℝ) by ring,Real.sqrt_mul (by norm_num : 0≤(4:ℝ))]
    have h4 : Real.sqrt (4:ℝ)=2 := by
      convert Real.sqrt_sq (by norm_num : 0≤(2:ℝ)) using 1
      norm_num
    rw [h4]
  have hp : (((2*m:ℕ):ℝ)/Real.exp 1)^(2*m) =
      4^m*(((m:ℝ)/Real.exp 1)^m)^2 := by
    push_cast
    rw [show 2*(m:ℝ)/Real.exp 1=2*((m:ℝ)/Real.exp 1) by ring,mul_pow,
      pow_mul (2:ℝ) 2 m,← pow_mul ((m:ℝ)/Real.exp 1) m 2,Nat.mul_comm m 2]
    norm_num
  rw [Stirling.stirlingSeq,hs,hp]

/-- Exact bridge to Mathlib's Stirling normalization; no use of a
pre-existing central-binomial asymptotic as a black box. 
Math Workspace anchor: h-f90d19397b84398f
-/
theorem centralCycleCoefficient_stirling_bridge (m : ℕ) (hm : 0<m) :
    (centralCycleCoefficient m:ℝ)*Real.sqrt (m:ℝ) =
      Stirling.stirlingSeq (2*m)/(Stirling.stirlingSeq m)^2 := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  rw [centralCycleCoefficient_real_factorials,stirlingSeq_double_coeff,stirlingSeq_square_coeff]
  have hb : ((m:ℝ)/Real.exp 1)≠0 := by positivity
  have hs : Real.sqrt (m:ℝ)≠0 := by positivity
  field_simp
  rw [← Real.sq_sqrt hmR.le,Real.sqrt_sq (Real.sqrt_nonneg _)]

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem centralCycleCoefficient_stirling_normalized (m : ℕ) (hm : 0<m) :
    (centralCycleCoefficient m:ℝ)/(1/Real.sqrt (Real.pi*(m:ℝ))) =
      Real.sqrt Real.pi*Stirling.stirlingSeq (2*m)/(Stirling.stirlingSeq m)^2 := by
  rw [one_div,div_inv_eq_mul,Real.sqrt_mul Real.pi_nonneg]
  calc
    _ = Real.sqrt Real.pi*((centralCycleCoefficient m:ℝ)*Real.sqrt (m:ℝ)) := by ring
    _ = _ := by rw [centralCycleCoefficient_stirling_bridge m hm]; ring

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem centralCycleCoefficient_stirling :
    (fun m : ℕ => (centralCycleCoefficient m:ℝ)) ~[atTop]
      (fun m => 1/Real.sqrt (Real.pi*(m:ℝ))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (2*m)) atTop
      (𝓝 (Real.sqrt Real.pi)) := hs.comp (tendsto_id.const_mul_atTop' (by decide : 0<(2:ℕ)))
  have hlim := (h2.const_mul (Real.sqrt Real.pi)).div (hs.pow 2) (by positivity)
  rw [show Real.sqrt Real.pi*Real.sqrt Real.pi/(Real.sqrt Real.pi)^2=1 by
    rw [← pow_two,div_self (by positivity)]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (centralCycleCoefficient_stirling_normalized m hm).symm

/-- All three nonzero parity subsequences have the original Stirling leading term. 
Math Workspace anchor: h-f90d19397b84398f
-/
theorem parityRestrictedCycles_stirling :
    ((fun m : ℕ => (allEvenCycleProbability (2*m):ℝ)) ~[atTop]
        (fun m => 1/Real.sqrt (Real.pi*(m:ℝ)))) ∧
    ((fun m : ℕ => (allOddCycleProbability (2*m):ℝ)) ~[atTop]
        (fun m => 1/Real.sqrt (Real.pi*(m:ℝ)))) ∧
    ((fun m : ℕ => (allOddCycleProbability (2*m+1):ℝ)) ~[atTop]
        (fun m => 1/Real.sqrt (Real.pi*(m:ℝ)))) := by
  have hE (m : ℕ) : allEvenCycleProbability (2*m)=centralCycleCoefficient m :=
    (evenCycleEGF_coeff _).symm.trans (evenCycleEGF_even_coeff m)
  have hO (m : ℕ) : allOddCycleProbability (2*m)=centralCycleCoefficient m :=
    (oddCycleEGF_coeff _).symm.trans (oddCycleEGF_even_coeff m)
  have hO' (m : ℕ) : allOddCycleProbability (2*m+1)=centralCycleCoefficient m :=
    (oddCycleEGF_coeff _).symm.trans (oddCycleEGF_odd_coeff m)
  simp_rw [hE,hO,hO']
  exact ⟨centralCycleCoefficient_stirling,centralCycleCoefficient_stirling,
    centralCycleCoefficient_stirling⟩

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem centralCycleCoefficient_pos (m : ℕ) : 0<centralCycleCoefficient m := by
  unfold centralCycleCoefficient
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos m) (by positivity)

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem parityRestrictedEvents_disjoint (n : ℕ) (hn : 0<n) (σ : Equiv.Perm (Fin n)) :
    ¬((∀ j ∈ (cycleProfile σ).support, Even j) ∧
      (∀ j ∈ (cycleProfile σ).support, Odd j)) := by
  rintro ⟨hE,hO⟩
  have h : (cycleProfile σ).support=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact (Nat.not_even_iff_odd.mpr (hO j hj)) (hE j hj)
  have hz := Finsupp.support_eq_empty.mp h
  have hw := cycleProfileWeight_actual σ
  rw [hz,Fintype.card_fin] at hw
  simp [cycleProfileWeight] at hw
  omega

/-- Math Workspace anchor: h-f90d19397b84398f -/
theorem centralBinomial_stirling_equivalent :
    (fun m : ℕ => (m.centralBinom:ℝ)) ~[atTop]
      (fun m => (4:ℝ)^m/Real.sqrt (Real.pi*(m:ℝ))) := by
  have hpow : (fun m : ℕ => (4:ℝ)^m) ~[atTop] (fun m => (4:ℝ)^m) :=
    Asymptotics.IsEquivalent.refl
  have h := centralCycleCoefficient_stirling.mul hpow
  convert h using 1
  · funext m
    simp [centralCycleCoefficient,Pi.mul_apply]
  · funext m
    simp only [Pi.mul_apply]
    ring

end MathLibrary.AnalyticCombinatorics
