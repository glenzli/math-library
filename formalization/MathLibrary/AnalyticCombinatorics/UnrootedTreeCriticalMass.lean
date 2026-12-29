import MathLibrary.AnalyticCombinatorics.RootedTreeTransfer
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter PowerSeries Asymptotics ProbabilityTheory MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

/-- Math Workspace anchor: h-08c0d72870b8caae -/
theorem unrootedTree_coeff_from_rooted (n : ℕ) (hn : 0<n) :
    coeff n unrootedTreeEGF=coeff n rootedTreeEGF/(n:ℚ) := by
  rw [unrootedTreeEGF,countEGF_coeff,rootedTreeEGF,LabelledClass.egf,countEGF_coeff,rootedTree_count_product,Nat.cast_mul]
  have hn0 : (n:ℚ)≠0 := by positivity
  field_simp

/-- Math Workspace anchor: h-08c0d72870b8caae -/
theorem unrootedTree_coeff_formula (n : ℕ) (hn : 0<n) :
    coeff n unrootedTreeEGF=(n:ℚ)^(n-2)/(n.factorial:ℚ) := by
  rw [unrootedTreeEGF,countEGF_coeff]
  rcases eq_or_lt_of_le (show 1≤n by omega) with h|h
  · rw [←h,cayley_singleton_unrooted]
    norm_num
  · rw [cayley_unrooted n (by omega),Nat.cast_pow]

/-- Math Workspace anchor: h-08c0d72870b8caae -/
theorem unrootedTree_first_counts :
    labelledTreeCount 1=1 ∧ labelledTreeCount 2=1 ∧ labelledTreeCount 3=3 ∧ labelledTreeCount 4=16 := by
  rw [cayley_singleton_unrooted,cayley_unrooted 2 (by decide),cayley_unrooted 3 (by decide),cayley_unrooted 4 (by decide)]
  norm_num

/-- Math Workspace anchor: h-08c0d72870b8caae -/
theorem unrootedTree_first_coeffs :
    coeff 1 unrootedTreeEGF=1 ∧ coeff 2 unrootedTreeEGF=1/2 ∧
    coeff 3 unrootedTreeEGF=1/2 ∧ coeff 4 unrootedTreeEGF=2/3 := by
  rw [unrootedTree_coeff_from_rooted 1 (by decide),unrootedTree_coeff_from_rooted 2 (by decide),
    unrootedTree_coeff_from_rooted 3 (by decide),unrootedTree_coeff_from_rooted 4 (by decide)]
  rw [cayley_rooted_coeff 1 (by decide),cayley_rooted_coeff 2 (by decide),
    cayley_rooted_coeff 3 (by decide),cayley_rooted_coeff 4 (by decide)]
  norm_num

/-- Math Workspace anchor: h-83537dc0168603c0 -/
def criticalRootedTreeWeight (n : ℕ) : ℝ := treeCoeff n*treeRho^n

/-- Math Workspace anchor: h-83537dc0168603c0 -/
def criticalUnrootedTreeWeight (n : ℕ) : ℝ := (coeff n unrootedTreeEGF:ℚ)*treeRho^n

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_formula (n : ℕ) (hn : 0<n) :
    criticalUnrootedTreeWeight n=((n:ℝ)^(n-2)/(n.factorial:ℝ))*treeRho^n := by
  rw [criticalUnrootedTreeWeight,unrootedTree_coeff_formula n hn]
  push_cast
  rfl

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_zero : criticalUnrootedTreeWeight 0=0 := by
  simp [criticalUnrootedTreeWeight,coeff_zero_eq_constantCoeff,unrootedTreeEGF_constant]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_nonneg (n : ℕ) : 0≤criticalUnrootedTreeWeight n := by
  cases n with
  | zero => simp [criticalUnrootedTreeWeight_zero]
  | succ n => rw [criticalUnrootedTreeWeight_formula _ (by omega)]; positivity [treeRho_pos]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_pos (n : ℕ) (hn : 0<n) : 0<criticalUnrootedTreeWeight n := by
  rw [criticalUnrootedTreeWeight_formula n hn]
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  positivity [treeRho_pos]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem rootedTreeCoeff_real (n : ℕ) : ((coeff n rootedTreeEGF:ℚ):ℝ)=treeCoeff n := by
  cases n with
  | zero => simp [treeCoeff,coeff_zero_eq_constantCoeff,rootedTreeEGF_constant]
  | succ n => rw [cayley_rooted_coeff _ (by omega)]; simp [treeCoeff]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_pointing (n : ℕ) :
    (n:ℝ)*criticalUnrootedTreeWeight n=criticalRootedTreeWeight n := by
  by_cases hn : n=0
  · subst n
    simp [criticalRootedTreeWeight,treeCoeff]
  · rw [criticalUnrootedTreeWeight,criticalRootedTreeWeight,
      unrootedTree_coeff_from_rooted n (by omega)]
    push_cast
    rw [rootedTreeCoeff_real]
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn
    field_simp

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalRootedTreeWeight_summable : Summable criticalRootedTreeWeight := treeCoeff_boundary_summable

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalRootedTreeWeight_tsum : (∑' n,criticalRootedTreeWeight n)=1 := by
  have h := rootedTree_rho
  unfold rootedTreeAnalytic at h
  have he (n : ℕ) : (treeCoeff n:ℂ)*(treeRho:ℂ)^n=(criticalRootedTreeWeight n:ℂ) := by
    unfold criticalRootedTreeWeight
    push_cast
    rfl
  simp_rw [he] at h
  rw [←Complex.ofReal_tsum] at h
  exact_mod_cast h

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_le_rooted (n : ℕ) :
    criticalUnrootedTreeWeight n≤criticalRootedTreeWeight n := by
  cases n with
  | zero => simp [criticalUnrootedTreeWeight_zero,criticalRootedTreeWeight,treeCoeff]
  | succ n =>
    rw [←criticalUnrootedTreeWeight_pointing]
    exact le_mul_of_one_le_left (criticalUnrootedTreeWeight_nonneg _) (by exact_mod_cast Nat.succ_pos n)

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_summable : Summable criticalUnrootedTreeWeight :=
  Summable.of_nonneg_of_le criticalUnrootedTreeWeight_nonneg criticalUnrootedTreeWeight_le_rooted
    criticalRootedTreeWeight_summable

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalRootedTreeWeight_nonneg (n : ℕ) : 0≤criticalRootedTreeWeight n := by
  unfold criticalRootedTreeWeight
  positivity [treeCoeff_nonneg n,treeRho_pos]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
def criticalRootedTreeConvolution (n : ℕ) : ℝ :=
  ∑ p∈antidiagonal n,criticalRootedTreeWeight p.1*criticalRootedTreeWeight p.2

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_identity (n : ℕ) :
    criticalUnrootedTreeWeight n=criticalRootedTreeWeight n-(1/2)*criticalRootedTreeConvolution n := by
  unfold criticalUnrootedTreeWeight criticalRootedTreeWeight criticalRootedTreeConvolution
  rw [unrootedTreeEGF_identity,map_sub,coeff_C_mul,pow_two,coeff_mul]
  push_cast
  simp_rw [rootedTreeCoeff_real]
  have he : (∑ p∈antidiagonal n,treeCoeff p.1*treeCoeff p.2)*treeRho^n =
      ∑ p∈antidiagonal n,treeCoeff p.1*treeRho^p.1*(treeCoeff p.2*treeRho^p.2) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    have hsum := mem_antidiagonal.mp hp
    rw [←hsum,pow_add]
    ring
  rw [sub_mul,mul_assoc,he]
  rfl

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalRootedTreeConvolution_summable : Summable criticalRootedTreeConvolution :=
  summable_sum_mul_antidiagonal_of_summable_mul
    (criticalRootedTreeWeight_summable.mul_of_nonneg criticalRootedTreeWeight_summable
      criticalRootedTreeWeight_nonneg
      criticalRootedTreeWeight_nonneg)

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalRootedTreeConvolution_tsum : (∑' n,criticalRootedTreeConvolution n)=1 := by
  have h := criticalRootedTreeWeight_summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
    criticalRootedTreeWeight_summable
    (criticalRootedTreeWeight_summable.mul_of_nonneg criticalRootedTreeWeight_summable
      criticalRootedTreeWeight_nonneg
      criticalRootedTreeWeight_nonneg)
  rw [criticalRootedTreeWeight_tsum,one_mul] at h
  exact h.symm

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_mass : (∑' n,criticalUnrootedTreeWeight n)=1/2 := by
  simp_rw [criticalUnrootedTreeWeight_identity]
  rw [criticalRootedTreeWeight_summable.tsum_sub (criticalRootedTreeConvolution_summable.mul_left _),
    criticalRootedTreeWeight_tsum,tsum_mul_left,criticalRootedTreeConvolution_tsum]
  norm_num

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_firstMoment :
    (∑' n : ℕ,(n:ℝ)*criticalUnrootedTreeWeight n)=1 := by
  simp_rw [criticalUnrootedTreeWeight_pointing]
  exact criticalRootedTreeWeight_tsum

/-- Math Workspace anchor: h-83537dc0168603c0 -/
def unrootedTreeStirlingMain (n : ℕ) : ℝ :=
  1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-5/2:ℝ)

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_stirling_ratio (n : ℕ) (hn : 2≤n) :
    criticalUnrootedTreeWeight n/unrootedTreeStirlingMain n =
      Real.sqrt (2*(n:ℝ)*Real.pi)*((n:ℝ)/Real.exp 1)^n/(n.factorial:ℝ) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn0 : (n:ℝ)≠0 := hp.ne'
  have he : Real.exp 1≠0 := Real.exp_ne_zero _
  have hs : Real.sqrt (2*Real.pi)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsn : Real.sqrt (n:ℝ)≠0 := (Real.sqrt_pos.mpr hp).ne'
  have hf : (n.factorial:ℝ)≠0 := by positivity
  have hpow : (n:ℝ)^(n-2)*(n:ℝ)^2=(n:ℝ)^n := by
    rw [←pow_add,Nat.sub_add_cancel hn]
  have hroot : (n:ℝ)^(5/2:ℝ)=(n:ℝ)^2*Real.sqrt (n:ℝ) := by
    rw [Real.sqrt_eq_rpow,show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add hp,Real.rpow_two]
  rw [criticalUnrootedTreeWeight_formula n (by omega),unrootedTreeStirlingMain,treeRho,
    Real.exp_neg,inv_pow,show (-5/2:ℝ)=-(5/2) by ring,Real.rpow_neg hp.le,hroot,
    show 2*(n:ℝ)*Real.pi=(2*Real.pi)*(n:ℝ) by ring,Real.sqrt_mul (by positivity : 0≤2*Real.pi),div_pow]
  rw [←hpow]
  field_simp

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_stirling :
    criticalUnrootedTreeWeight ~[atTop] unrootedTreeStirlingMain := by
  have hmain : ∀ᶠ n : ℕ in atTop, unrootedTreeStirlingMain n≠0 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    unfold unrootedTreeStirlingMain
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    exact mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hp _).ne'
  rw [isEquivalent_iff_tendsto_one hmain]
  have hS : ∀ᶠ n : ℕ in atTop, Real.sqrt (2*(n:ℝ)*Real.pi)*((n:ℝ)/Real.exp 1)^n≠0 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    positivity
  have h := (isEquivalent_iff_tendsto_one hS).mp Stirling.factorial_isEquivalent_stirling
  have hi := h.inv₀ (by norm_num : (1:ℝ)≠0)
  simp only [inv_one] at hi
  apply hi.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  change (((n.factorial:ℝ)/(Real.sqrt (2*(n:ℝ)*Real.pi)*((n:ℝ)/Real.exp 1)^n))⁻¹)=criticalUnrootedTreeWeight n/unrootedTreeStirlingMain n
  rw [inv_div,criticalUnrootedTreeWeight_stirling_ratio n hn]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_second_asymptotic :
    (fun n : ℕ=>(n:ℝ)^2*criticalUnrootedTreeWeight n) ~[atTop]
      (fun n : ℕ=>1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-1/2:ℝ)) := by
  have hr : (fun n : ℕ=>(n:ℝ)^2) ~[atTop] (fun n : ℕ=>(n:ℝ)^2) := IsEquivalent.refl
  have h := hr.mul criticalUnrootedTreeWeight_stirling
  apply h.congr_right
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  change (n:ℝ)^2*unrootedTreeStirlingMain n=_
  unfold unrootedTreeStirlingMain
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add hp]
  norm_num

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeWeight_second_not_summable :
    ¬ Summable (fun n : ℕ=>(n:ℝ)^2*criticalUnrootedTreeWeight n) := by
  have h := criticalUnrootedTreeWeight_second_asymptotic
  rw [←Nat.cofinite_eq_atTop] at h
  rw [h.summable_iff,summable_mul_left_iff (by positivity : 1/Real.sqrt (2*Real.pi)≠0),
    Real.summable_nat_rpow]
  norm_num

/-- Math Workspace anchor: h-83537dc0168603c0 -/
def criticalUnrootedTreeSizePMF : PMF ℕ :=
  ⟨fun n=>ENNReal.ofReal (2*criticalUnrootedTreeWeight n),by
    have hs := criticalUnrootedTreeWeight_summable.mul_left 2
    have hn (n : ℕ) : 0≤2*criticalUnrootedTreeWeight n :=
      mul_nonneg (by norm_num) (criticalUnrootedTreeWeight_nonneg n)
    rw [ENNReal.summable.hasSum_iff]
    rw [←ENNReal.ofReal_tsum_of_nonneg hn hs,tsum_mul_left,criticalUnrootedTreeWeight_mass]
    norm_num⟩

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeSizePMF_real (n : ℕ) :
    (criticalUnrootedTreeSizePMF n).toReal=2*criticalUnrootedTreeWeight n :=
  ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (criticalUnrootedTreeWeight_nonneg n))

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeSizePMF_zero : criticalUnrootedTreeSizePMF 0=0 := by
  change ENNReal.ofReal (2*criticalUnrootedTreeWeight 0)=0
  rw [criticalUnrootedTreeWeight_zero,mul_zero,ENNReal.ofReal_zero]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeSizePMF_mean :
    (∑' n : ℕ,(n:ℝ)*(criticalUnrootedTreeSizePMF n).toReal)=2 := by
  simp_rw [criticalUnrootedTreeSizePMF_real,mul_left_comm (a:=(_ : ℝ)) (b:=2)]
  rw [tsum_mul_left,criticalUnrootedTreeWeight_firstMoment,mul_one]

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeSizePMF_second_infinite :
    ¬ Summable (fun n : ℕ=>(n:ℝ)^2*(criticalUnrootedTreeSizePMF n).toReal) := by
  simp_rw [criticalUnrootedTreeSizePMF_real,mul_left_comm (a:=(_ : ℝ)) (b:=2)]
  rw [summable_mul_left_iff (by norm_num : (2:ℝ)≠0)]
  exact criticalUnrootedTreeWeight_second_not_summable

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeSizePMF_true_mean :
    (∫⁻ n : ℕ,(n:ENNReal) ∂criticalUnrootedTreeSizePMF.toMeasure)=2 := by
  rw [lintegral_countable']
  have he (n : ℕ) : (n:ENNReal)*criticalUnrootedTreeSizePMF.toMeasure {n} =
      ENNReal.ofReal ((n:ℝ)*2*criticalUnrootedTreeWeight n) := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    change (n:ENNReal)*ENNReal.ofReal (2*criticalUnrootedTreeWeight n)=_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity : 0≤(n:ℝ))]
    congr 1
    ring
  simp_rw [he]
  have hs : Summable (fun n : ℕ=>(n:ℝ)*2*criticalUnrootedTreeWeight n) := by
    convert criticalRootedTreeWeight_summable.mul_left 2 using 1
    ext n
    rw [←criticalUnrootedTreeWeight_pointing]
    ring
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity [criticalUnrootedTreeWeight_nonneg n]) hs]
  simp_rw [mul_assoc,mul_left_comm (a:=(_ : ℝ)) (b:=2)]
  rw [tsum_mul_left,criticalUnrootedTreeWeight_firstMoment,mul_one]
  norm_num

/-- Math Workspace anchor: h-83537dc0168603c0 -/
theorem criticalUnrootedTreeSizePMF_true_second_infinite :
    (∫⁻ n : ℕ,(n:ENNReal)^2 ∂criticalUnrootedTreeSizePMF.toMeasure)=⊤ := by
  rw [lintegral_countable']
  simp_rw [fun n : ℕ=>PMF.toMeasure_apply_singleton criticalUnrootedTreeSizePMF n (MeasurableSet.singleton _)]
  by_contra h
  have hs := ENNReal.summable_toReal h
  simp_rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast] at hs
  exact criticalUnrootedTreeSizePMF_second_infinite hs

end
end MathLibrary.AnalyticCombinatorics
