import MathLibrary.FunctionalAnalysis.CompactL2Diagonal
import MathLibrary.FunctionalAnalysis.CompactSpectrumZero
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.BigOperators

set_option autoImplicit false
noncomputable section
open Set Filter Module End
open scoped Topology ENNReal BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2
local notation "Op" => ℓ₂ →L[ℂ] ℓ₂

/-- Actual zero-based shift: new first coordinate is zero. -/
def l2RightShiftValue (x : ℓ₂) : ℓ₂ := by
  refine ⟨fun n => Nat.casesOn n 0 (fun j => x j),memℓp_gen ?_⟩
  have h := l2SquaredCoordinates_summable x
  have hs : Summable (fun n : ℕ => ‖(Nat.casesOn n (0:ℂ) (fun j => x j) : ℂ)‖^2) := by
    apply (summable_nat_add_iff 1).mp
    exact h
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs

theorem l2RightShiftValue_zero (x : ℓ₂) : l2RightShiftValue x 0 = 0 := rfl

theorem l2RightShiftValue_succ (x : ℓ₂) (j : ℕ) : l2RightShiftValue x (j+1) = x j := rfl

theorem l2RightShiftValue_norm (x : ℓ₂) : ‖l2RightShiftValue x‖ = ‖x‖ := by
  have he : ‖l2RightShiftValue x‖^2 = ‖x‖^2 := by
    rw [l2Norm_sq_eq_tsum,l2Norm_sq_eq_tsum x,(l2SquaredCoordinates_summable (l2RightShiftValue x)).tsum_eq_zero_add]
    simp only [l2RightShiftValue_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,l2RightShiftValue_succ]
  nlinarith [norm_nonneg (l2RightShiftValue x),norm_nonneg x]

def l2RightShift : Op :=
  ({ toFun := l2RightShiftValue
     map_add' := by
       intro x y; apply lp.ext; funext j
       change l2RightShiftValue (x+y) j = l2RightShiftValue x j+l2RightShiftValue y j
       cases j with
       | zero => simp [l2RightShiftValue_zero]
       | succ j => rfl
     map_smul' := by intro c x; apply lp.ext; funext j; cases j <;> simp [l2RightShiftValue_zero,l2RightShiftValue_succ] } : ℓ₂ →ₗ[ℂ] ℓ₂).mkContinuous 1 (fun x => by change ‖l2RightShiftValue x‖ ≤ 1 * ‖x‖; rw [l2RightShiftValue_norm,one_mul])

theorem l2RightShift_zero (x : ℓ₂) : l2RightShift x 0 = 0 := rfl

theorem l2RightShift_succ (x : ℓ₂) (j : ℕ) : l2RightShift x (j+1) = x j := rfl

theorem l2RightShift_norm (x : ℓ₂) : ‖l2RightShift x‖ = ‖x‖ := l2RightShiftValue_norm x

def weightedShiftCoeff (j : ℕ) : ℂ := ((j+1:ℕ):ℂ)⁻¹

theorem weightedShiftCoeff_norm (j : ℕ) : ‖weightedShiftCoeff j‖ = ((j:ℝ)+1)⁻¹ := by
  rw [weightedShiftCoeff,norm_inv,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]

theorem weightedShiftCoeff_bound (j : ℕ) : ‖weightedShiftCoeff j‖ ≤ 1 := by
  rw [weightedShiftCoeff_norm]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem weightedShiftCoeff_nonzero (j : ℕ) : weightedShiftCoeff j ≠ 0 := by
  unfold weightedShiftCoeff
  exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero j)

theorem weightedShiftCoeff_tendsto : Tendsto weightedShiftCoeff atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [weightedShiftCoeff_norm,← one_div]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The source S = right shift after the true diagonal inverse weights. -/
def compactWeightedShift : Op :=
  l2RightShift * l2DiagonalOperator weightedShiftCoeff 1 weightedShiftCoeff_bound

theorem compactWeightedShift_zero (x : ℓ₂) : compactWeightedShift x 0 = 0 := rfl

theorem compactWeightedShift_succ (x : ℓ₂) (j : ℕ) :
    compactWeightedShift x (j+1) = weightedShiftCoeff j*x j := rfl

theorem compactWeightedShift_compact : IsCompactOperator compactWeightedShift := by
  have h := (l2Diagonal_isCompact_iff weightedShiftCoeff 1 weightedShiftCoeff_bound).mpr weightedShiftCoeff_tendsto
  exact h.clm_comp l2RightShift

def compactWeightedShiftHead (N : ℕ) : Op := l2RightShift * l2DiagonalHead weightedShiftCoeff 1 weightedShiftCoeff_bound N

theorem compactWeightedShiftHead_finite (N : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (compactWeightedShiftHead N).toLinearMap) := by
  let T := l2DiagonalHead weightedShiftCoeff 1 weightedShiftCoeff_bound N
  letI : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := l2DiagonalHead_finiteRank _ _ _ N
  change FiniteDimensional ℂ (LinearMap.range (l2RightShift.toLinearMap.comp T.toLinearMap))
  rw [LinearMap.range_comp]
  infer_instance

theorem compactWeightedShiftHead_error (N : ℕ) : ‖compactWeightedShift-compactWeightedShiftHead N‖ ≤ (1:ℝ)/(N+1) := by
  have he : compactWeightedShift-compactWeightedShiftHead N = l2RightShift*(l2DiagonalOperator weightedShiftCoeff 1 weightedShiftCoeff_bound-l2DiagonalHead weightedShiftCoeff 1 weightedShiftCoeff_bound N) := by
    simp [compactWeightedShift,compactWeightedShiftHead,mul_sub]
  rw [he]
  apply (norm_mul_le _ _).trans
  have hR : ‖l2RightShift‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [l2RightShift_norm,one_mul])
  have hD : ‖l2DiagonalOperator weightedShiftCoeff 1 weightedShiftCoeff_bound-l2DiagonalHead weightedShiftCoeff 1 weightedShiftCoeff_bound N‖ ≤ (1:ℝ)/(N+1) := by
    rw [l2Diagonal_tail_norm]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨j,rfl⟩
    change ‖weightedShiftCoeff (j+N)‖ ≤ (1:ℝ)/(N+1)
    rw [weightedShiftCoeff_norm,one_div]
    apply inv_anti₀ (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ 1 * ((1:ℝ)/(N+1)) := mul_le_mul hR hD (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem compactWeightedShift_coordinate (j : ℕ) :
    compactWeightedShift (l2CoordinateVector (𝕜 := ℂ) j) = lp.single 2 (j+1) (weightedShiftCoeff j) := by
  apply lp.ext; funext k; cases k with
  | zero => simp [compactWeightedShift_zero,lp.single_apply]
  | succ k =>
    rw [compactWeightedShift_succ,l2CoordinateVector,lp.single_apply,lp.single_apply]
    by_cases h : k=j
    · subst k; simp
    · simp [Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr h)]

theorem compactWeightedShift_not_symmetric : ¬ compactWeightedShift.toLinearMap.IsSymmetric := by
  intro h
  have he := h (l2CoordinateVector (𝕜 := ℂ) 0) (l2CoordinateVector (𝕜 := ℂ) 1)
  change ⟪compactWeightedShift (l2CoordinateVector 0),l2CoordinateVector 1⟫_ℂ = ⟪l2CoordinateVector 0,compactWeightedShift (l2CoordinateVector 1)⟫_ℂ at he
  rw [compactWeightedShift_coordinate,compactWeightedShift_coordinate,l2CoordinateVector,l2CoordinateVector,lp.inner_single_left,lp.inner_single_left,lp.single_apply,lp.single_apply] at he
  norm_num [weightedShiftCoeff,RCLike.inner_apply] at he

theorem compactWeightedShift_no_eigenvalue (z : ℂ) : ¬ HasEigenvalue compactWeightedShift.toLinearMap z := by
  intro hz
  obtain ⟨x,hx,hne⟩ := hz.exists_hasEigenvector
  have he : compactWeightedShift x = z • x := mem_eigenspace_iff.mp hx
  have hstep (j : ℕ) : weightedShiftCoeff j*x j = z*x (j+1) := by
    have h := congrArg (fun y : ℓ₂ => y (j+1)) he
    change compactWeightedShift x (j+1)=z*x (j+1) at h
    rwa [compactWeightedShift_succ] at h
  have hall (j : ℕ) : x j = 0 := by
    by_cases hz0 : z=0
    · have h := hstep j
      rw [hz0,zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (weightedShiftCoeff_nonzero j)
    · induction j with
      | zero =>
        have h := congrArg (fun y : ℓ₂ => y 0) he
        change 0=z*x 0 at h
        exact (mul_eq_zero.mp h.symm).resolve_left hz0
      | succ j ih =>
        have h := hstep j
        rw [ih,mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hz0
  apply hne; apply lp.ext; funext j; exact hall j

theorem compactWeightedShift_spectrum : spectrum ℂ compactWeightedShift = {0} := by
  ext z; by_cases hz : z=0
  · subst z
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    rw [spectrum.zero_mem_iff,ContinuousLinearMap.isUnit_iff_bijective]
    intro h
    obtain ⟨x,hx⟩ := h.2 (l2CoordinateVector (𝕜 := ℂ) 0)
    have he := congrArg (fun y : ℓ₂ => y 0) hx
    change compactWeightedShift x 0 = l2CoordinateVector (𝕜 := ℂ) 0 0 at he
    rw [compactWeightedShift_zero,l2CoordinateVector,lp.single_apply] at he
    simp at he
  · have he := compactWeightedShift_compact.hasEigenvalue_iff_mem_spectrum hz
    exact ⟨fun h => (compactWeightedShift_no_eigenvalue z (he.mpr h)).elim,fun h => (hz h).elim⟩

/-- Product of the exact source weights j+1,...,j+k. -/
def weightedShiftPowerCoeff (k j : ℕ) : ℂ := ∏ i ∈ Finset.range k, weightedShiftCoeff (j+i)

theorem weightedShiftPowerCoeff_succ (k j : ℕ) :
    weightedShiftPowerCoeff (k+1) j = weightedShiftPowerCoeff k j * weightedShiftCoeff (j+k) := by
  simp [weightedShiftPowerCoeff,Finset.prod_range_succ]

theorem compactWeightedShift_pow_apply (k j : ℕ) (x : ℓ₂) :
    (compactWeightedShift^k : Op) x (j+k) = weightedShiftPowerCoeff k j*x j := by
  induction k with
  | zero => simp [weightedShiftPowerCoeff]
  | succ k ih =>
    rw [pow_succ',Nat.add_succ]
    change compactWeightedShift ((compactWeightedShift^k : Op) x) (j+k+1) = _
    rw [compactWeightedShift_succ,ih,weightedShiftPowerCoeff_succ]
    ring

theorem compactWeightedShift_pow_zero (k j : ℕ) (hj : j<k) (x : ℓ₂) :
    (compactWeightedShift^k : Op) x j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ']
    cases j with
    | zero => exact compactWeightedShift_zero _
    | succ j =>
      change compactWeightedShift ((compactWeightedShift^k : Op) x) (j+1)=0
      rw [compactWeightedShift_succ,ih j (by omega),mul_zero]

theorem weightedShiftPowerCoeff_norm_bound (k j : ℕ) : ‖weightedShiftPowerCoeff k j‖ ≤ (1:ℝ)/k.factorial := by
  induction k with
  | zero => simp [weightedShiftPowerCoeff]
  | succ k ih =>
    rw [weightedShiftPowerCoeff_succ,norm_mul,weightedShiftCoeff_norm,Nat.factorial_succ,Nat.cast_mul]
    push_cast
    have h := inv_anti₀ (show (0:ℝ)<(k:ℝ)+1 by positivity) (show (k:ℝ)+1 ≤ ((j+k:ℕ):ℝ)+1 by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    push_cast at h
    calc
      _ ≤ ((1:ℝ)/k.factorial)*((k:ℝ)+1)⁻¹ := mul_le_mul ih h (by positivity) (by positivity)
      _ = _ := by simp [one_div,mul_inv_rev,mul_comm]

theorem weightedShiftPowerCoeff_zero_norm (k : ℕ) : ‖weightedShiftPowerCoeff k 0‖ = (1:ℝ)/k.factorial := by
  induction k with
  | zero => simp [weightedShiftPowerCoeff]
  | succ k ih =>
    rw [weightedShiftPowerCoeff_succ,norm_mul,ih,weightedShiftCoeff_norm,zero_add,Nat.factorial_succ,Nat.cast_mul]
    push_cast
    simp [one_div,mul_inv_rev,mul_comm]

theorem compactWeightedShift_pow_coordinate (k j : ℕ) :
    (compactWeightedShift^k : Op) (l2CoordinateVector (𝕜 := ℂ) j) = lp.single 2 (j+k) (weightedShiftPowerCoeff k j) := by
  apply lp.ext; funext i
  by_cases hi : i<k
  · rw [compactWeightedShift_pow_zero k i hi,lp.single_apply,Pi.single_eq_of_ne (by omega)]
  · obtain ⟨r,rfl⟩ : ∃ r : ℕ, i=r+k := ⟨i-k,by omega⟩
    rw [compactWeightedShift_pow_apply, l2CoordinateVector,lp.single_apply,lp.single_apply]
    by_cases hr : r=j
    · subst r; simp
    · simp [Pi.single_eq_of_ne hr,Pi.single_eq_of_ne (show r+k≠j+k by omega)]

/-- Exact factorial norm, not merely a bound by the first power. -/
theorem compactWeightedShift_pow_norm (k : ℕ) : ‖compactWeightedShift^k‖ = (1:ℝ)/k.factorial := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have hy := l2SquaredCoordinates_summable ((compactWeightedShift^k : Op) x)
    have hsum := hy.sum_add_tsum_nat_add k
    have hzero : (∑ j ∈ Finset.range k, ‖(compactWeightedShift^k : Op) x j‖^2)=0 := by
      apply Finset.sum_eq_zero; intro j hj
      rw [compactWeightedShift_pow_zero k j (Finset.mem_range.mp hj),norm_zero]; norm_num
    rw [hzero,zero_add] at hsum
    have hsq : ‖(compactWeightedShift^k : Op) x‖^2 ≤ ((1:ℝ)/k.factorial*‖x‖)^2 := by
      rw [l2Norm_sq_eq_tsum,← hsum,mul_pow,l2Norm_sq_eq_tsum x,← tsum_mul_left]
      apply ((summable_nat_add_iff k).mpr hy).tsum_le_tsum _ ((l2SquaredCoordinates_summable x).mul_left (((1:ℝ)/k.factorial)^2))
      intro j
      rw [compactWeightedShift_pow_apply,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (weightedShiftPowerCoeff_norm_bound k j) 2) (sq_nonneg _)
    nlinarith [norm_nonneg ((compactWeightedShift^k : Op) x),show 0 ≤ (1:ℝ)/k.factorial*‖x‖ by positivity]
  · have h := (compactWeightedShift^k : Op).le_opNorm (l2CoordinateVector (𝕜 := ℂ) 0)
    rw [compactWeightedShift_pow_coordinate,l2CoordinateVector_norm,mul_one,lp.norm_single (by norm_num),weightedShiftPowerCoeff_zero_norm] at h
    exact h

/-- The normalized Neumann series converges for every z≠0 by factorial decay. -/
theorem compactWeightedShift_resolvent_summable (z : ℂ) :
    Summable (fun k : ℕ => ((z⁻¹ • compactWeightedShift : Op)^k)) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z⁻¹‖)
  intro k
  rw [smul_pow,norm_smul, norm_pow,compactWeightedShift_pow_norm]
  simp [div_eq_mul_inv]

def compactWeightedShiftResolvent (z : ℂ) : Op :=
  -z⁻¹ • ∑' k : ℕ, (z⁻¹ • compactWeightedShift : Op)^k

theorem compactWeightedShift_resolvent_series (z : ℂ) :
    compactWeightedShiftResolvent z = ∑' k : ℕ, (-(z⁻¹)^(k+1)) • (compactWeightedShift^k : Op) := by
  unfold compactWeightedShiftResolvent
  rw [← (compactWeightedShift_resolvent_summable z).tsum_const_smul]
  apply tsum_congr
  intro k
  rw [smul_pow,smul_smul,pow_succ']
  simp

/-- Math Workspace anchor: h-c12ca6b2938d49f2 紧而不自伴解 -/
theorem compactWeightedShift_resolvent (z : ℂ) (hz : z ≠ 0) :
    (compactWeightedShift-z • (1:Op))*compactWeightedShiftResolvent z = 1 ∧
    compactWeightedShiftResolvent z*(compactWeightedShift-z • (1:Op)) = 1 := by
  let A : Op := z⁻¹ • compactWeightedShift
  let R : Op := ∑' k : ℕ, A^k
  have hs : Summable (fun k : ℕ => A^k) := compactWeightedShift_resolvent_summable z
  have hL := hs.one_sub_mul_tsum_pow
  have hR := hs.tsum_pow_mul_one_sub
  have hfact : compactWeightedShift-z • (1:Op) = (-z) • (1-A) := by
    dsimp [A]
    rw [smul_sub,smul_smul,neg_mul, mul_inv_cancel₀ hz,neg_one_smul,sub_neg_eq_add,neg_smul]
    abel
  change (compactWeightedShift-z • (1:Op))*(-z⁻¹ • R)=1 ∧ (-z⁻¹ • R)*(compactWeightedShift-z • (1:Op))=1
  rw [hfact]
  constructor
  · rw [mul_smul_comm,smul_mul_assoc,smul_smul]
    change ((-z⁻¹)*(-z)) • ((1-A)*R)=1
    rw [hL,neg_mul_neg,inv_mul_cancel₀ hz,one_smul]
  · rw [mul_smul_comm,smul_mul_assoc,smul_smul]
    change ((-z)*(-z⁻¹)) • (R*(1-A))=1
    rw [hR,neg_mul_neg,mul_inv_cancel₀ hz,one_smul]

/-- Math Workspace anchor: h-e7f9e0e295707d63 紧而不自伴 -/
theorem compactWeightedShift_exercise :
    IsCompactOperator compactWeightedShift ∧ ¬ compactWeightedShift.toLinearMap.IsSymmetric ∧
    (∀ z : ℂ, ¬ HasEigenvalue compactWeightedShift.toLinearMap z) ∧
    (∀ k : ℕ, ‖compactWeightedShift^k‖=(1:ℝ)/k.factorial) ∧
    spectrum ℂ compactWeightedShift={0} :=
  ⟨compactWeightedShift_compact,compactWeightedShift_not_symmetric,compactWeightedShift_no_eigenvalue,
    compactWeightedShift_pow_norm,compactWeightedShift_spectrum⟩

end MathLibrary.FunctionalAnalysis
