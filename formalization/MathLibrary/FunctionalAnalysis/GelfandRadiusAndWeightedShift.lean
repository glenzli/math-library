-- Theorem 15.6 and Exercise 15.5: exact standard/project reuse.
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import MathLibrary.FunctionalAnalysis.CompactWeightedShift

set_option autoImplicit false
noncomputable section
open Set Filter Module End Function
open scoped Topology ENNReal
namespace MathLibrary.FunctionalAnalysis
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
local notation "Op" => X →L[ℂ] X

/-- Standard Gelfand convergence, converted from ENNReal to the exact real norm
used by the textbook. -/
theorem spectralRadius_real_gelfand (T:Op) :
    Tendsto (fun n:ℕ=>‖T^n‖^(1/(n:ℝ))) atTop (𝓝 (spectralRadius ℂ T).toReal) := by
  have hfin : spectralRadius ℂ T≠∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm T)
  have h := (ENNReal.tendsto_toReal hfin).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
  convert h using 1
  funext n
  simp [ENNReal.toReal_ofReal,Real.rpow_nonneg (norm_nonneg _) _]

/-- Exact infimum over the positive powers, deriving the missing expression
without reproving the Gelfand limit theorem. -/
theorem spectralRadius_real_iInf (T:Op) :
    (spectralRadius ℂ T).toReal = ⨅ n:ℕ,‖T^(n+1)‖^(1/((n:ℝ)+1)) := by
  let f : ℕ→ℝ := fun n=>‖T^(n+1)‖^(1/((n:ℝ)+1))
  have hb : BddBelow (range f) := ⟨0,by
    rintro _ ⟨n,rfl⟩
    exact Real.rpow_nonneg (norm_nonneg _) _⟩
  have hle (n:ℕ) : (spectralRadius ℂ T).toReal≤f n := by
    have h := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ T n
    have ho : (‖(1:Op)‖₊:ℝ≥0∞)=1 := by
      exact_mod_cast (show ‖(1:Op)‖₊=1 by simp)
    rw [ho,ENNReal.one_rpow,mul_one] at h
    have hf : (‖T^(n+1)‖₊:ℝ≥0∞)^(1/((n:ℝ)+1))≠∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
    have hreal := ENNReal.toReal_mono hf h
    simpa [f,←ENNReal.toReal_rpow] using hreal
  have hlim : Tendsto f atTop (𝓝 (spectralRadius ℂ T).toReal) := by
    simpa only [f,Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (spectralRadius_real_gelfand T).comp (tendsto_add_atTop_nat 1)
  exact le_antisymm (le_ciInf hle) (ge_of_tendsto' hlim (ciInf_le hb))

theorem spectralRadius_source_15_6 (T:Op) :
    Tendsto (fun n:ℕ=>‖T^n‖^(1/(n:ℝ))) atTop (𝓝 (spectralRadius ℂ T).toReal) ∧
      (spectralRadius ℂ T).toReal = ⨅ n:ℕ,‖T^(n+1)‖^(1/((n:ℝ)+1)) :=
  ⟨spectralRadius_real_gelfand T,spectralRadius_real_iInf T⟩

local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2
local notation "L2Op" => ℓ₂ →L[ℂ] ℓ₂

local instance : Nontrivial ℓ₂ := by
  refine ⟨⟨l2CoordinateVector (𝕜:=ℂ) 0,0,?_⟩⟩
  intro h
  have he:=congrArg (fun x:ℓ₂=>x 0) h
  change l2CoordinateVector (𝕜:=ℂ) 0 0=0 at he
  rw [l2CoordinateVector,lp.single_apply] at he
  norm_num at he

/-- The very same weighted right shift previously constructed for exercise13.2,
now with its extra consequences requested by Exercise15.5. No duplicate operator. -/
theorem weightedShift_norm_square (x:ℓ₂) :
    ‖compactWeightedShift x‖^2=∑' j:ℕ,(‖x j‖/((j:ℝ)+1))^2 := by
  rw [compactWeightedShift,ContinuousLinearMap.mul_apply,l2RightShift_norm,l2Norm_sq_eq_tsum]
  apply tsum_congr
  intro j
  rw [l2DiagonalOperator_apply,norm_mul,weightedShiftCoeff_norm]
  congr 1
  ring

theorem weightedShift_unique_extension (W:L2Op)
    (h:∀ j:ℕ,W (l2CoordinateVector (𝕜:=ℂ) j)=lp.single 2 (j+1) (weightedShiftCoeff j)) :
    W=compactWeightedShift := by
  apply ContinuousLinearMap.ext
  intro x
  have hs := lp.hasSum_single (p:=2) (by norm_num) x
  have he (j:ℕ) : lp.single 2 j (x j)=x j • l2CoordinateVector (𝕜:=ℂ) j := by
    apply lp.ext;funext i
    rw [l2CoordinateVector,lp.single_apply]
    by_cases hi:i=j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  have ht : (fun j:ℕ=>W (lp.single 2 j (x j))) =
      fun j:ℕ=>compactWeightedShift (lp.single 2 j (x j)) := by
    funext j
    rw [he,map_smul,map_smul,h,compactWeightedShift_coordinate]
  have hW := W.hasSum hs
  have hC := compactWeightedShift.hasSum hs
  rw [ht] at hW
  exact hW.unique hC

theorem weightedShift_radius_zero : spectralRadius ℂ compactWeightedShift=0 := by
  obtain ⟨z,hz,he⟩:=spectrum.exists_nnnorm_eq_spectralRadius compactWeightedShift
  rw [compactWeightedShift_spectrum,mem_singleton_iff] at hz
  subst z
  simpa using he.symm

theorem weightedShift_never_nilpotent (n:ℕ) : (compactWeightedShift^n:L2Op)≠0 := by
  intro h
  have he:=compactWeightedShift_pow_norm n
  rw [h,norm_zero] at he
  have hp : 0<(1:ℝ)/n.factorial := by positivity
  linarith

theorem weightedShift_not_surjective : ¬Surjective compactWeightedShift := by
  intro h
  obtain ⟨x,hx⟩:=h (l2CoordinateVector (𝕜:=ℂ) 0)
  have he:=congrArg (fun u:ℓ₂=>u 0) hx
  change compactWeightedShift x 0=l2CoordinateVector (𝕜:=ℂ) 0 0 at he
  rw [compactWeightedShift_zero,l2CoordinateVector,lp.single_apply] at he
  norm_num at he

theorem weightedShift_factorial_root_tends_zero :
    Tendsto (fun n:ℕ=>((1:ℝ)/n.factorial)^(1/(n:ℝ))) atTop (𝓝 0) := by
  have h:=spectralRadius_real_gelfand compactWeightedShift
  rw [weightedShift_radius_zero,ENNReal.toReal_zero] at h
  simpa only [compactWeightedShift_pow_norm] using h

theorem weightedShift_exercise_15_5 :
    (∀ j:ℕ,compactWeightedShift (l2CoordinateVector (𝕜:=ℂ) j)=lp.single 2 (j+1) (weightedShiftCoeff j)) ∧
    (∀ W:L2Op,(∀ j:ℕ,W (l2CoordinateVector (𝕜:=ℂ) j)=lp.single 2 (j+1) (weightedShiftCoeff j))→W=compactWeightedShift) ∧
    (∀ x:ℓ₂,‖compactWeightedShift x‖^2=∑' j:ℕ,(‖x j‖/((j:ℝ)+1))^2) ∧
    (∀ n j:ℕ,(compactWeightedShift^n:L2Op) (l2CoordinateVector (𝕜:=ℂ) j)=lp.single 2 (j+n) (weightedShiftPowerCoeff n j)) ∧
    (∀ n:ℕ,‖compactWeightedShift^n‖=(1:ℝ)/n.factorial) ∧
    spectrum ℂ compactWeightedShift={0} ∧ spectralRadius ℂ compactWeightedShift=0 ∧
    ¬HasEigenvalue compactWeightedShift.toLinearMap 0 ∧
    ¬Surjective compactWeightedShift ∧
    (∀ n:ℕ,(compactWeightedShift^n:L2Op)≠0) ∧
    Tendsto (fun n:ℕ=>((1:ℝ)/n.factorial)^(1/(n:ℝ))) atTop (𝓝 0) :=
  ⟨compactWeightedShift_coordinate,weightedShift_unique_extension,weightedShift_norm_square,compactWeightedShift_pow_coordinate,compactWeightedShift_pow_norm,
    compactWeightedShift_spectrum,weightedShift_radius_zero,compactWeightedShift_no_eigenvalue 0,
    weightedShift_not_surjective,weightedShift_never_nilpotent,weightedShift_factorial_root_tends_zero⟩

end MathLibrary.FunctionalAnalysis
