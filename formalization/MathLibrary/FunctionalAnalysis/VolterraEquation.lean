-- Exercise 14.1 and full answer on C([0,1], ℂ).
import MathLibrary.FunctionalAnalysis.Volterra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Algebra.Spectrum

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace MathLibrary.FunctionalAnalysis
local notation "X" => C(unitInterval,ℂ)
local notation "Op" => X →L[ℂ] X

def volterraEqExtend (f:X) (t:ℝ) : ℂ := f (projIcc 0 1 zero_le_one t)
theorem volterraEqExtend_cont (f:X) : Continuous (volterraEqExtend f) :=
  f.continuous.comp continuous_projIcc

theorem volterraEqExtend_coe (f:X) (t:unitInterval) : volterraEqExtend f t=f t := by
  unfold volterraEqExtend
  rw [projIcc_of_mem zero_le_one t.property]

theorem volterraEqExp_deriv (a:ℂ) (t:ℝ) :
    HasDerivAt (fun s:ℝ => Complex.exp (a*(s:ℂ))) (a*Complex.exp (a*(t:ℂ))) t := by
  have h : HasDerivAt (fun z:ℂ => a*z) a (t:ℂ) := by
    simpa using (hasDerivAt_id (t:ℂ)).const_mul a
  simpa [mul_comm] using h.cexp.comp_ofReal

def volterraEqPrimitive (f:X) (t:ℝ) : ℂ := ∫ s in (0:ℝ)..t,volterraEqExtend f s

theorem volterraEqPrimitive_deriv (f:X) (t:ℝ) :
    HasDerivAt (volterraEqPrimitive f) (volterraEqExtend f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((volterraEqExtend_cont f).intervalIntegrable 0 t)
    (volterraEqExtend_cont f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (volterraEqExtend_cont f).continuousAt

def volterraEqWeight (a:ℂ) (f:X) (t:ℝ) : ℂ :=
  Complex.exp (-a*(t:ℂ))*volterraEqExtend f t

theorem volterraEqWeight_cont (a:ℂ) (f:X) : Continuous (volterraEqWeight a f) := by
  unfold volterraEqWeight
  exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    (volterraEqExtend_cont f)

def volterraEqW (a:ℂ) (f:X) (t:ℝ) : ℂ :=
  Complex.exp (a*(t:ℂ)) * (∫ s in (0:ℝ)..t,volterraEqWeight a f s)

theorem volterraEqW_zero (a:ℂ) (f:X) : volterraEqW a f 0=0 := by
  simp [volterraEqW]

theorem volterraEqW_deriv (a:ℂ) (f:X) (t:ℝ) :
    HasDerivAt (volterraEqW a f) (volterraEqExtend f t+a*volterraEqW a f t) t := by
  have h := volterraEqWeight_cont a f
  have hI : HasDerivAt (fun t:ℝ => ∫ s in (0:ℝ)..t,volterraEqWeight a f s)
      (volterraEqWeight a f t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hd := (volterraEqExp_deriv a t).mul hI
  convert hd using 1
  unfold volterraEqW volterraEqWeight
  have he : Complex.exp (a*(t:ℂ))*Complex.exp (-a*(t:ℂ))=1 := by
    rw [←Complex.exp_add]
    have : a*(t:ℂ)+ -a*(t:ℂ)=0 := by ring
    rw [this,Complex.exp_zero]
  rw [←mul_assoc (Complex.exp (a*(t:ℂ))) (Complex.exp (-a*(t:ℂ))),he,one_mul]
  ring

theorem volterraEqW_integral (a:ℂ) (f:X) (t:ℝ) :
    volterraEqW a f t = ∫ s in (0:ℝ)..t,
      Complex.exp (a*((t-s:ℝ):ℂ))*volterraEqExtend f s := by
  unfold volterraEqW
  have he : Complex.exp (a*(t:ℂ))*(∫ s in (0:ℝ)..t,volterraEqWeight a f s) =
      ∫ s in (0:ℝ)..t,Complex.exp (a*(t:ℂ))*volterraEqWeight a f s :=
    (intervalIntegral.integral_const_mul (Complex.exp (a*(t:ℂ))) (volterraEqWeight a f)).symm
  rw [he]
  apply intervalIntegral.integral_congr
  intro s _
  unfold volterraEqWeight
  dsimp only
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

def volterraEqWMap (a:ℂ) (f:X) : X :=
  ⟨fun t => volterraEqW a f t,
    (show Continuous (volterraEqW a f) from
      continuous_iff_continuousAt.mpr fun t => (volterraEqW_deriv a f t).continuousAt).comp continuous_subtype_val⟩

def volterraEqSolution (a:ℂ) (f:X) : X := f+a • volterraEqWMap a f

theorem volterraEqSolution_formula (a:ℂ) (f:X) (t:unitInterval) :
    volterraEqSolution a f t = f t+a*(∫ s in (0:ℝ)..(t:ℝ),
      Complex.exp (a*((t-s:ℝ):ℂ))*volterraEqExtend f s) := by
  change f t+a*volterraEqW a f t = _
  rw [volterraEqW_integral]

theorem volterraEqSolution_V (a:ℂ) (f:X) :
    volterra ℂ (volterraEqSolution a f)=volterraEqWMap a f := by
  ext t
  rw [volterra_apply]
  change (∫ s in (0:ℝ)..(t:ℝ),volterraEqExtend (volterraEqSolution a f) s)=volterraEqW a f t
  calc
    _ = ∫ s in (0:ℝ)..(t:ℝ),volterraEqExtend f s+a*volterraEqW a f s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      have h : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans t.property.2⟩
      unfold volterraEqExtend volterraEqSolution volterraEqWMap
      dsimp only
      rw [projIcc_of_mem zero_le_one h]
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => volterraEqW_deriv a f s)
        (((volterraEqExtend_cont f).add (continuous_const.mul
          (show Continuous (volterraEqW a f) from continuous_iff_continuousAt.mpr fun s => (volterraEqW_deriv a f s).continuousAt))).intervalIntegrable 0 t),
        volterraEqW_zero,sub_zero]

theorem volterraEqSolution_solves (a:ℂ) (f:X) :
    (1-a • volterra ℂ : Op) (volterraEqSolution a f)=f := by
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply,volterraEqSolution_V,volterraEqSolution]
  abel

theorem volterraEqSolution_unique (a:ℂ) (u f:X)
    (h : (1-a • volterra ℂ : Op) u=f) : u=volterraEqSolution a f := by
  let w := volterraEqPrimitive u
  have hw0 : w 0=0 := by simp [w,volterraEqPrimitive]
  have hpoint (s:ℝ) (hs:s∈Icc (0:ℝ) 1) :
      volterraEqExtend u s=volterraEqExtend f s+a*w s := by
    have he:=congrArg (fun g:X => g (⟨s,hs⟩:unitInterval)) h
    change u ⟨s,hs⟩-a*(volterra ℂ u ⟨s,hs⟩)=f ⟨s,hs⟩ at he
    rw [volterra_apply] at he
    unfold volterraEqExtend w volterraEqPrimitive
    rw [projIcc_of_mem zero_le_one hs]
    change u ⟨s,hs⟩ - a*(∫ x in (0:ℝ)..s,volterraEqExtend u x)=f ⟨s,hs⟩ at he
    linear_combination he
  have hd (s:ℝ) (hs:s∈Icc (0:ℝ) 1) :
      HasDerivAt (fun t:ℝ => Complex.exp (-a*(t:ℂ))*w t)
      (volterraEqWeight a f s) s := by
    have hW := volterraEqPrimitive_deriv u s
    have H := (volterraEqExp_deriv (-a) s).mul hW
    convert H using 1
    unfold volterraEqWeight
    rw [hpoint s hs]
    ring
  have hw (t:unitInterval) : w t=volterraEqW a f t := by
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=(t:ℝ)) (fun s hs => by
        rw [uIcc_of_le t.property.1] at hs
        exact hd s ⟨hs.1,hs.2.trans t.property.2⟩)
      ((volterraEqWeight_cont a f).intervalIntegrable 0 t)
    rw [hw0,mul_zero,sub_zero] at hI
    unfold volterraEqW
    rw [hI,←mul_assoc,←Complex.exp_add]
    have he : a*(t:ℂ)+ -a*(t:ℂ)=0 := by ring
    rw [he,Complex.exp_zero,one_mul]
  ext t
  have hp := hpoint t t.property
  rw [volterraEqExtend_coe,volterraEqExtend_coe,hw] at hp
  exact hp

theorem volterraEqSolution_norm (a:ℂ) (f:X) :
    ‖volterraEqSolution a f‖≤(1+‖a‖*Real.exp ‖a‖)*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  rw [volterraEqSolution_formula]
  have hi : ‖∫ s in (0:ℝ)..(t:ℝ),
      Complex.exp (a*((t-s:ℝ):ℂ))*volterraEqExtend f s‖ ≤ Real.exp ‖a‖*‖f‖ := by
    calc
      _ ≤ (Real.exp ‖a‖*‖f‖)*|(t:ℝ)-0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [uIoc_of_le t.property.1] at hs
        rw [norm_mul]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
        · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [t.property.2,hs.1])
        · exact f.norm_coe_le_norm _
      _ ≤ _ := by
        rw [sub_zero,abs_of_nonneg t.property.1]
        exact mul_le_of_le_one_right (by positivity) t.property.2
  calc
    _ ≤ ‖f t‖+‖a*(∫ s in (0:ℝ)..(t:ℝ),Complex.exp (a*((t-s:ℝ):ℂ))*volterraEqExtend f s)‖ :=
      norm_add_le _ _
    _ ≤ ‖f‖+‖a‖*(Real.exp ‖a‖*‖f‖) := by
      rw [norm_mul]
      exact add_le_add (f.norm_coe_le_norm t) (mul_le_mul_of_nonneg_left hi (norm_nonneg a))
    _ = _ := by ring

theorem volterraEq_bijective (a:ℂ) : Function.Bijective (1-a • volterra ℂ : Op) := by
  refine ⟨fun u v h => ?_,fun f => ⟨volterraEqSolution a f,volterraEqSolution_solves a f⟩⟩
  exact (volterraEqSolution_unique a u _ h).trans (volterraEqSolution_unique a v _ rfl).symm

theorem volterraEq_not_surjective : ¬ Function.Surjective (volterra ℂ : Op) := by
  intro h
  obtain ⟨u,hu⟩:=h (1:X)
  have he:=congrArg (fun g:X => g 0) hu
  change volterra ℂ u (0:unitInterval) = (1:ℂ) at he
  rw [volterra_apply] at he
  simp at he

theorem volterraEq_zero_kernel (u:X) (h : volterra ℂ u=0) : u=0 := by
  ext t
  have hz (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : volterraEqPrimitive u s=0 := by
    have he:=congrArg (fun g:X=>g (⟨s,hs⟩:unitInterval)) h
    simpa [volterra_apply,volterraEqPrimitive,volterraEqExtend] using he
  have hd := (volterraEqPrimitive_deriv u t).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  have hzero : HasDerivWithinAt (fun _ : ℝ => (0:ℂ)) (volterraEqExtend u t) (Icc 0 1) t :=
    hd.congr_of_mem (fun s hs => (hz s hs).symm) t.property
  have hu := hzero.derivWithin (uniqueDiffOn_Icc zero_lt_one _ t.property)
  simpa [volterraEqExtend_coe] using hu.symm

theorem volterraEq_spectrum : spectrum ℂ (volterra ℂ : Op) = {0} := by
  ext z
  constructor
  · intro hz
    by_contra! hn
    have hne : z≠0 := by simpa using hn
    have hU : IsUnit (1-z⁻¹ • volterra ℂ : Op) :=
      ContinuousLinearMap.isUnit_iff_bijective.mpr (volterraEq_bijective z⁻¹)
    have hZ : IsUnit (algebraMap ℂ Op z) := (isUnit_iff_ne_zero.mpr hne).map _
    have hprod:=hZ.mul hU
    have he : algebraMap ℂ Op z*(1-z⁻¹ • volterra ℂ) = algebraMap ℂ Op z-volterra ℂ := by
      ext x t
      rw [Algebra.algebraMap_eq_smul_one]
      change z*(x t-z⁻¹*(volterra ℂ x) t)=z*x t-(volterra ℂ x) t
      field_simp
    rw [he] at hprod
    exact (spectrum.mem_iff.mp hz) hprod
  · intro hz
    have he : z=0 := by simpa using hz
    subst z
    rw [spectrum.zero_mem_iff,ContinuousLinearMap.isUnit_iff_bijective]
    exact fun h => volterraEq_not_surjective h.2

end MathLibrary.FunctionalAnalysis
