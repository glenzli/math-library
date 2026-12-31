-- Exercise 14.5 and complete paired answer on actual real C([0,1]).
import MathLibrary.FunctionalAnalysis.ContinuousKernelCompact
import MathLibrary.FunctionalAnalysis.BidualNaturality
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
local notation "X" => C(unitInterval,ℝ)
local notation "D" => StrongDual ℝ X

def fredholmIntervalId : X := ⟨fun t => (t:ℝ),continuous_subtype_val⟩
def fredholmIntegralAWeight : X := 4-6*fredholmIntervalId
def fredholmIntegralBWeight : X := 12*fredholmIntervalId-6

/-- The actual bounded integral functionals from the textbook, not given
abstractly by two moments. Multiplication and integration are existing CLMs. -/
def fredholmIntegralA : D :=
  (kernelIntegral (𝕜:=ℝ)).comp (ContinuousLinearMap.mul ℝ X fredholmIntegralAWeight)
def fredholmIntegralB : D :=
  (kernelIntegral (𝕜:=ℝ)).comp (ContinuousLinearMap.mul ℝ X fredholmIntegralBWeight)

theorem fredholmIntegralA_apply (f:X) :
    fredholmIntegralA f=∫ t in (0:ℝ)..1,(4-6*t)*f (projIcc 0 1 zero_le_one t) := by
  change (∫ t in (0:ℝ)..1,(fredholmIntegralAWeight * f) (projIcc 0 1 zero_le_one t))=_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change (4-6*((projIcc 0 1 zero_le_one t : unitInterval):ℝ))*f (projIcc 0 1 zero_le_one t)=_
  dsimp only
  rw [projIcc_of_mem zero_le_one ht]

theorem fredholmIntegralB_apply (f:X) :
    fredholmIntegralB f=∫ t in (0:ℝ)..1,(12*t-6)*f (projIcc 0 1 zero_le_one t) := by
  change (∫ t in (0:ℝ)..1,(fredholmIntegralBWeight * f) (projIcc 0 1 zero_le_one t))=_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change (12*((projIcc 0 1 zero_le_one t : unitInterval):ℝ)-6)*f (projIcc 0 1 zero_le_one t)=_
  dsimp only
  rw [projIcc_of_mem zero_le_one ht]

theorem fredholmPolynomialIntegral (a b c:ℝ) :
    (∫ t in (0:ℝ)..1,a+b*t+c*t^2)=a+b/2+c/3 := by
  have h₁ : Continuous (fun t:ℝ=>a+b*t) := by fun_prop
  have h₂ : Continuous (fun t:ℝ=>b*t) := by fun_prop
  have h₃ : Continuous (fun t:ℝ=>c*t^2) := by fun_prop
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable 0 1) (h₃.intervalIntegrable 0 1),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_pow,intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  ring

theorem fredholmIntegralA_one : fredholmIntegralA (1:X)=1 := by
  rw [fredholmIntegralA_apply]
  calc
    _=∫ t in (0:ℝ)..1,4+(-6)*t+0*t^2 := by
      apply intervalIntegral.integral_congr
      intro t _
      change (4-6*t)*1=_
      ring
    _=_ := by rw [fredholmPolynomialIntegral]; norm_num

theorem fredholmIntegralB_one : fredholmIntegralB (1:X)=0 := by
  rw [fredholmIntegralB_apply]
  calc
    _=∫ t in (0:ℝ)..1,(-6)+12*t+0*t^2 := by
      apply intervalIntegral.integral_congr
      intro t _
      change (12*t-6)*1=_
      ring
    _=_ := by rw [fredholmPolynomialIntegral]; norm_num

theorem fredholmIntegralA_id : fredholmIntegralA fredholmIntervalId=0 := by
  rw [fredholmIntegralA_apply]
  calc
    _=∫ t in (0:ℝ)..1,0+4*t+(-6)*t^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change (4-6*t)*((projIcc 0 1 zero_le_one t:unitInterval):ℝ)=_
      rw [projIcc_of_mem zero_le_one ht]
      ring
    _=_ := by rw [fredholmPolynomialIntegral]; norm_num

theorem fredholmIntegralB_id : fredholmIntegralB fredholmIntervalId=1 := by
  rw [fredholmIntegralB_apply]
  calc
    _=∫ t in (0:ℝ)..1,0+(-6)*t+12*t^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change (12*t-6)*((projIcc 0 1 zero_le_one t:unitInterval):ℝ)=_
      rw [projIcc_of_mem zero_le_one ht]
      ring
    _=_ := by rw [fredholmPolynomialIntegral]; norm_num

/-- Genuine K on the entire real Banach space of continuous functions. -/
def fredholmIntegralK : X →L[ℝ] X :=
  fredholmIntegralA.smulRight 1 + (-fredholmIntegralA + (2:ℝ) • fredholmIntegralB).smulRight fredholmIntervalId
def fredholmIntegralT : X →L[ℝ] X := 1-fredholmIntegralK

theorem fredholmIntegralK_formula (u:X) :
    fredholmIntegralK u=fredholmIntegralA u • (1:X)+
      (-fredholmIntegralA u+2*fredholmIntegralB u) • fredholmIntervalId := by
  simp [fredholmIntegralK,ContinuousLinearMap.smulRight_apply,smul_eq_mul]

theorem fredholmIntegralK_finite : FiniteDimensional ℝ (LinearMap.range fredholmIntegralK.toLinearMap) := by
  let V := Submodule.span ℝ ({(1:X),fredholmIntervalId}:Set X)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite _ ((Set.finite_singleton fredholmIntervalId).insert 1)
  have hle : LinearMap.range fredholmIntegralK.toLinearMap≤V := by
    rintro _ ⟨u,rfl⟩
    change fredholmIntegralK u∈V
    rw [fredholmIntegralK_formula]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem fredholmIntegralK_compact : IsCompactOperator fredholmIntegralK :=
  finiteRank_isCompactOperator _ fredholmIntegralK_finite

theorem fredholmIntegralT_formula (u:X) :
    fredholmIntegralT u=u-fredholmIntegralA u • (1:X)-
      (-fredholmIntegralA u+2*fredholmIntegralB u) • fredholmIntervalId := by
  rw [fredholmIntegralT,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,fredholmIntegralK_formula]
  abel

theorem fredholmIntegralA_T (u:X) : fredholmIntegralA (fredholmIntegralT u)=0 := by
  rw [fredholmIntegralT_formula]
  simp [map_sub,map_smul,fredholmIntegralA_one,fredholmIntegralA_id,smul_eq_mul]

theorem fredholmIntegralB_T (u:X) :
    fredholmIntegralB (fredholmIntegralT u)=fredholmIntegralA u-fredholmIntegralB u := by
  rw [fredholmIntegralT_formula]
  simp [map_sub,map_smul,fredholmIntegralB_one,fredholmIntegralB_id,smul_eq_mul]
  ring

def fredholmIntegralSolution (f:X) (c:ℝ) : X :=
  f+c • (1:X)+(c-2*fredholmIntegralB f) • fredholmIntervalId

theorem fredholmIntegralSolution_A (f:X) (c:ℝ) (hf:fredholmIntegralA f=0) :
    fredholmIntegralA (fredholmIntegralSolution f c)=c := by
  simp [fredholmIntegralSolution,map_add,map_smul,fredholmIntegralA_one,fredholmIntegralA_id,hf,smul_eq_mul]

theorem fredholmIntegralSolution_B (f:X) (c:ℝ) :
    fredholmIntegralB (fredholmIntegralSolution f c)=c-fredholmIntegralB f := by
  simp [fredholmIntegralSolution,map_add,map_smul,fredholmIntegralB_one,fredholmIntegralB_id,smul_eq_mul]
  ring

theorem fredholmIntegralT_solution (u f:X) :
    fredholmIntegralT u=f ↔ fredholmIntegralA f=0 ∧ ∃ c:ℝ,u=fredholmIntegralSolution f c := by
  constructor
  · intro h
    have ha : fredholmIntegralA f=0 := by rw [←h,fredholmIntegralA_T]
    refine ⟨ha,fredholmIntegralA u,?_⟩
    rw [fredholmIntegralSolution,←h,fredholmIntegralB_T,fredholmIntegralT_formula]
    module
  · rintro ⟨ha,c,rfl⟩
    rw [fredholmIntegralT_formula,fredholmIntegralSolution_A _ _ ha,fredholmIntegralSolution_B]
    unfold fredholmIntegralSolution
    module

theorem fredholmIntegralT_range : LinearMap.range fredholmIntegralT.toLinearMap=LinearMap.ker fredholmIntegralA.toLinearMap := by
  ext f
  change (∃ u:X,fredholmIntegralT u=f) ↔ fredholmIntegralA f=0
  exact ⟨fun ⟨u,h⟩ => ((fredholmIntegralT_solution u f).mp h).1,
    fun h => ⟨fredholmIntegralSolution f 0,(fredholmIntegralT_solution _ _).mpr ⟨h,0,rfl⟩⟩⟩

theorem fredholmIntegralT_ker :
    LinearMap.ker fredholmIntegralT.toLinearMap=ℝ ∙ ((1:X)+fredholmIntervalId) := by
  ext u
  change fredholmIntegralT u=0 ↔ _
  rw [fredholmIntegralT_solution]
  simp only [map_zero,true_and]
  constructor
  · rintro ⟨c,hc⟩
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    rw [hc,fredholmIntegralSolution,map_zero,mul_zero,sub_zero,zero_add,smul_add]
  · intro h
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
    refine ⟨c,?_⟩
    rw [←hc,fredholmIntegralSolution,map_zero,mul_zero,sub_zero,zero_add,smul_add]

/-- Actual Banach adjoint (strong dual pullback), not Hilbert adjoint. -/
theorem fredholmIntegralT_dual_ker :
    LinearMap.ker (dualPullback fredholmIntegralT).toLinearMap=ℝ ∙ fredholmIntegralA := by
  ext g
  change dualPullback fredholmIntegralT g=0 ↔ _
  constructor
  · intro h
    have hann : ∀ v:X, fredholmIntegralA v=0 → g v=0 := by
      intro v hv
      have hr : v∈LinearMap.range fredholmIntegralT.toLinearMap := by rw [fredholmIntegralT_range]; exact hv
      obtain ⟨u,rfl⟩:=hr
      have hh:=congrArg (fun l:D => l u) h
      simpa [dualPullback_apply] using hh
    refine Submodule.mem_span_singleton.mpr ⟨g 1,?_⟩
    ext v
    have hv : fredholmIntegralA (v-fredholmIntegralA v • (1:X))=0 := by
      simp [map_sub,map_smul,fredholmIntegralA_one,smul_eq_mul]
    have hz := hann _ hv
    rw [map_sub,map_smul,smul_eq_mul] at hz
    change g 1 * fredholmIntegralA v=g v
    linarith
  · intro h
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp h
    ext u
    simp [dualPullback_apply,fredholmIntegralA_T,smul_eq_mul]

end MathLibrary.FunctionalAnalysis
