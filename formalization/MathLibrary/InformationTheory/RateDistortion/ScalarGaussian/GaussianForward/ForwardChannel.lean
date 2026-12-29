import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianOptimum.GaussianOptimum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The same Gaussian optimum in forward coordinates
-/

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

/-- The innovation of the forward representation of the same joint law. -/
def gaussianInnovation (v D : ℝ≥0) (w : ℝ × ℝ) : ℝ :=
  w.2 - (1-(D:ℝ)/(v:ℝ))*w.1

theorem gaussianBackward_isGaussian (v D : ℝ≥0) :
    IsGaussian (gaussianBackwardJoint v D) := by
  let P := (gaussianReal 0 D).prod (gaussianReal 0 (v-D))
  have hZ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 D) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (v-D)) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hI : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    indepFun_prod measurable_id measurable_id
  have hG := hI.hasGaussianLaw hZ.hasGaussianLaw hY.hasGaussianLaw
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L := (F+G).prod G
  have hS : HasGaussianLaw (fun w : ℝ × ℝ => (w.1+w.2,w.2)) P :=
    hG.map_of_measurable L L.continuous.measurable
  exact hS.isGaussian_map

theorem gaussianBackward_covariance (v D : ℝ≥0) :
    cov[(Prod.fst : ℝ × ℝ → ℝ), Prod.snd; gaussianBackwardJoint v D] = ((v-D : ℝ≥0):ℝ) := by
  let P := (gaussianReal 0 D).prod (gaussianReal 0 (v-D))
  have hZ : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P :=
    (memLp_id_gaussianReal 2).comp_fst _
  have hY : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
    (memLp_id_gaussianReal 2).comp_snd _
  have hzero : cov[(Prod.fst : ℝ × ℝ → ℝ), Prod.snd; P] = 0 :=
    covariance_fst_snd_prod (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  have hVar : Var[(Prod.snd : ℝ × ℝ → ℝ); P] = ((v-D : ℝ≥0):ℝ) := by
    rw [← variance_id_map measurable_snd.aemeasurable]
    change Var[id; ((gaussianReal 0 D).prod (gaussianReal 0 (v-D))).map Prod.snd] = _
    simp
  rw [gaussianBackwardJoint, gaussianResidualReference, covariance_map_equiv]
  change cov[(Prod.fst : ℝ × ℝ → ℝ)+Prod.snd, Prod.snd; P] = _
  rw [covariance_add_left hZ hY hY, hzero, zero_add, covariance_self measurable_snd.aemeasurable, hVar]

theorem gaussianBackward_forward_hasGaussianLaw (v D : ℝ≥0) :
    HasGaussianLaw (fun w : ℝ × ℝ => (w.1,gaussianInnovation v D w)) (gaussianBackwardJoint v D) := by
  let μ := gaussianBackwardJoint v D
  let a : ℝ := 1-(D:ℝ)/(v:ℝ)
  letI : IsGaussian μ := gaussianBackward_isGaussian v D
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L := F.prod (G-a • F)
  exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map_of_measurable L L.continuous.measurable

/-- Math Workspace anchor: #h-50aaae7b93182631

Under the actual backward Gaussian law, subtracting the linear prediction
from the reconstruction gives an independent forward innovation of the
stated variance. -/
theorem gaussianBackward_forward_model (v D : ℝ≥0) (hv : 0 < v) (hDv : D ≤ v) :
    (∀ w : ℝ × ℝ, w.2 = (1-(D:ℝ)/(v:ℝ))*w.1 + gaussianInnovation v D w) ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (gaussianInnovation v D) (gaussianBackwardJoint v D) ∧
      Var[gaussianInnovation v D; gaussianBackwardJoint v D] = (D:ℝ)*(1-(D:ℝ)/(v:ℝ)) := by
  let μ := gaussianBackwardJoint v D
  let X : ℝ × ℝ → ℝ := Prod.fst
  let Y : ℝ × ℝ → ℝ := Prod.snd
  let a : ℝ := 1-(D:ℝ)/(v:ℝ)
  let η := gaussianInnovation v D
  have hv' : (v:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  have hXm : μ.map X = gaussianReal 0 v := gaussianBackward_input v D hDv
  have hYm : μ.map Y = gaussianReal 0 (v-D) := gaussianBackward_output v D
  have hX : MemLp X 2 μ := ((hXm.symm ▸ memLp_id_gaussianReal (μ := 0) (v := v) 2) :
    MemLp id 2 (μ.map X)).comp_of_map measurable_fst.aemeasurable
  have hY : MemLp Y 2 μ := ((hYm.symm ▸ memLp_id_gaussianReal (μ := 0) (v := v-D) 2) :
    MemLp id 2 (μ.map Y)).comp_of_map measurable_snd.aemeasurable
  have hVarX : Var[X; μ] = (v:ℝ) := by
    rw [← variance_id_map (show AEMeasurable X μ from measurable_fst.aemeasurable), hXm,
      variance_id_gaussianReal]
  have hVarY : Var[Y; μ] = ((v-D : ℝ≥0):ℝ) := by
    rw [← variance_id_map (show AEMeasurable Y μ from measurable_snd.aemeasurable), hYm,
      variance_id_gaussianReal]
  have hcov : cov[X, Y; μ] = ((v-D : ℝ≥0):ℝ) := gaussianBackward_covariance v D
  have hcov' : cov[Y, X; μ] = ((v-D : ℝ≥0):ℝ) := by
    rw [covariance_comm]
    exact hcov
  have hJ : HasGaussianLaw (fun w => (X w,η w)) μ := gaussianBackward_forward_hasGaussianLaw v D
  have hη : cov[X, η; μ] = 0 := by
    change cov[X, fun w => Y w-a*X w; μ] = 0
    rw [covariance_fun_sub_right hX hY (hX.const_mul a), covariance_const_mul_right,
      hcov, covariance_self (show AEMeasurable X μ from measurable_fst.aemeasurable),
      hVarX, NNReal.coe_sub hDv]
    dsimp [a]
    field_simp
    ring
  refine ⟨fun w => by unfold gaussianInnovation; ring, hJ.indepFun_of_covariance_eq_zero hη, ?_⟩
  change Var[fun w => Y w-a*X w; μ] = _
  rw [variance_fun_sub hY (hX.const_mul a), covariance_const_mul_right, hcov',
    variance_const_mul, hVarX, hVarY, NNReal.coe_sub hDv]
  dsimp [a]
  field_simp
  ring

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
