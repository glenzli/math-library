import MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussian.VectorScore
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Conditional scores of independent multivariate Gaussians
-/

open scoped ProbabilityTheory MeasureTheory RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

theorem centeredMultivariateGaussian_conv {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    multivariateGaussian 0 A ∗ multivariateGaussian 0 B = multivariateGaussian 0 (A+B) := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_conv, charFun_multivariateGaussian hA,
    charFun_multivariateGaussian hB, charFun_multivariateGaussian (hA.add hB), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring

section Pair

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {X Y : Ω → GaussianSpace n} {A B : Matrix (Fin n) (Fin n) ℝ}

theorem centeredMultivariateGaussian_sum_hasLaw
    (hX : HasLaw X (multivariateGaussian 0 A) μ) (hY : HasLaw Y (multivariateGaussian 0 B) μ)
    (hXY : IndepFun X Y μ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    HasLaw (X + Y) (multivariateGaussian 0 (A+B)) μ := by
  rw [← centeredMultivariateGaussian_conv hA hB]
  exact hXY.hasLaw_add hX hY

private theorem gaussian_inner_memLp {W : Ω → GaussianSpace n}
    {C : Matrix (Fin n) (Fin n) ℝ} (hW : HasLaw W (multivariateGaussian 0 C) μ)
    (u : GaussianSpace n) : MemLp (fun ω => ⟪u,W ω⟫) 2 μ :=
  (hW.hasGaussianLaw.map (innerSL ℝ u)).memLp_two

private theorem gaussian_inner_covariance {W : Ω → GaussianSpace n}
    {C : Matrix (Fin n) (Fin n) ℝ} (hW : HasLaw W (multivariateGaussian 0 C) μ)
    (hC : C.PosSemidef) (u v : GaussianSpace n) :
    cov[fun ω => ⟪u,W ω⟫, fun ω => ⟪v,W ω⟫; μ] = ⟪u,matrixAction C v⟫ := by
  exact (hW.covariance_fun_comp (f := innerSL ℝ u) (g := innerSL ℝ v)
    (by fun_prop) (by fun_prop)).trans (multivariateGaussian_inner_covariance 0 hC u v)

private theorem gaussian_inner_cross_covariance
    (hX : HasLaw X (multivariateGaussian 0 A) μ) (hY : HasLaw Y (multivariateGaussian 0 B) μ)
    (hXY : IndepFun X Y μ) (u v : GaussianSpace n) :
    cov[fun ω => ⟪u,X ω⟫, fun ω => ⟪v,Y ω⟫; μ] = 0 := by
  have h := hXY.comp (φ := innerSL ℝ u) (ψ := innerSL ℝ v) (by fun_prop) (by fun_prop)
  exact h.covariance_eq_zero (gaussian_inner_memLp hX u) (gaussian_inner_memLp hY v)

variable [IsProbabilityMeasure μ]

private theorem gaussian_pair_hasGaussianLaw
    (hX : HasLaw X (multivariateGaussian 0 A) μ) (hY : HasLaw Y (multivariateGaussian 0 B) μ)
    (hXY : IndepFun X Y μ) : HasGaussianLaw (fun ω => (X ω,Y ω)) μ := by
  have h : HasLaw (fun ω => (X ω,Y ω))
      ((multivariateGaussian 0 A).prod (multivariateGaussian 0 B)) μ := by
    refine ⟨hX.aemeasurable.prodMk hY.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
      hX.map_eq, hY.map_eq]
  exact h.hasGaussianLaw

/-- The linear regression residual is independent of the sum by joint Gaussianity and zero
cross-covariance. This does not use a formula for a Gaussian conditional law. -/
theorem gaussian_score_residual_independent
    (hX : HasLaw X (multivariateGaussian 0 A) μ) (hY : HasLaw Y (multivariateGaussian 0 B) μ)
    (hXY : IndepFun X Y μ) (hA : A.PosDef) (hB : B.PosDef) :
    IndepFun (fun ω => -(matrixAction A⁻¹ (X ω)) + matrixAction (A+B)⁻¹ ((X+Y) ω))
      (X+Y) μ := by
  let P : GaussianSpace n × GaussianSpace n →L[ℝ] GaussianSpace n := ContinuousLinearMap.fst ℝ _ _
  let Q : GaussianSpace n × GaussianSpace n →L[ℝ] GaussianSpace n := ContinuousLinearMap.snd ℝ _ _
  let C := A+B
  have hC : C.PosDef := hA.add hB
  have hZ := centeredMultivariateGaussian_sum_hasLaw hX hY hXY hA.posSemidef hB.posSemidef
  let L := (-(matrixAction A⁻¹).comp P + (matrixAction C⁻¹).comp (P+Q)).prod (P+Q)
  have hJoint : HasGaussianLaw
      (fun ω => (-(matrixAction A⁻¹ (X ω)) + matrixAction C⁻¹ ((X+Y) ω), (X+Y) ω)) μ :=
    (gaussian_pair_hasGaussianLaw hX hY hXY).map L
  refine hJoint.indepFun_of_covariance_inner fun u v => ?_
  have hR : (fun ω => ⟪u, -(matrixAction A⁻¹ (X ω)) + matrixAction C⁻¹ ((X+Y) ω)⟫) =
      -(fun ω => ⟪matrixAction A⁻¹ u, X ω⟫) + (fun ω => ⟪matrixAction C⁻¹ u, (X+Y) ω⟫) := by
    funext ω
    simp only [inner_add_right, inner_neg_right, Pi.add_apply, Pi.neg_apply,
      matrixAction_inner_symmetric hA.1.inv, matrixAction_inner_symmetric hC.1.inv]
  have hXint := gaussian_inner_memLp hX (matrixAction A⁻¹ u)
  have hZint := gaussian_inner_memLp hZ v
  have hCint := gaussian_inner_memLp hZ (matrixAction C⁻¹ u)
  rw [hR, covariance_add_left hXint.neg hCint hZint, covariance_neg_left]
  have hS : (fun ω => ⟪v,(X+Y) ω⟫) = (fun ω => ⟪v,X ω⟫) + (fun ω => ⟪v,Y ω⟫) := by
    funext ω
    exact inner_add_right (𝕜 := ℝ) _ _ _
  nth_rw 1 [hS]
  rw [covariance_add_right hXint (gaussian_inner_memLp hX v) (gaussian_inner_memLp hY v),
    gaussian_inner_covariance hX hA.posSemidef,
    gaussian_inner_cross_covariance hX hY hXY, add_zero, gaussian_inner_covariance hZ hC.posSemidef]
  erw [matrixAction_inner_symmetric hA.1.inv, matrixAction_inv_mul hA,
    matrixAction_inner_symmetric hC.1.inv, matrixAction_inv_mul hC]
  exact neg_add_cancel _

theorem centeredMultivariateGaussian_condExp_score
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (multivariateGaussian 0 A) μ) (hY : HasLaw Y (multivariateGaussian 0 B) μ)
    (hXY : IndepFun X Y μ) (hA : A.PosDef) (hB : B.PosDef) :
    μ[fun ω => vectorScore (vectorNormalDensity 0 A hA) (X ω) |
      (inferInstance : MeasurableSpace (GaussianSpace n)).comap (X+Y)] =ᵐ[μ]
      fun ω => -(matrixAction (A+B)⁻¹ ((X+Y) ω)) := by
  let Z := X+Y
  let C := A+B
  let f (ω : Ω) := -(matrixAction A⁻¹ (X ω))
  let g (ω : Ω) := -(matrixAction C⁻¹ (Z ω))
  let R := f-g
  have hF : (fun ω => vectorScore (vectorNormalDensity 0 A hA) (X ω)) = f := by
    funext ω
    rw [vectorNormal_score, sub_zero]
  have hZ := centeredMultivariateGaussian_sum_hasLaw hX hY hXY hA.posSemidef hB.posSemidef
  have hZm : Measurable Z := hXm.add hYm
  have hFm : Measurable f := (matrixAction A⁻¹).continuous.measurable.comp hXm |>.neg
  have hGm : Measurable g := (matrixAction C⁻¹).continuous.measurable.comp hZm |>.neg
  have hRm : Measurable R := hFm.sub hGm
  have hf : Integrable f μ := ((hX.hasGaussianLaw.map (matrixAction A⁻¹)).integrable).neg
  have hg : Integrable g μ := ((hZ.hasGaussianLaw.map (matrixAction C⁻¹)).integrable).neg
  have hRZ : IndepFun R Z μ := by
    have hEq : R = fun ω => -(matrixAction A⁻¹ (X ω)) + matrixAction C⁻¹ (Z ω) := by
      funext ω
      simp [R, f, g, sub_eq_add_neg]
    rw [hEq]
    exact gaussian_score_residual_independent hX hY hXY hA hB
  have hMeanF : ∫ ω, f ω ∂μ = 0 := by
    change (∫ ω, -(matrixAction A⁻¹ (X ω)) ∂μ) = 0
    rw [integral_neg, ContinuousLinearMap.integral_comp_comm _ hX.hasGaussianLaw.integrable,
      hX.integral_eq, integral_id_multivariateGaussian, map_zero, neg_zero]
  have hMeanG : ∫ ω, g ω ∂μ = 0 := by
    change (∫ ω, -(matrixAction C⁻¹ (Z ω)) ∂μ) = 0
    rw [integral_neg, ContinuousLinearMap.integral_comp_comm _ hZ.hasGaussianLaw.integrable,
      hZ.integral_eq, integral_id_multivariateGaussian, map_zero, neg_zero]
  have hMeanR : ∫ ω, R ω ∂μ = 0 := by
    change (∫ ω, f ω - g ω ∂μ) = 0
    rw [integral_sub hf hg, hMeanF, hMeanG, sub_zero]
  have hResidual := condExp_indep_eq hRm.comap_le hZm.comap_le
    ((Measurable.of_comap_le le_rfl : Measurable[(inferInstance : MeasurableSpace (GaussianSpace n)).comap R]
      R).stronglyMeasurable) hRZ
  rw [hMeanR] at hResidual
  have hgZ : Measurable[(inferInstance : MeasurableSpace (GaussianSpace n)).comap Z] g :=
    ((matrixAction C⁻¹).continuous.measurable.comp
      (Measurable.of_comap_le le_rfl :
        Measurable[(inferInstance : MeasurableSpace (GaussianSpace n)).comap Z] Z)).neg
  have hfEq : f = R+g := by simp [R]
  rw [hF]
  change μ[f | (inferInstance : MeasurableSpace (GaussianSpace n)).comap Z] =ᵐ[μ] g
  rw [hfEq]
  filter_upwards [condExp_add (hf.sub hg) hg ((inferInstance : MeasurableSpace (GaussianSpace n)).comap Z),
    hResidual] with ω hadd hzero
  rw [hadd, Pi.add_apply, hzero, condExp_of_stronglyMeasurable hZm.comap_le hgZ.stronglyMeasurable hg,
    zero_add]

end Pair

end

end MathLibrary.InformationTheory.GaussianHeatFlow
