import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.Sums.ConditionalScore
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Conditional L² contraction and Fisher information of a sum
-/

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

private theorem integral_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (f x)^2 ∂μ) = ((eLpNorm f 2 μ)^2).toReal := by
  have hL : (eLpNorm f 2 μ)^2 = ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ := by
    rw [← ENNReal.rpow_two, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  rw [hL, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]

private theorem integral_condExp_sq_le {α : Type*} (m : MeasurableSpace α) [mα : MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (μ[f | m] x)^2 ∂μ) ≤ ∫ x, (f x)^2 ∂μ := by
  rw [integral_sq_eq_eLpNorm_sq hf.condExp, integral_sq_eq_eLpNorm_sq hf]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top hf.eLpNorm_ne_top)
    (pow_le_pow_left₀ bot_le (eLpNorm_condExp_le (μ := μ) (m := m) (f := f)) 2)

namespace RealGaussianMixture

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ)

theorem fisher_sum_eq_score_expectation :
    scalarFisher (P.sumDensity Q) =
      ∫ w, (scalarScore (P.sumDensity Q) (observedSum w))^2 ∂P.independentPairLaw Q := by
  let f (z : ℝ) := (scalarScore (P.sumDensity Q) z)^2
  have hf : Measurable f := (P.measurable_sumDensityScore Q).pow_const _
  have h := integral_map (μ := P.independentPairLaw Q) measurable_observedSum.aemeasurable
    hf.aestronglyMeasurable
  rw [P.observedSumLaw_withDensity Q] at h
  have hm : Measurable (fun z => ENNReal.ofReal (P.sumDensity Q z)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_sumDensity Q).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top) f] at h
  simpa only [scalarFisher, ENNReal.toReal_ofReal (P.sumDensity_pos Q _).le, smul_eq_mul, f] using h

private theorem integral_input_score_combination (u v : ℝ) :
    (∫ w : ℝ × ℝ, (u * scalarScore (P.density 0) w.1 + v * scalarScore (Q.density 0) w.2)^2
      ∂P.independentPairLaw Q) =
      u^2 * scalarFisher (P.density 0) + v^2 * scalarFisher (Q.density 0) := by
  let A := P.law 0
  let B := Q.law 0
  let X := scalarScore (P.density 0)
  let Y := scalarScore (Q.density 0)
  have hp := P.validAt_of_nonneg (t := 0) le_rfl
  have hq := Q.validAt_of_nonneg (t := 0) le_rfl
  have hx : Integrable (fun w : ℝ × ℝ => u^2 * (X w.1)^2) (A.prod B) :=
    ((P.score_integrable_square hp).comp_fst B).const_mul _
  have hy : Integrable (fun w : ℝ × ℝ => v^2 * (Y w.2)^2) (A.prod B) :=
    ((Q.score_integrable_square hq).comp_snd A).const_mul _
  have hxy : Integrable (fun w : ℝ × ℝ => (2*u*v) * (X w.1 * Y w.2)) (A.prod B) :=
    (((P.score_memLp hp).integrable (by norm_num)).mul_prod
      ((Q.score_memLp hq).integrable (by norm_num))).const_mul _
  change (∫ w : ℝ × ℝ, (u*X w.1+v*Y w.2)^2 ∂A.prod B) = _
  have hex : (fun w : ℝ × ℝ => (u*X w.1+v*Y w.2)^2) =
      fun w => (u^2 * (X w.1)^2 + v^2 * (Y w.2)^2) + (2*u*v) * (X w.1 * Y w.2) :=
    funext fun w => by ring
  have hSum : Integrable (fun w : ℝ × ℝ => u^2 * (X w.1)^2 + v^2 * (Y w.2)^2) (A.prod B) := hx.add hy
  rw [hex, integral_add hSum hxy, integral_add hx hy, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_fun_fst (μ := A) (ν := B) (fun x => X x^2),
    integral_fun_snd (μ := A) (ν := B) (fun y => Y y^2), integral_prod_mul]
  change _ = _
  simp only [probReal_univ, one_smul]
  change u^2 * (∫ x, (scalarScore (P.density 0) x)^2 ∂P.law 0) +
    v^2 * (∫ y, (scalarScore (Q.density 0) y)^2 ∂Q.law 0) +
    2*u*v * ((∫ x, scalarScore (P.density 0) x ∂P.law 0) *
      ∫ y, scalarScore (Q.density 0) y ∂Q.law 0) = _
  rw [P.score_integral_zero hp, Q.score_integral_zero hq, zero_mul, mul_zero, add_zero,
    ← P.fisher_eq_score_expectation hp, ← Q.fisher_eq_score_expectation hq]

/-- The scalar Fisher inequality for the sum with unit channel gains,
using the actual conditional projection. -/
theorem fisher_sum_upper (u v : ℝ) (huv : u+v = 1) :
    scalarFisher (P.sumDensity Q) ≤
      u^2 * scalarFisher (P.density 0) + v^2 * scalarFisher (Q.density 0) := by
  let μ := P.independentPairLaw Q
  let X (w : ℝ × ℝ) := scalarScore (P.density 0) w.1
  let Y (w : ℝ × ℝ) := scalarScore (Q.density 0) w.2
  let Z (w : ℝ × ℝ) := scalarScore (P.sumDensity Q) (observedSum w)
  have hX : MemLp X 2 μ := (P.score_memLp (P.validAt_of_nonneg le_rfl)).comp_fst (Q.law 0)
  have hY : MemLp Y 2 μ := (Q.score_memLp (Q.validAt_of_nonneg le_rfl)).comp_snd (P.law 0)
  have hf : MemLp (u • X + v • Y) 2 μ := (hX.const_smul u).add (hY.const_smul v)
  have hLeft : μ[X | observedSumSigmaField] =ᵐ[μ] Z := P.conditional_left_score Q
  have hRight : μ[Y | observedSumSigmaField] =ᵐ[μ] Z := P.conditional_right_score Q
  have hAdd := condExp_add ((hX.const_smul u).integrable (by norm_num))
    ((hY.const_smul v).integrable (by norm_num)) observedSumSigmaField
  have hUl := condExp_smul (μ := μ) u X observedSumSigmaField
  have hVl := condExp_smul (μ := μ) v Y observedSumSigmaField
  have hMean : μ[u • X + v • Y | observedSumSigmaField] =ᵐ[μ] Z := by
    filter_upwards [hAdd,hUl,hVl,hLeft,hRight] with w h₁ h₂ h₃ h₄ h₅
    rw [h₁]
    change μ[u • X | observedSumSigmaField] w + μ[v • Y | observedSumSigmaField] w = _
    rw [h₂,h₃]
    change u * μ[X | observedSumSigmaField] w + v * μ[Y | observedSumSigmaField] w = Z w
    rw [h₄,h₅,← add_mul,huv,one_mul]
  have hBound := integral_condExp_sq_le observedSumSigmaField (μ := μ) (f := u • X + v • Y) hf
  have hPow : (fun x => (μ[u • X + v • Y | observedSumSigmaField] x)^2) =ᵐ[μ] (fun x => (Z x)^2) := by
    filter_upwards [hMean] with w hw
    rw [hw]
  rw [integral_congr_ae hPow] at hBound
  calc
    _ = ∫ w, Z w^2 ∂μ := P.fisher_sum_eq_score_expectation Q
    _ ≤ ∫ w, ((u • X + v • Y) w)^2 ∂μ := hBound
    _ = _ := P.integral_input_score_combination Q u v

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
