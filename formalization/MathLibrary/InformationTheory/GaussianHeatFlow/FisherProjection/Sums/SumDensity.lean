import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.ScoreMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The actual convolution density and its derivative for two real mixtures
-/

open scoped Topology MeasureTheory ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

namespace RealGaussianMixture

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ)

theorem density_bounded (t : ℝ) (ht : P.ValidAt t) : ∃ C > 0, ∀ x, P.density t x ≤ C := by
  obtain ⟨_,_,C,c,_,_,hC,hc,h⟩ := P.compact_time_bounds t t ht le_rfl
  refine ⟨C,zero_lt_one.trans_le hC,fun x => ?_⟩
  have hExp : Real.exp (-c*x^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  calc
    _ ≤ C * gaussianEnvelope 0 c x := (h t ⟨le_rfl,le_rfl⟩ x).2.1
    _ = C * Real.exp (-c*x^2) := by simp [gaussianEnvelope]
    _ ≤ C := mul_le_of_le_one_right (zero_le_one.trans hC) hExp

theorem derivative_bounded (t : ℝ) (ht : P.ValidAt t) : ∃ B > 0, ∀ x, |P.derivative t x| ≤ B := by
  obtain ⟨_,_,C,c,_,_,hC,hc,h⟩ := P.compact_time_bounds t t ht le_rfl
  refine ⟨C*(2+1/c),by positivity,fun x => ?_⟩
  have hExp : Real.exp (-c*x^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  have hr : 1+|x| ≤ 2+x^2 := by
    nlinarith [sq_nonneg (|x| - 1/2), sq_abs x]
  have hEr : c * x^2 * Real.exp (-c*x^2) ≤ 1 := by
    have h := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp (c*x^2))
    calc
      _ ≤ Real.exp (c*x^2)*Real.exp (-c*x^2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hEr' : x^2*Real.exp (-c*x^2) ≤ 1/c := by
    apply (le_div_iff₀ hc).mpr
    convert hEr using 1
    ring
  apply ((h t ⟨le_rfl,le_rfl⟩ x).2.2.2.2.1).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  unfold gaussianEnvelope
  rw [pow_one]
  calc
    _ ≤ (2+x^2)*Real.exp (-c*x^2) := mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)
    _ = 2*Real.exp (-c*x^2) + x^2*Real.exp (-c*x^2) := by ring
    _ ≤ _ := by linarith only [hExp,hEr']

def sumDensity (z : ℝ) : ℝ := ∫ x, P.density 0 x * Q.density 0 (z-x)

def sumDensityDerivative (z : ℝ) : ℝ := ∫ x, P.density 0 x * Q.derivative 0 (z-x)

theorem sumDensity_integrand_integrable (z : ℝ) :
    Integrable (fun x => P.density 0 x * Q.density 0 (z-x)) := by
  have hP := P.validAt_of_nonneg (t := 0) le_rfl
  have hQ := Q.validAt_of_nonneg (t := 0) le_rfl
  obtain ⟨C,_,hC⟩ := Q.density_bounded 0 hQ
  have hf : Measurable (fun x => P.density 0 x * Q.density 0 (z-x)) :=
    (P.continuous_density 0).measurable.mul ((Q.continuous_density 0).measurable.comp
      (measurable_const.sub measurable_id))
  refine ((P.density_and_derivatives_integrable hP).1.const_mul C).mono' hf.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (P.density_pos hP x) (Q.density_pos hQ (z-x))), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC (z-x)) (P.density_pos hP x).le

theorem sumDensity_pos (z : ℝ) : 0 < P.sumDensity Q z := by
  have hp (x : ℝ) : 0 < P.density 0 x * Q.density 0 (z-x) :=
    mul_pos (P.density_pos (P.validAt_of_nonneg le_rfl) x)
      (Q.density_pos (Q.validAt_of_nonneg le_rfl) (z-x))
  rw [sumDensity, integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (P.sumDensity_integrand_integrable Q z)]
  have hSupp : Function.support (fun x => P.density 0 x * Q.density 0 (z-x)) = univ :=
    Set.eq_univ_of_forall fun x => (hp x).ne'
  rw [hSupp, Real.volume_univ]
  simp

theorem sumDensity_comm : P.sumDensity Q = Q.sumDensity P := by
  funext z
  unfold sumDensity
  let R (y : ℝ) := Q.density 0 y * P.density 0 (z-y)
  calc
    _ = ∫ x, R (z-x) := by
      apply integral_congr_ae
      exact .of_forall fun x => by dsimp [R]; rw [sub_sub_cancel, mul_comm]
    _ = _ := integral_sub_left_eq_self R volume z

theorem sumDensity_hasDerivAt (z : ℝ) :
    HasDerivAt (P.sumDensity Q) (P.sumDensityDerivative Q z) z := by
  have hP := P.validAt_of_nonneg (t := 0) le_rfl
  have hQ := Q.validAt_of_nonneg (t := 0) le_rfl
  obtain ⟨B,_,hB⟩ := Q.derivative_bounded 0 hQ
  let F (s x : ℝ) := P.density 0 x * Q.density 0 (s-x)
  let F' (s x : ℝ) := P.density 0 x * Q.derivative 0 (s-x)
  have hm (s : ℝ) : AEStronglyMeasurable (F s) :=
    ((P.continuous_density 0).measurable.mul ((Q.continuous_density 0).measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' z) :=
    ((P.continuous_density 0).measurable.mul ((Q.continuous_derivative 0).measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hdiff (x s : ℝ) (hs : s ∈ (univ : Set ℝ)) : HasDerivAt (fun u => F u x) (F' s x) s := by
    have h := ((Q.density_hasDerivAt hQ (s-x)).comp s ((hasDerivAt_id s).sub_const x)).const_mul
      (P.density 0 x)
    simpa only [F,F',mul_one] using h
  have hBound (x s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖F' s x‖ ≤ B * P.density 0 x := by
    change ‖P.density 0 x * Q.derivative 0 (s-x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.density_pos hP x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) (P.density_pos hP x).le
  have hInt := (P.density_and_derivatives_integrable hP).1.const_mul B
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem (.of_forall hm)
    (P.sumDensity_integrand_integrable Q z) hm'
    (.of_forall hBound) hInt (.of_forall hdiff)).2

theorem continuous_sumDensity : Continuous (P.sumDensity Q) :=
  continuous_iff_continuousAt.mpr fun z => (P.sumDensity_hasDerivAt Q z).continuousAt

theorem sumDensity_score (z : ℝ) :
    scalarScore (P.sumDensity Q) z = P.sumDensityDerivative Q z / P.sumDensity Q z :=
  ((P.sumDensity_hasDerivAt Q z).log (P.sumDensity_pos Q z).ne').deriv

theorem measurable_sumDensityDerivative : Measurable (P.sumDensityDerivative Q) := by
  have h : StronglyMeasurable (Function.uncurry (fun x z => P.density 0 x * Q.derivative 0 (z-x))) :=
    (((P.continuous_density 0).measurable.comp measurable_fst).mul
      ((Q.continuous_derivative 0).measurable.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable
  exact h.integral_prod_left.measurable

theorem measurable_sumDensityScore : Measurable (scalarScore (P.sumDensity Q)) := by
  rw [show scalarScore (P.sumDensity Q) =
      fun z => P.sumDensityDerivative Q z / P.sumDensity Q z from funext (P.sumDensity_score Q)]
  exact (P.measurable_sumDensityDerivative Q).div (P.continuous_sumDensity Q).measurable

theorem sumLaw_withDensity :
    P.law 0 ∗ Q.law 0 = (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (P.sumDensity Q z)) := by
  have hp := P.validAt_of_nonneg (t := 0) le_rfl
  have hq := Q.validAt_of_nonneg (t := 0) le_rfl
  have hf : Measurable (fun x => ENNReal.ofReal (P.density 0 x)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_density 0).measurable
  have hg : Measurable (fun x => ENNReal.ofReal (Q.density 0 x)) :=
    ENNReal.measurable_ofReal.comp (Q.continuous_density 0).measurable
  rw [P.law_withDensity hp, Q.law_withDensity hq, conv_withDensity_eq_lconvolution hf hg]
  congr 1
  funext z
  rw [lconvolution_def, sumDensity, ofReal_integral_eq_lintegral_ofReal (P.sumDensity_integrand_integrable Q z)
    (.of_forall fun x => mul_nonneg (P.density_pos hp x).le (Q.density_pos hq (z-x)).le)]
  refine lintegral_congr fun x => ?_
  rw [show -x+z = z-x by ring, ENNReal.ofReal_mul (P.density_pos hp x).le]

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
