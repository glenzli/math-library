import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal ProbabilityTheory

namespace MathLibrary.Probability.CharacteristicFunctions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exponential used in a characteristic function is integrable without moments of the readout. -/
theorem characteristic_integrand_integrable [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (t : ℝ) :
    Integrable (fun w ↦ Complex.exp ((↑(t * X w) : ℂ) * I)) μ := by
  have hMeas : AEMeasurable (fun w ↦ Complex.exp ((↑(t * X w) : ℂ) * I)) μ := by fun_prop
  refine Integrable.mono' (integrable_const (1:ℝ)) hMeas.aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  exact (Complex.norm_exp_ofReal_mul_I (t * X w)).le

/-- The characteristic function of the actual pushforward equals the original expectation. -/
theorem charFun_map_integral {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    charFun (μ.map X) t = ∫ w, Complex.exp ((↑(t * X w) : ℂ) * I) ∂μ := by
  rw [charFun_apply_real,integral_map hX (by fun_prop)]
  simp only [Complex.ofReal_mul]

/-- Its real and imaginary parts are the cosine and sine expectations on the sample space. -/
theorem charFun_map_components [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (t : ℝ) :
    (charFun (μ.map X) t).re = ∫ w, Real.cos (t * X w) ∂μ ∧
      (charFun (μ.map X) t).im = ∫ w, Real.sin (t * X w) ∂μ := by
  have hInt := characteristic_integrand_integrable hX t
  rw [charFun_map_integral hX t]
  constructor
  · simpa only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] using (integral_re hInt).symm
  · simpa only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] using (integral_im hInt).symm

/-- Affine transformations act on the original random variable and allow zero scale. -/
theorem charFun_map_affine {X : Ω → ℝ} (hX : AEMeasurable X μ) (a b t : ℝ) :
    charFun (μ.map (fun w ↦ a * X w + b)) t =
      Complex.exp ((↑(t*b):ℂ) * I) * charFun (μ.map X) (a*t) := by
  rw [charFun_map_integral ((hX.const_mul a).add_const b),charFun_map_integral hX]
  calc
    _ = ∫ w, Complex.exp ((↑(t*b):ℂ) * I) * Complex.exp ((↑((a*t) * X w):ℂ) * I) ∂μ := by
      congr with w
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := integral_const_mul _ _

/-- A discrete law gives a genuinely probability-weighted series for the characteristic function. -/
theorem charFun_pmf_readout {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : PMF A) {X : A → ℝ} (hX : AEMeasurable X p.toMeasure) (t : ℝ) :
    charFun (p.toMeasure.map X) t =
      ∑' x, ((p x).toReal : ℂ) * Complex.exp ((↑(t * X x) : ℂ) * I) := by
  rw [charFun_map_integral hX, PMF.integral_eq_tsum _ _ (characteristic_integrand_integrable hX t)]
  rfl

/-- For a finite sample space the same formula is a finite sum. -/
theorem charFun_finite_readout {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : PMF A) (X : A → ℝ) (t : ℝ) :
    charFun (p.toMeasure.map X) t =
      ∑ x, ((p x).toReal : ℂ) * Complex.exp ((↑(t * X x) : ℂ) * I) := by
  rw [charFun_pmf_readout p Measurable.of_discrete.aemeasurable, tsum_fintype]

end MathLibrary.Probability.CharacteristicFunctions
