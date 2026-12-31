import MathLibrary.FourierAndHarmonicAnalysis.FejerKernel
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "circleHaar" => (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)

private theorem integrable_circle_convolution_integrand {f K : PeriodicCircle → ℂ}
    (hf : Integrable f circleHaar) (hK : Integrable K circleHaar) :
    Integrable (fun z : PeriodicCircle × PeriodicCircle => f (z.1 - z.2) * K z.2)
      (Measure.prod circleHaar circleHaar) := by
  simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
    hK.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf

/-- Math Workspace anchor: h-d01144c1718d2cfd

The convolution defining integral is absolutely convergent for almost every point of the circle. -/
theorem ae_integrable_periodic_convolution {f K : PeriodicCircle → ℂ}
    (hf : MemLp f 2 circleHaar) (hK : Integrable K circleHaar) :
    ∀ᵐ x ∂circleHaar, Integrable (fun t => f (x - t) * K t) circleHaar :=
  (integrable_circle_convolution_integrand (hf.integrable (by norm_num)) hK).prod_right_ae

private theorem norm_sq_periodic_convolution_le {f K : PeriodicCircle → ℂ}
    (hf : Integrable f circleHaar) (hK : Integrable K circleHaar) (x : PeriodicCircle)
    (hweighted : Integrable (fun t => ‖K t‖ * ‖f (x - t)‖ ^ 2) circleHaar) :
    ‖periodic_convolution f K x‖ ^ 2 ≤
      (∫ t, ‖K t‖ ∂circleHaar) * ∫ t, ‖K t‖ * ‖f (x - t)‖ ^ 2 ∂circleHaar := by
  let a (t : PeriodicCircle) := Real.sqrt ‖K t‖
  let b (t : PeriodicCircle) := a t * ‖f (x - t)‖
  have ha : AEStronglyMeasurable a circleHaar :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hK.norm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hb : AEStronglyMeasurable b circleHaar := ha.mul (hf.comp_sub_left x).aestronglyMeasurable.norm
  have ha_sq (t : PeriodicCircle) : a t ^ 2 = ‖K t‖ := Real.sq_sqrt (norm_nonneg _)
  have hb_sq (t : PeriodicCircle) : b t ^ 2 = ‖K t‖ * ‖f (x - t)‖ ^ 2 := by
    dsimp only [b]
    rw [mul_pow, ha_sq]
  have ha_lp : MemLp a 2 circleHaar :=
    (memLp_two_iff_integrable_sq ha).2 (by simpa only [ha_sq] using hK.norm)
  have hb_lp : MemLp b 2 circleHaar :=
    (memLp_two_iff_integrable_sq hb).2 (by simpa only [hb_sq] using hweighted)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun t => (show 0 ≤ a t from Real.sqrt_nonneg _))
    (ae_of_all _ fun t => (show 0 ≤ b t from mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    (by simpa using ha_lp) (by simpa using hb_lp)
  simp only [Real.rpow_two, ha_sq, hb_sq, ← Real.sqrt_eq_rpow] at hHolder
  have hNorm : ‖periodic_convolution f K x‖ ≤ ∫ t, a t * b t ∂circleHaar := by
    calc
      _ ≤ ∫ t, ‖f (x - t) * K t‖ ∂circleHaar := norm_integral_le_integral_norm _
      _ = _ := by
        apply integral_congr_ae
        refine ae_of_all _ fun t => ?_
        change ‖f (x - t) * K t‖ = a t * (a t * ‖f (x - t)‖)
        rw [norm_mul, ← mul_assoc, ← pow_two, ha_sq, mul_comm]
  have hK0 : 0 ≤ ∫ t, ‖K t‖ ∂circleHaar := integral_nonneg fun _ => norm_nonneg _
  have hweighted0 : 0 ≤ ∫ t, ‖K t‖ * ‖f (x - t)‖ ^ 2 ∂circleHaar :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  simpa only [mul_pow, Real.sq_sqrt hK0, Real.sq_sqrt hweighted0] using
    pow_le_pow_left₀ (norm_nonneg _) (hNorm.trans hHolder) 2

/-- Math Workspace anchor: h-d01144c1718d2cfd

Convolution with an integrable kernel sends square-integrable circle functions to `L²`. -/
theorem memLp_periodic_convolution {f K : PeriodicCircle → ℂ}
    (hf : MemLp f 2 circleHaar) (hK : Integrable K circleHaar) :
    MemLp (periodic_convolution f K) 2 circleHaar := by
  have hf1 := hf.integrable (by norm_num)
  have hconvolution : Integrable (periodic_convolution f K) circleHaar :=
    (integrable_circle_convolution_integrand hf1 hK).integral_prod_left
  have hf_sq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hweighted : Integrable (fun z : PeriodicCircle × PeriodicCircle =>
      ‖K z.2‖ * ‖f (z.1 - z.2)‖ ^ 2) (Measure.prod circleHaar circleHaar) :=
    hK.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf_sq
  apply (memLp_two_iff_integrable_sq_norm hconvolution.aestronglyMeasurable).2
  refine (hweighted.integral_prod_left.const_mul (∫ t, ‖K t‖ ∂circleHaar)).mono_nonneg
    (hconvolution.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards [hweighted.prod_right_ae] with x hx
  exact norm_sq_periodic_convolution_le hf1 hK x hx

private theorem norm_circle_character (k : ℤ) (x : PeriodicCircle) : ‖fourier k x‖ = 1 := by
  simp [fourier_apply]

/-- Math Workspace anchor: h-d01144c1718d2cfd

The product with a Fourier phase is integrable on the product circle before applying Fubini. -/
theorem integrable_periodic_convolution_phase {f K : PeriodicCircle → ℂ}
    (hf : MemLp f 2 circleHaar) (hK : Integrable K circleHaar) (k : ℤ) :
    Integrable (fun z : PeriodicCircle × PeriodicCircle =>
      f (z.1 - z.2) * K z.2 * fourier (-k) z.1) (Measure.prod circleHaar circleHaar) := by
  apply (integrable_circle_convolution_integrand (hf.integrable (by norm_num)) hK).mul_bdd (c := 1)
  · exact ((fourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable
  · exact ae_of_all _ (fun z => (norm_circle_character (-k) z.1).le)

/-- Math Workspace anchor: h-d01144c1718d2cfd

The absolute double integral equals the product of the two `L¹` integrals. -/
theorem integral_norm_periodic_convolution_phase (f K : PeriodicCircle → ℂ) (k : ℤ) :
    (∫ t, ∫ x, ‖f (x - t) * K t * fourier (-k) x‖ ∂circleHaar ∂circleHaar) =
      (∫ x, ‖f x‖ ∂circleHaar) * (∫ t, ‖K t‖ ∂circleHaar) := by
  have hshift (t : PeriodicCircle) : (∫ x, ‖f (x - t)‖ * ‖K t‖ ∂circleHaar) =
      (∫ x, ‖f x‖ ∂circleHaar) * ‖K t‖ := by
    calc
      _ = (∫ x, ‖f (x - t)‖ ∂circleHaar) * ‖K t‖ :=
        integral_mul_const _ (fun x : PeriodicCircle => ‖f (x - t)‖)
      _ = _ := by rw [integral_sub_right_eq_self (fun x : PeriodicCircle => ‖f x‖)]
  simp only [norm_mul, norm_circle_character, mul_one, hshift]
  exact integral_const_mul _ (fun t : PeriodicCircle => ‖K t‖)

private theorem circle_character_split (k : ℤ) (x t : PeriodicCircle) :
    fourier k x = fourier k (x - t) * fourier k t := by
  simp only [fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add, ← smul_add, sub_add_cancel]

/-- Math Workspace anchor: h-d01144c1718d2cfd

Every Fourier coefficient of the normalized circle convolution is the product of the coefficients. -/
theorem fourierCoeff_periodic_convolution {f K : PeriodicCircle → ℂ}
    (hf : MemLp f 2 circleHaar) (hK : Integrable K circleHaar) (k : ℤ) :
    fourierCoeff (periodic_convolution f K) k = fourierCoeff f k * fourierCoeff K k := by
  calc
    _ = ∫ x, ∫ t, f (x - t) * K t * fourier (-k) x ∂circleHaar ∂circleHaar := by
      change (∫ x, fourier (-k) x * (∫ t, f (x - t) * K t ∂circleHaar) ∂circleHaar) = _
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      calc
        _ = ∫ t, fourier (-k) x * (f (x - t) * K t) ∂circleHaar :=
          (integral_const_mul _ (fun t : PeriodicCircle => f (x - t) * K t)).symm
        _ = _ := integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    _ = ∫ t, ∫ x, f (x - t) * K t * fourier (-k) x ∂circleHaar ∂circleHaar :=
      integral_integral_swap (integrable_periodic_convolution_phase hf hK k)
    _ = ∫ t, fourierCoeff f k * (fourier (-k) t * K t) ∂circleHaar := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      calc
        _ = ∫ x, (fourier (-k) t * K t) * (fourier (-k) (x - t) * f (x - t)) ∂circleHaar := by
          apply integral_congr_ae
          refine ae_of_all _ fun x => ?_
          change f (x - t) * K t * fourier (-k) x = _
          rw [circle_character_split (-k) x t]
          ring
        _ = (fourier (-k) t * K t) *
            (∫ x, fourier (-k) (x - t) * f (x - t) ∂circleHaar) :=
          integral_const_mul _ (fun x : PeriodicCircle => fourier (-k) (x - t) * f (x - t))
        _ = _ := by
          rw [integral_sub_right_eq_self (fun x : PeriodicCircle => fourier (-k) x * f x)]
          exact mul_comm _ _
    _ = _ := integral_const_mul _ (fun t : PeriodicCircle => fourier (-k) t * K t)

end

end MathLibrary.FourierAndHarmonicAnalysis
