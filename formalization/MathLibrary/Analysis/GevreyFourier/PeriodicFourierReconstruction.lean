import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ContDiff ENat

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))

private theorem two_pi_fourier_eval (k : ℤ) (t : ℝ) :
    fourier k (t : AddCircle τ) = Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']

/-- The normalized absolutely summable Fourier coefficients of a continuous
`2π`-periodic function reconstruct it at every real point. -/
theorem hasSum_two_pi_fourier_series {f : ℝ → ℂ} (hContinuous : Continuous f)
    (hPeriodic : Function.Periodic f τ) (hAbsolute : Summable (fun k : ℤ => ‖C₂π f k‖))
    (t : ℝ) :
    HasSum (fun k : ℤ => C₂π f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (f t) := by
  letI : Fact (0 < τ) := ⟨by positivity⟩
  have hEnds : f 0 = f τ := by simpa only [zero_add] using (hPeriodic 0).symm
  let F : C(AddCircle τ, ℂ) :=
    ⟨AddCircle.liftIoc τ 0 f, AddCircle.liftIoc_zero_continuous hEnds hContinuous.continuousOn⟩
  have hLift : (F : AddCircle τ → ℂ) = hPeriodic.lift := by
    apply AddCircle.Ioc_ext τ (0 : ℝ)
    intro x hx
    change AddCircle.liftIoc τ 0 f (x : AddCircle τ) = hPeriodic.lift (x : AddCircle τ)
    rw [AddCircle.liftIoc_coe_apply hx, Function.Periodic.lift_coe]
  have hValue : F (t : AddCircle τ) = f t := by
    change (F : AddCircle τ → ℂ) (t : AddCircle τ) = f t
    rw [hLift, Function.Periodic.lift_coe]
  have hCoeff (k : ℤ) : fourierCoeff F k = C₂π f k := by
    change fourierCoeff (AddCircle.liftIoc τ 0 f) k = _
    simpa only [zero_add] using (fourierCoeff_liftIoc_eq (T := τ) (a := (0 : ℝ)) f k)
  have hSum : Summable (fun k : ℤ => ‖fourierCoeff F k‖) := by
    simpa only [hCoeff] using hAbsolute
  simpa only [hCoeff, hValue, smul_eq_mul, two_pi_fourier_eval] using
    has_pointwise_sum_fourier_series_of_summable hSum.of_norm (t : AddCircle τ)

private noncomputable def fourierDerivativeTerm (c : ℤ → ℂ) (n : ℕ) (k : ℤ) (t : ℝ) : ℂ :=
  (Complex.I * (k : ℂ)) ^ n * c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))

private theorem norm_fourierDerivativeTerm (c : ℤ → ℂ) (n : ℕ) (k : ℤ) (t : ℝ) :
    ‖fourierDerivativeTerm c n k t‖ = |(k : ℝ)| ^ n * ‖c k‖ := by
  have hPhase : ‖Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
  rw [fourierDerivativeTerm, norm_mul, hPhase, mul_one, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_intCast]

private theorem hasDerivAt_fourierDerivativeTerm (c : ℤ → ℂ) (n : ℕ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fourierDerivativeTerm c n k) (fourierDerivativeTerm c (n + 1) k t) t := by
  let z : ℂ := Complex.I * (k : ℂ)
  have hPhase : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)))
      (Complex.exp (z * (t : ℂ)) * z) t := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (t : ℂ)).const_mul z).cexp).comp_ofReal
  change HasDerivAt (fun x : ℝ => z ^ n * c k * Complex.exp (z * (x : ℂ)))
    (z ^ (n + 1) * c k * Complex.exp (z * (t : ℂ))) t
  rw [show z ^ (n + 1) * c k * Complex.exp (z * (t : ℂ)) =
    z ^ n * c k * (Complex.exp (z * (t : ℂ)) * z) by rw [pow_succ]; ring]
  exact hPhase.const_mul _

/-- All absolute Fourier moments suffice for smoothness and pointwise reconstruction
of every iterated derivative by the corresponding absolutely convergent series. -/
theorem periodic_fourier_reconstruction_of_summable_moments {f : ℝ → ℂ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hMoments : ∀ n : ℕ, Summable (fun k : ℤ => |(k : ℝ)| ^ n * ‖C₂π f k‖)) :
    ContDiff ℝ ∞ f ∧ ∀ (n : ℕ) (t : ℝ),
      HasSum (fun k : ℤ =>
        (Complex.I * (k : ℂ)) ^ n * C₂π f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        (iteratedDeriv n f t) := by
  let c := C₂π f
  have hSummable (n : ℕ) (t : ℝ) : Summable (fun k : ℤ => fourierDerivativeTerm c n k t) :=
    (hMoments n).of_norm_bounded (fun k => (norm_fourierDerivativeTerm c n k t).le)
  have hDerivative (n : ℕ) (t : ℝ) :
      HasDerivAt (fun x : ℝ => ∑' k : ℤ, fourierDerivativeTerm c n k x)
        (∑' k : ℤ, fourierDerivativeTerm c (n + 1) k t) t := by
    exact hasDerivAt_tsum (hMoments (n + 1)) (fun k x => hasDerivAt_fourierDerivativeTerm c n k x)
      (fun k x => (norm_fourierDerivativeTerm c (n + 1) k x).le) (hSummable n 0) t
  have hIdentity (n : ℕ) : iteratedDeriv n f = fun t : ℝ => ∑' k : ℤ, fourierDerivativeTerm c n k t := by
    induction n with
    | zero =>
        funext t
        rw [iteratedDeriv_zero]
        have hAbsolute : Summable (fun k : ℤ => ‖C₂π f k‖) := by
          simpa only [pow_zero, one_mul] using hMoments 0
        have hBase : HasSum (fun k : ℤ => fourierDerivativeTerm c 0 k t) (f t) := by
          simpa only [fourierDerivativeTerm, c, pow_zero, one_mul] using
            hasSum_two_pi_fourier_series hContinuous hPeriodic hAbsolute t
        exact hBase.tsum_eq.symm
    | succ n ih =>
        rw [iteratedDeriv_succ, ih]
        exact funext (fun t => (hDerivative n t).deriv)
  refine ⟨?_, ?_⟩
  · apply contDiff_of_differentiable_iteratedDeriv
    intro n _
    rw [hIdentity n]
    exact fun t => (hDerivative n t).differentiableAt
  · intro n t
    rw [hIdentity n]
    exact (hSummable n t).hasSum

/-- The sum of the absolute Fourier moments bounds the corresponding
derivative uniformly on the entire real line. -/
theorem norm_iteratedDeriv_le_periodic_fourier_moment {f : ℝ → ℂ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hMoments : ∀ n : ℕ, Summable (fun k : ℤ => |(k : ℝ)| ^ n * ‖C₂π f k‖))
    (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n f t‖ ≤ ∑' k : ℤ, |(k : ℝ)| ^ n * ‖C₂π f k‖ := by
  have hSeries : HasSum (fun k : ℤ => fourierDerivativeTerm (C₂π f) n k t)
      (iteratedDeriv n f t) :=
    (periodic_fourier_reconstruction_of_summable_moments hContinuous hPeriodic hMoments).2 n t
  have hNorm : (fun k : ℤ => ‖fourierDerivativeTerm (C₂π f) n k t‖) =
      (fun k : ℤ => |(k : ℝ)| ^ n * ‖C₂π f k‖) :=
    funext (fun k => norm_fourierDerivativeTerm (C₂π f) n k t)
  rw [← hSeries.tsum_eq, ← hNorm]
  exact norm_tsum_le_tsum_norm (hNorm ▸ hMoments n)

end MathLibrary.Analysis
