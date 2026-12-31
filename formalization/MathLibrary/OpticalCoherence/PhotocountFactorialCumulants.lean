import MathLibrary.OpticalCoherence.PhotocountGeneratingFunction
import Mathlib.Analysis.Calculus.Deriv.CompMul

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped NNReal ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

private theorem iteratedDeriv_scale_argument (f : ℝ → ℝ) (a : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t => f (a * t)) = fun t => a ^ m * iteratedDeriv m f (a * t) := by
  induction m with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ m ih =>
    funext t
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field,
      deriv_comp_mul_left a (iteratedDeriv m f), iteratedDeriv_succ, smul_eq_mul, pow_succ, mul_assoc]

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-53b0ece09dc05c6d.
The actual factorial moment generating integral and the rescaled exposure MGF
are both integrable and equal on a neighborhood of zero. -/
theorem hilbertPhotocount_factorialMGF_source {ι : Type*} [Countable ι] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (η : NNReal) :
    ∀ᶠ t : ℝ in 𝓝 0,
      Integrable (fun ω => Real.exp (((η : ℝ) * t) * ‖A ω‖ ^ 2)) μ ∧
      Integrable (fun k : ℕ => (1 + t) ^ k) (hilbertPhotocountLaw hA η) ∧
      photocountPGF (hilbertPhotocountLaw hA η) (1 + t) = mgf (fun ω => ‖A ω‖ ^ 2) μ ((η : ℝ) * t) := by
  have hEnergy : integrableExpSet (fun ω => ‖A ω‖ ^ 2) μ ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.mp (eigen_energy_integrableExpSet_zero_interior b hA lam he)
  have hScale : Tendsto (fun t : ℝ => (η : ℝ) * t) (𝓝 0) (𝓝 0) := by
    have hCont : Continuous (fun t : ℝ => (η : ℝ) * t) := by fun_prop
    simpa only [mul_zero] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, (-1 : ℝ) < t := Ioi_mem_nhds (by norm_num)
  filter_upwards [hScale.eventually hEnergy, hNear] with t ht htz
  have hInt : Integrable (fun ω => Real.exp (((η : ℝ) * t) * ‖A ω‖ ^ 2)) μ := ht
  have hEq := hilbertPhotocount_pgf_energy hA η (1 + t) (by linarith : 0 ≤ 1 + t)
  rw [add_sub_cancel_left] at hEq
  refine ⟨hInt, ?_, hEq⟩
  by_contra hn
  unfold photocountPGF at hEq
  rw [integral_undef hn] at hEq
  exact (mgf_pos hInt).ne' hEq.symm

/-- Math Workspace anchor: h-53b0ece09dc05c6d.
Every factorial cumulant is the corresponding exposure cumulant scaled by
the matching power of the conversion rate. -/
theorem hilbertPhotocount_factorialCumulant_source {A : Ω → H} (hA : ProperHilbertGaussian μ A)
    (η : NNReal) (m : ℕ) :
    iteratedDeriv m (photocountFactorialCGF (hilbertPhotocountLaw hA η)) 0 =
      (η : ℝ) ^ m * iteratedDeriv m (cgf (fun ω => ‖A ω‖ ^ 2) μ) 0 := by
  rw [(hilbertPhotocount_factorialCGF_local hA η).iteratedDeriv_eq m, iteratedDeriv_scale_argument]
  simp only [mul_zero]

end MathLibrary.OpticalCoherence
