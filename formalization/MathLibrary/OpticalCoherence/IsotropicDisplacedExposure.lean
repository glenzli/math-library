import MathLibrary.OpticalCoherence.DisplacedGaussianExposureCumulants
import MathLibrary.OpticalCoherence.GaussianTotalEnergyExamples

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ProbabilityTheory BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem isotropic_displaced_exposure_mgf (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam : ℂ) • b i) (m : H) (t : ℝ) (ht : t * lam < 1) :
    mgf (fun ω => ‖m + A ω‖ ^ 2) μ t =
      ((1 - t * lam) ^ Fintype.card ι)⁻¹ * Real.exp (t * ‖m‖ ^ 2 / (1 - t * lam)) := by
  have hNorm := (hilbert_parseval_hasSum b m).tsum_eq
  rw [tsum_fintype] at hNorm
  rw [displaced_gaussian_exposure_transform_spectral b hA (fun _ => lam) he m t (fun _ => ht),
    Finset.prod_const, Finset.card_univ]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hNorm]

private theorem isotropic_displaced_exposure_law_eq (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) {lam : ℝ} (hlam : 0 < lam)
    (he : ∀ i, covariance μ A (b i) = (lam : ℂ) • b i) (m m' : H) (hm : ‖m'‖ ^ 2 = ‖m‖ ^ 2) :
    μ.map (fun ω => ‖m' + A ω‖ ^ 2) = μ.map (fun ω => ‖m + A ω‖ ^ 2) := by
  let e := b.toOrthonormalBasis.repr
  let X := fun ω => e (m' + A ω)
  let Y := fun ω => e (m + A ω)
  have hX : MemLp X 2 μ :=
    ((memLp_const m').add hA.memLp).continuousLinearMap_comp e.toLinearIsometry.toContinuousLinearMap
  have hY : MemLp Y 2 μ :=
    ((memLp_const m).add hA.memLp).continuousLinearMap_comp e.toLinearIsometry.toContinuousLinearMap
  have hLaw : totalEnergyLaw μ X = totalEnergyLaw μ Y := by
    apply total_energy_laplace_determine X Y hX hY
    intro s hs
    have ht : -s * lam < 1 := lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hlam.le) zero_lt_one
    simp only [X, Y, e, LinearIsometryEquiv.norm_map]
    change mgf (fun ω => ‖m' + A ω‖ ^ 2) μ (-s) = mgf (fun ω => ‖m + A ω‖ ^ 2) μ (-s)
    rw [isotropic_displaced_exposure_mgf b hA lam he m' (-s) ht,
      isotropic_displaced_exposure_mgf b hA lam he m (-s) ht, hm]
  simpa only [totalEnergyLaw, ← EuclideanSpace.norm_sq_eq, X, Y, e, LinearIsometryEquiv.norm_map] using hLaw

/-- Math Workspace anchor: h-24a0cd1815171d29.
Math Workspace anchor: h-281da1a17b8eeddf.
Exercise 15.4. The full exposure law is direction-independent at fixed
displacement norm, and the exposure transform and variance-to-mean ratio are exact. -/
theorem isotropic_displaced_exposure_exercise [Nonempty ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) {lam : ℝ} (hlam : 0 < lam)
    (he : ∀ i, covariance μ A (b i) = (lam : ℂ) • b i) (m : H) :
    let n := (Fintype.card ι : ℝ)
    let r := ‖m‖ ^ 2
    let Q := fun ω => ‖m + A ω‖ ^ 2
    (∀ m' : H, ‖m'‖ ^ 2 = r → μ.map (fun ω => ‖m' + A ω‖ ^ 2) = μ.map Q) ∧
    (∀ t, t * lam < 1 → mgf Q μ t = ((1 - t * lam) ^ Fintype.card ι)⁻¹ * Real.exp (t * r / (1 - t * lam))) ∧
    Var[Q; μ] / (∫ ω, Q ω ∂μ) = (n * lam ^ 2 + 2 * lam * r) / (n * lam + r) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun m' hm => isotropic_displaced_exposure_law_eq b hA hlam he m m' hm
  · exact isotropic_displaced_exposure_mgf b hA lam he m
  · obtain ⟨hMean, hVar⟩ := displaced_gaussian_exposure_mean_variance b hA (fun _ => lam) he m
    have hNorm := (hilbert_parseval_hasSum b m).tsum_eq
    rw [tsum_fintype] at hNorm
    rw [← Finset.sum_mul, hNorm] at hVar
    rw [hMean, hVar]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    ring

end MathLibrary.OpticalCoherence
