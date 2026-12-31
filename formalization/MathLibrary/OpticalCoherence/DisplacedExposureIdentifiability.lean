import MathLibrary.OpticalCoherence.DisplacedSpectralPoleUniqueness
import MathLibrary.OpticalCoherence.FiniteCubeMomentUniqueness

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

private def exposureLaplaceCoordinate (x : ℝ) : FiniteIntensityCube Unit := fun _ =>
  ⟨Real.exp (-(max x 0)), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩⟩

private theorem exposureLaplaceCoordinate_measurable : Measurable exposureLaplaceCoordinate := by
  apply measurable_pi_lambda
  intro i
  exact (Real.measurable_exp.comp (measurable_id.max measurable_const).neg).subtype_mk

private def recoverExposureCoordinate (x : FiniteIntensityCube Unit) : ℝ := -Real.log (x () : ℝ)

private theorem recoverExposureCoordinate_measurable : Measurable recoverExposureCoordinate :=
  (Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply ()))).neg

/-- Laplace integrals determine the complete law of a nonnegative exposure,
even if the two exposures live on different probability spaces. -/
theorem nonneg_exposure_laplace_determines {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Ω → ℝ) (Q' : Ω' → ℝ) (hQ : AEMeasurable Q μ) (hQ' : AEMeasurable Q' ν)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ Q ω) (hNonneg' : ∀ᵐ ω ∂ν, 0 ≤ Q' ω)
    (hLaplace : ∀ t : ℝ, 0 ≤ t → mgf Q μ (-t) = mgf Q' ν (-t)) : μ.map Q = ν.map Q' := by
  let U := exposureLaplaceCoordinate ∘ Q
  let V := exposureLaplaceCoordinate ∘ Q'
  have hU : AEMeasurable U μ := exposureLaplaceCoordinate_measurable.comp_aemeasurable hQ
  have hV : AEMeasurable V ν := exposureLaplaceCoordinate_measurable.comp_aemeasurable hQ'
  letI : IsProbabilityMeasure (μ.map U) := Measure.isProbabilityMeasure_map hU
  letI : IsProbabilityMeasure (ν.map V) := Measure.isProbabilityMeasure_map hV
  have hPush : μ.map U = ν.map V := by
    apply finite_cube_moments_determine
    intro a
    have hMonomial : (fun y : FiniteIntensityCube Unit => ∏ i, (y i : ℝ) ^ a i) = cubeMonomial a :=
      funext fun y => (cube_monomial_apply a y).symm
    rw [hMonomial, integral_map hU (cubeMonomial a).continuous.stronglyMeasurable.aestronglyMeasurable,
      integral_map hV (cubeMonomial a).continuous.stronglyMeasurable.aestronglyMeasurable]
    have hPower (x : ℝ) (hx : 0 ≤ x) : cubeMonomial a (exposureLaplaceCoordinate x) =
        Real.exp (-(a () : ℝ) * x) := by
      rw [cube_monomial_apply, Fintype.prod_unique]
      change Real.exp (-(max x 0)) ^ a () = _
      rw [max_eq_left hx, ← Real.exp_nat_mul, mul_neg, neg_mul]
    calc
      _ = mgf Q μ (-(a () : ℝ)) := integral_congr_ae (hNonneg.mono fun ω hω => hPower (Q ω) hω)
      _ = mgf Q' ν (-(a () : ℝ)) := hLaplace _ (Nat.cast_nonneg _)
      _ = _ := (integral_congr_ae (hNonneg'.mono fun ω hω => hPower (Q' ω) hω)).symm
  have hRec : recoverExposureCoordinate ∘ U =ᵐ[μ] Q := by
    filter_upwards [hNonneg] with ω hω
    change -Real.log (Real.exp (-(max (Q ω) 0))) = Q ω
    rw [Real.log_exp, neg_neg, max_eq_left hω]
  have hRec' : recoverExposureCoordinate ∘ V =ᵐ[ν] Q' := by
    filter_upwards [hNonneg'] with ω hω
    change -Real.log (Real.exp (-(max (Q' ω) 0))) = Q' ω
    rw [Real.log_exp, neg_neg, max_eq_left hω]
  calc
    μ.map Q = (μ.map U).map recoverExposureCoordinate := by
      rw [AEMeasurable.map_map_of_aemeasurable recoverExposureCoordinate_measurable.aemeasurable hU]
      exact Measure.map_congr hRec.symm
    _ = (ν.map V).map recoverExposureCoordinate := by rw [hPush]
    _ = ν.map Q' := by
      rw [AEMeasurable.map_map_of_aemeasurable recoverExposureCoordinate_measurable.aemeasurable hV]
      exact Measure.map_congr hRec'

private theorem group_displaced_log_factors {ι : Type*} [Fintype ι]
    (lam r : ι → ℝ) (hLam : ∀ i, 0 ≤ lam i) (t : ℝ) :
    (∑ i, (-Real.log (1 - t * lam i) + t * r i / (1 - t * lam i))) =
      t * displacedSpectralEnergy lam r 0 +
        ∑ x ∈ positiveDisplacedSpectrum lam,
          (-(displacedSpectralMultiplicity lam x : ℝ) * Real.log (1 - t * x) +
            t * displacedSpectralEnergy lam r x / (1 - t * x)) := by
  classical
  let f (i : ι) := -Real.log (1 - t * lam i) + t * r i / (1 - t * lam i)
  let s := Finset.univ.filter (fun i => 0 < lam i)
  let u := Finset.univ.filter (fun i => ¬0 < lam i)
  have hZero : u = Finset.univ.filter (fun i => lam i = 0) := by
    ext i
    simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => le_antisymm (le_of_not_gt h) (hLam i), fun h => by rw [h]; exact lt_irrefl _⟩
  have hZeroSum : (∑ i ∈ u, f i) = t * displacedSpectralEnergy lam r 0 := by
    rw [hZero, displacedSpectralEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h : lam i = 0 := (Finset.mem_filter.mp hi).2
    simp [f, h]
  have hPositive : (∑ i ∈ s, f i) = ∑ x ∈ positiveDisplacedSpectrum lam,
      (-(displacedSpectralMultiplicity lam x : ℝ) * Real.log (1 - t * x) +
        t * displacedSpectralEnergy lam r x / (1 - t * x)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image lam) (fun i hi => Finset.mem_image_of_mem lam hi) f]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjPos := (Finset.mem_filter.mp hj).2
    have hFiber : s.filter (fun i => lam i = lam j) = Finset.univ.filter (fun i => lam i = lam j) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h ▸ hjPos, h⟩⟩
    rw [hFiber]
    have hSum : (∑ i ∈ Finset.univ.filter (fun i => lam i = lam j), f i) =
        ∑ i ∈ Finset.univ.filter (fun i => lam i = lam j),
          (-Real.log (1 - t * lam j) + t * r i / (1 - t * lam j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [f, (Finset.mem_filter.mp hi).2]
    rw [hSum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold displacedSpectralMultiplicity displacedSpectralEnergy
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, mul_neg, neg_mul]
  calc
    _ = (∑ i ∈ s, f i) + ∑ i ∈ u, f i :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < lam i) f).symm
    _ = _ := by rw [hPositive, hZeroSum, add_comm]

variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The full actual exposure transform depends only on the distinct positive
eigenvalues, their multiplicities, and the displacement energy of each block. -/
theorem displaced_exposure_mgf_grouped (b : HilbertBasis ι ℂ H) {A : Ω → H}
    (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (t : ℝ) (ht : ∀ i, t * lam i < 1) :
    let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
    mgf (fun ω => ‖m + A ω‖ ^ 2) μ t =
      Real.exp (t * displacedSpectralEnergy lam r 0 +
        ∑ x ∈ positiveDisplacedSpectrum lam,
          (-(displacedSpectralMultiplicity lam x : ℝ) * Real.log (1 - t * x) +
            t * displacedSpectralEnergy lam r x / (1 - t * x))) := by
  let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
  have hn := (covariance_eigen_trace b hA.memLp lam he).1
  have hPos : 0 < ∏ i, (1 - t * lam i) := Finset.prod_pos fun i _ => sub_pos.mpr (ht i)
  change mgf (fun ω => ‖m + A ω‖ ^ 2) μ t = _
  rw [displaced_gaussian_exposure_transform_spectral b hA lam he m t ht,
    ← group_displaced_log_factors lam r hn t, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Real.log_prod (fun i _ => (sub_pos.mpr (ht i)).ne'), Real.exp_add, Real.exp_neg, Real.exp_log hPos]

/-- Math Workspace anchor: h-3e79bccec88d3aad.
Theorem 16.1. The whole exposure probability law is equivalent to the positive
spectral blocks and the coherent energy in the zero block, across dimensions. -/
theorem displaced_exposure_distribution_identifiability_source
    {Ω' G κ : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [Fintype κ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ G) {A : Ω → H} {A' : Ω' → G}
    (hA : ProperHilbertGaussian μ A) (hA' : ProperHilbertGaussian ν A') (lam : ι → ℝ) (lam' : κ → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (he' : ∀ i, covariance ν A' (b' i) = (lam' i : ℂ) • b' i) (m : H) (m' : G) :
    let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
    let r' := fun i => ‖inner ℂ (b' i) m'‖ ^ 2
    μ.map (fun ω => ‖m + A ω‖ ^ 2) = ν.map (fun ω => ‖m' + A' ω‖ ^ 2) ↔
      positiveDisplacedSpectrum lam = positiveDisplacedSpectrum lam' ∧
      displacedSpectralEnergy lam r 0 = displacedSpectralEnergy lam' r' 0 ∧
      ∀ x ∈ positiveDisplacedSpectrum lam, displacedSpectralMultiplicity lam x = displacedSpectralMultiplicity lam' x ∧
        displacedSpectralEnergy lam r x = displacedSpectralEnergy lam' r' x := by
  let Q := fun ω => ‖m + A ω‖ ^ 2
  let Q' := fun ω => ‖m' + A' ω‖ ^ 2
  let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
  let r' := fun i => ‖inner ℂ (b' i) m'‖ ^ 2
  let S := positiveDisplacedSpectrum lam
  let T := positiveDisplacedSpectrum lam'
  let a := fun x => (displacedSpectralMultiplicity lam x : ℝ) * x
  let a' := fun x => (displacedSpectralMultiplicity lam' x : ℝ) * x
  have hQ : AEMeasurable Q μ := displaced_exposure_aeMeasurable hA m
  have hQ' : AEMeasurable Q' ν := displaced_exposure_aeMeasurable hA' m'
  constructor
  · intro hLaw
    have hMGF : mgf Q μ = mgf Q' ν := by
      funext t
      unfold mgf
      rw [← integral_map hQ (by fun_prop : StronglyMeasurable (fun q : ℝ => Real.exp (t * q))).aestronglyMeasurable,
        ← integral_map hQ' (by fun_prop : StronglyMeasurable (fun q : ℝ => Real.exp (t * q))).aestronglyMeasurable, hLaw]
    have hCGF : cgf Q μ = cgf Q' ν := by unfold cgf; rw [hMGF]
    have hSlope : deriv (cgf Q μ) =ᶠ[𝓝 0] displacedRationalSlope S a (displacedSpectralEnergy lam r)
        (displacedSpectralEnergy lam r 0) := displaced_exposure_log_derivative_source b hA lam he m
    have hSlope' : deriv (cgf Q' ν) =ᶠ[𝓝 0] displacedRationalSlope T a' (displacedSpectralEnergy lam' r')
        (displacedSpectralEnergy lam' r' 0) := displaced_exposure_log_derivative_source b' hA' lam' he' m'
    rw [hCGF] at hSlope
    obtain ⟨hSet, hZero, hBlocks⟩ := displaced_rational_pole_models_identify S T
      (fun _ hx => (positive_displaced_spectrum_value lam hx).1)
      (fun _ hx => (positive_displaced_spectrum_value lam' hx).1)
      a (displacedSpectralEnergy lam r) a' (displacedSpectralEnergy lam' r') _ _
      (fun x hx => mul_pos (by exact_mod_cast (positive_displaced_spectrum_value lam hx).2)
        (positive_displaced_spectrum_value lam hx).1)
      (fun x hx => mul_pos (by exact_mod_cast (positive_displaced_spectrum_value lam' hx).2)
        (positive_displaced_spectrum_value lam' hx).1)
      (hSlope.symm.trans hSlope')
    refine ⟨hSet, hZero, fun x hx => ⟨?_, (hBlocks x hx).2⟩⟩
    have h := mul_right_cancel₀ (positive_displaced_spectrum_value lam hx).1.ne' (hBlocks x hx).1
    exact_mod_cast h
  · rintro ⟨hSet, hZero, hBlocks⟩
    apply nonneg_exposure_laplace_determines Q Q' hQ hQ' (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => sq_nonneg _)
    intro t ht
    have hn := (covariance_eigen_trace b hA.memLp lam he).1
    have hn' := (covariance_eigen_trace b' hA'.memLp lam' he').1
    have hSafe (i : ι) : -t * lam i < 1 :=
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hn i)).trans_lt zero_lt_one
    have hSafe' (i : κ) : -t * lam' i < 1 :=
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hn' i)).trans_lt zero_lt_one
    rw [displaced_exposure_mgf_grouped b hA lam he m (-t) hSafe,
      displaced_exposure_mgf_grouped b' hA' lam' he' m' (-t) hSafe', hZero, ← hSet]
    congr 2
    apply Finset.sum_congr rfl
    intro x hx
    rw [(hBlocks x hx).1, (hBlocks x hx).2]

end MathLibrary.OpticalCoherence
