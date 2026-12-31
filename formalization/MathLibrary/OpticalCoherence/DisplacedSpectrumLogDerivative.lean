import MathLibrary.OpticalCoherence.BackgroundPhotocountTransform

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped NNReal ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

section SpectralBlocks

variable {ι : Type*} [Fintype ι]

/-- The distinct positive covariance eigenvalues. -/
def positiveDisplacedSpectrum (lam : ι → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun i => 0 < lam i).image lam

/-- The number of modes in a covariance eigenspace. -/
def displacedSpectralMultiplicity (lam : ι → ℝ) (x : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => lam i = x).card

/-- Total coherent energy in a covariance eigenspace, including the zero block. -/
def displacedSpectralEnergy (lam r : ι → ℝ) (x : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => lam i = x), r i

private def displacedSpectralTerm (lam r t : ℝ) : ℝ := -Real.log (1 - t * lam) + t * r / (1 - t * lam)

private def displacedSpectralSlope (lam r t : ℝ) : ℝ := lam / (1 - t * lam) + r / (1 - t * lam) ^ 2

private theorem displacedSpectralTerm_hasDerivAt (lam r t : ℝ) (ht : 0 < 1 - t * lam) :
    HasDerivAt (displacedSpectralTerm lam r) (displacedSpectralSlope lam r t) t := by
  have hD : HasDerivAt (fun x => 1 - x * lam) (-lam) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const lam)
  have hLog := (hD.log ht.ne').neg
  have hFraction := ((hasDerivAt_id t).mul_const r).div hD ht.ne'
  convert hLog.add hFraction using 1
  unfold displacedSpectralSlope
  dsimp
  field_simp [ht.ne']
  ring

private theorem positive_spectral_denominators_near_zero (lam : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1 - t * lam i := by
  rw [eventually_all]
  intro i
  have hCont : Continuous (fun t : ℝ => 1 - t * lam i) := by fun_prop
  exact (isOpen_lt continuous_const hCont).eventually_mem (by norm_num : 0 ∈ {t : ℝ | 0 < 1 - t * lam i})

private theorem displaced_spectral_slope_sum (lam r : ι → ℝ) (hn : ∀ i, 0 ≤ lam i) (t : ℝ) :
    (∑ i, displacedSpectralSlope (lam i) (r i) t) = displacedSpectralEnergy lam r 0 +
      ∑ x ∈ positiveDisplacedSpectrum lam,
        ((displacedSpectralMultiplicity lam x : ℝ) * x / (1 - t * x) +
          displacedSpectralEnergy lam r x / (1 - t * x) ^ 2) := by
  classical
  let f (i : ι) := displacedSpectralSlope (lam i) (r i) t
  let s := Finset.univ.filter (fun i => 0 < lam i)
  let u := Finset.univ.filter (fun i => ¬0 < lam i)
  have hZero : u = Finset.univ.filter (fun i => lam i = 0) := by
    ext i
    simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => le_antisymm (le_of_not_gt h) (hn i), fun h => by rw [h]; exact lt_irrefl _⟩
  have hZeroSum : (∑ i ∈ u, f i) = displacedSpectralEnergy lam r 0 := by
    rw [hZero]
    apply Finset.sum_congr rfl
    intro i hi
    have h : lam i = 0 := (Finset.mem_filter.mp hi).2
    simp [f, displacedSpectralSlope, h]
  have hFiber (x : ℝ) (hx : x ∈ s.image lam) :
      (∑ i ∈ s.filter (fun i => lam i = x), f i) =
        (displacedSpectralMultiplicity lam x : ℝ) * x / (1 - t * x) +
          displacedSpectralEnergy lam r x / (1 - t * x) ^ 2 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjPos := (Finset.mem_filter.mp hj).2
    have hFilter : s.filter (fun i => lam i = lam j) = Finset.univ.filter (fun i => lam i = lam j) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h ▸ hjPos, h⟩⟩
    rw [hFilter]
    have hValues :
        (∑ i ∈ Finset.univ.filter (fun i => lam i = lam j), f i) =
          ∑ i ∈ Finset.univ.filter (fun i => lam i = lam j),
            (lam j / (1 - t * lam j) + r i / (1 - t * lam j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : lam i = lam j := (Finset.mem_filter.mp hi).2
      simp only [f, displacedSpectralSlope, h]
    rw [hValues, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold displacedSpectralMultiplicity displacedSpectralEnergy
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]
  have hPositive : (∑ i ∈ s, f i) = ∑ x ∈ positiveDisplacedSpectrum lam,
      ((displacedSpectralMultiplicity lam x : ℝ) * x / (1 - t * x) +
        displacedSpectralEnergy lam r x / (1 - t * x) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image lam) (fun i hi => Finset.mem_image_of_mem lam hi) f]
    exact Finset.sum_congr rfl hFiber
  calc
    (∑ i, displacedSpectralSlope (lam i) (r i) t) = (∑ i ∈ s, f i) + ∑ i ∈ u, f i :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < lam i) f).symm
    _ = _ := by rw [hPositive, hZeroSum, add_comm]

private theorem displaced_spectral_log_derivative (lam r : ι → ℝ) (hn : ∀ i, 0 ≤ lam i) :
    ∀ᶠ t : ℝ in 𝓝 0,
      deriv (fun s => ∑ i, displacedSpectralTerm (lam i) (r i) s) t = displacedSpectralEnergy lam r 0 +
        ∑ x ∈ positiveDisplacedSpectrum lam,
          ((displacedSpectralMultiplicity lam x : ℝ) * x / (1 - t * x) +
            displacedSpectralEnergy lam r x / (1 - t * x) ^ 2) := by
  filter_upwards [positive_spectral_denominators_near_zero lam] with t ht
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => displacedSpectralTerm_hasDerivAt (lam i) (r i) t (ht i)
  exact h.deriv.trans (displaced_spectral_slope_sum lam r hn t)

end SpectralBlocks

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem displaced_field_cgf_spectral_local {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) :
    cgf (fun ω => ‖m + A ω‖ ^ 2) μ =ᶠ[𝓝 0] fun t =>
      ∑ i, displacedSpectralTerm (lam i) (‖inner ℂ (b i) m‖ ^ 2) t := by
  filter_upwards [positive_spectral_denominators_near_zero lam] with t ht
  have hPos : 0 < ∏ i, (1 - t * lam i) := Finset.prod_pos fun i _ => ht i
  unfold cgf
  rw [displaced_gaussian_exposure_transform_spectral b hA lam he m t (fun i => sub_pos.mp (ht i)),
    Real.log_mul (inv_ne_zero hPos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    Real.log_prod (fun i _ => (ht i).ne')]
  simp only [displacedSpectralTerm, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Math Workspace anchor: h-41cbcfb6463d6687.
Equation (16.1): the actual exposure's log derivative grouped by positive
covariance eigenvalues, with the zero-block coherent energy as the constant. -/
theorem displaced_exposure_log_derivative_source {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) :
    let r (i : ι) := ‖inner ℂ (b i) m‖ ^ 2
    ∀ᶠ t : ℝ in 𝓝 0, deriv (cgf (fun ω => ‖m + A ω‖ ^ 2) μ) t = displacedSpectralEnergy lam r 0 +
      ∑ x ∈ positiveDisplacedSpectrum lam,
        ((displacedSpectralMultiplicity lam x : ℝ) * x / (1 - t * x) +
          displacedSpectralEnergy lam r x / (1 - t * x) ^ 2) := by
  exact (displaced_field_cgf_spectral_local b hA lam he m).deriv.trans
    (displaced_spectral_log_derivative lam _ (covariance_eigen_trace b hA.memLp lam he).1)

/-- Scaling by a positive efficiency preserves the size of each spectral block
and scales all the displacement energy in that block by the efficiency. -/
theorem displaced_scaled_spectral_block {ι : Type*} [Fintype ι] (lam r : ι → ℝ)
    {η : ℝ} (hη : 0 < η) (x : ℝ) :
    displacedSpectralMultiplicity (fun i => η * lam i) (η * x) = displacedSpectralMultiplicity lam x ∧
    displacedSpectralEnergy (fun i => η * lam i) (fun i => η * r i) (η * x) = η * displacedSpectralEnergy lam r x := by
  classical
  have hFilter : Finset.univ.filter (fun i => η * lam i = η * x) = Finset.univ.filter (fun i => lam i = x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨mul_left_cancel₀ hη.ne', fun h => congrArg (fun a => η * a) h⟩
  unfold displacedSpectralMultiplicity displacedSpectralEnergy
  rw [hFilter, Finset.mul_sum]
  exact ⟨rfl, rfl⟩

/-- Math Workspace anchor: h-3d7e57b3a33185e2.
Equation (16.3) for the actual count law. The blocks are indexed by their
positive effective eigenvalues and the zero block joins the fixed dark rate. -/
theorem displaced_count_log_derivative_source {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (η dark : NNReal) (hη : 0 < η) :
    let Q := fun ω => ‖m + A ω‖ ^ 2
    let ρ := backgroundPhotocountLaw Q (displaced_exposure_aeMeasurable hA m) η dark
    let r (i : ι) := ‖inner ℂ (b i) m‖ ^ 2
    let eff (i : ι) := (η : ℝ) * lam i
    let R (i : ι) := (η : ℝ) * r i
    ∀ᶠ s : ℝ in 𝓝 0, deriv (photocountFactorialCGF ρ) s =
      ((dark : ℝ) + (η : ℝ) * displacedSpectralEnergy lam r 0) +
        ∑ x ∈ positiveDisplacedSpectrum eff,
          ((displacedSpectralMultiplicity eff x : ℝ) * x / (1 - s * x) +
            displacedSpectralEnergy eff R x / (1 - s * x) ^ 2) := by
  let Q := fun ω => ‖m + A ω‖ ^ 2
  let ρ := backgroundPhotocountLaw Q (displaced_exposure_aeMeasurable hA m) η dark
  let r (i : ι) := ‖inner ℂ (b i) m‖ ^ 2
  let eff (i : ι) := (η : ℝ) * lam i
  let R (i : ι) := (η : ℝ) * r i
  let S := fun s => ∑ i, displacedSpectralTerm (eff i) (R i) s
  have hScale : Tendsto (fun s : ℝ => (η : ℝ) * s) (𝓝 0) (𝓝 0) := by
    have hCont : Continuous (fun s : ℝ => (η : ℝ) * s) := by fun_prop
    simpa only [mul_zero] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  have hLocal : photocountFactorialCGF ρ =ᶠ[𝓝 0] fun s => (dark : ℝ) * s + S s := by
    filter_upwards [displaced_backgroundPhotocount_factorialMGF_source b hA lam he m η dark,
      hScale.eventually (displaced_field_cgf_spectral_local b hA lam he m)] with s hgen hcgf
    unfold photocountFactorialCGF
    rw [hgen.2.2, Real.log_mul (Real.exp_pos _).ne' (mgf_pos hgen.1).ne', Real.log_exp]
    change ((dark : ℝ) * s + cgf Q μ ((η : ℝ) * s)) = (dark : ℝ) * s + S s
    rw [hcgf]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hDen : (η : ℝ) * s * lam i = s * eff i := by unfold eff; ring
    have hNum : (η : ℝ) * s * ‖inner ℂ (b i) m‖ ^ 2 = s * R i := by unfold R r; ring
    simp only [displacedSpectralTerm, hDen, hNum]
  have heff (i : ι) : 0 ≤ eff i := mul_nonneg η.coe_nonneg ((covariance_eigen_trace b hA.memLp lam he).1 i)
  have hZero : displacedSpectralEnergy eff R 0 = (η : ℝ) * displacedSpectralEnergy lam r 0 := by
    simpa only [eff, R, mul_zero] using (displaced_scaled_spectral_block lam r (show 0 < (η : ℝ) from hη) 0).2
  filter_upwards [hLocal.deriv, displaced_spectral_log_derivative eff R heff,
    positive_spectral_denominators_near_zero eff] with s hloc hs hden
  have hDark : HasDerivAt (fun s : ℝ => (dark : ℝ) * s) (dark : ℝ) s := by
    simpa using (hasDerivAt_id s).const_mul (dark : ℝ)
  have hS : DifferentiableAt ℝ S s := (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => displacedSpectralTerm_hasDerivAt (eff i) (R i) s (hden i)).differentiableAt
  change deriv (photocountFactorialCGF ρ) s = _
  rw [hloc, deriv_fun_add hDark.differentiableAt hS, hDark.deriv]
  change (dark : ℝ) + deriv (fun t => ∑ i, displacedSpectralTerm (eff i) (R i) t) s = _
  rw [hs, hZero, ← add_assoc]

end MathLibrary.OpticalCoherence
