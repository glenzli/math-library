import MathLibrary.OpticalCoherence.GaussianDegeneratePair
import MathLibrary.OpticalCoherence.GaussianIntensityMoments
import MathLibrary.OpticalCoherence.GaussianPhaseAmbiguity
import MathLibrary.OpticalCoherence.RankOneMomentExercises
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ComplexConjugate Matrix ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Math Workspace anchor: h-56391d0deb02579d.
Math Workspace anchor: h-7d18b24e5d261c4c.
The independent case of exercise 8.1. The joint intensity integral factors
directly, so the normalization gives one. -/
theorem independentOpticalTriple_intensity [IsProbabilityMeasure μ]
    (E : Fin 3 → Ω → ℂ) (hIndep : iIndepFun E μ)
    (hLp : ∀ i, MemLp (E i) 2 μ) (hm : ∀ i, (∫ p, E i p ∂μ) = 0)
    (hI : ∀ i, 0 < intensity μ (E i)) :
    let Γ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => normalizedOpticalCoherence μ (E i) (E j)
    let d (i : Fin 3) := intensity μ (E i)
    let I (i : Fin 3) (p : Ω) := ‖E i p‖ ^ 2
    (∀ i j, i ≠ j → Γ i j = 0) ∧ triangleLoopProduct Γ = 0 ∧
      (∫ p, I 0 p * I 1 p * I 2 p ∂μ) / (d 0 * d 1 * d 2) = 1 := by
  let Γ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => normalizedOpticalCoherence μ (E i) (E j)
  let I (i : Fin 3) (p : Ω) := ‖E i p‖ ^ 2
  let d (i : Fin 3) := intensity μ (E i)
  have hΓ (i j : Fin 3) (hij : i ≠ j) : Γ i j = 0 := by
    have hi := (hIndep.indepFun hij).comp Complex.continuous_conj.measurable measurable_id
    have hMeas : AEStronglyMeasurable (fun p => conj (E i p)) μ :=
      (Complex.continuous_conj.measurable.comp_aemeasurable (hLp i).aemeasurable).aestronglyMeasurable
    have hCross : cross μ (E i) (E j) = 0 := by
      calc
        _ = (∫ p, conj (E i p) ∂μ) * (∫ p, E j p ∂μ) :=
          hi.integral_fun_mul_eq_mul_integral hMeas (hLp j).aestronglyMeasurable
        _ = _ := by rw [hm j, mul_zero]
    exact (show normalizedOpticalCoherence μ (E i) (E j) = 0 by simp [normalizedOpticalCoherence, hCross])
  have hB : triangleLoopProduct Γ = 0 := by
    rw [triangleLoopProduct, hΓ 0 1 (by decide), zero_mul, zero_mul]
  have hMeas : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  have hII : iIndepFun I μ := hIndep.comp (fun _ z => ‖z‖ ^ 2) (fun _ => hMeas)
  have hProd := hII.integral_fun_prod_eq_prod_integral
    (fun i => (hMeas.comp_aemeasurable (hLp i).aemeasurable).aestronglyMeasurable)
  have hFact : (∫ p, I 0 p * I 1 p * I 2 p ∂μ) = d 0 * d 1 * d 2 := by
    simpa only [Fin.prod_univ_three] using hProd
  refine ⟨hΓ, hB, ?_⟩
  change (∫ p, I 0 p * I 1 p * I 2 p ∂μ) / (d 0 * d 1 * d 2) = 1
  have hD : 0 < d 0 * d 1 * d 2 := mul_pos (mul_pos (hI 0) (hI 1)) (hI 2)
  rw [hFact, div_self hD.ne']

/-- The third raw moment of the rate-one exponential distribution. -/
theorem unitExponential_third_moment : (∫ x : ℝ, x ^ 3 ∂expMeasure 1) = 6 := by
  have hPDF : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hFin : ∀ᵐ x ∂(volume : Measure ℝ), exponentialPDF 1 x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change (∫ x : ℝ, x ^ 3 ∂(volume.withDensity (exponentialPDF 1))) = 6
  rw [integral_withDensity_eq_integral_toReal_smul hPDF hFin]
  have hInt (x : ℝ) : (exponentialPDF 1 x).toReal • x ^ 3 =
      (Set.Ici (0 : ℝ)).indicator (fun t => Real.exp (-t) * t ^ 3) x := by
    by_cases hx : 0 ≤ x
    · have hmem : x ∈ Set.Ici (0 : ℝ) := hx
      rw [Set.indicator_of_mem hmem, exponentialPDF_of_nonneg hx, one_mul, one_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
    · have hmem : x ∉ Set.Ici (0 : ℝ) := hx
      rw [Set.indicator_of_notMem hmem, exponentialPDF_of_neg (lt_of_not_ge hx)]
      simp
  simp_rw [hInt]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  calc
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((4 : ℝ) - 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change Real.exp (-t) * t ^ (3 : ℕ) = Real.exp (-t) * t ^ ((4 : ℝ) - 1)
        rw [show ((4 : ℝ) - 1) = ((3 : ℕ) : ℝ) by norm_num]
        exact congrArg (Real.exp (-t) * ·) (Real.rpow_natCast t 3).symm
    _ = Real.Gamma 4 := (Real.Gamma_eq_integral (by norm_num)).symm
    _ = 6 := by
      rw [← show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]

/-- A unit-intensity standard proper scalar has rate-one exponential energy. -/
theorem unitProperOpticalScalar_exponential [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : ProperHilbertGaussian μ Z) (hI : intensity μ Z = 1) :
    Measure.map (fun p => ‖Z p‖ ^ 2) μ = expMeasure 1 := by
  have hinner (p : Ω) : inner ℂ (1 : ℂ) (Z p) = Z p := by simp [RCLike.inner_apply]
  have hK : (∫ p, inner ℂ (1 : ℂ) (Z p) * conj (inner ℂ (1 : ℂ) (Z p)) ∂μ) = (↑(1 : ℝ) : ℂ) := by
    simp only [hinner]
    calc
      _ = cross μ Z Z := integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
      _ = _ := by rw [cross_self, hI]
  have hEnergy : fieldModeEnergy Z (1 : ℂ) = fun p => ‖Z p‖ ^ 2 := by
    funext p
    rw [fieldModeEnergy, hinner]
  simpa only [hEnergy, div_one] using
    proper_field_scalar_energy_law Z hZ (1 : ℂ) 1 hK (by norm_num)

/-- Math Workspace anchor: h-56391d0deb02579d.
Math Workspace anchor: h-7d18b24e5d261c4c.
The fully coherent case of exercise 8.1 for arbitrary nonzero channel gains.
The normalized intensities equal the same exponential variable pointwise and
the normalized third moment is obtained from that law. -/
theorem rankOneOpticalTriple_intensity [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : ProperHilbertGaussian μ Z) (hI : intensity μ Z = 1)
    (a : Fin 3 → ℂ) (ha : ∀ i, a i ≠ 0) :
    let E (i : Fin 3) (p : Ω) := a i * Z p
    let I (i : Fin 3) (p : Ω) := ‖E i p‖ ^ 2
    let d (i : Fin 3) := intensity μ (E i)
    let Γ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => normalizedOpticalCoherence μ (E i) (E j)
    (∀ i j, Γ i j = conj (a i) * a j / ((‖a i‖ * ‖a j‖ : ℝ) : ℂ) ∧ ‖Γ i j‖ = 1) ∧
      triangleLoopProduct Γ = 1 ∧
      (∀ i p, I i p / d i = ‖Z p‖ ^ 2) ∧
      Measure.map (fun p => ‖Z p‖ ^ 2) μ = expMeasure 1 ∧
      (∫ p, I 0 p * I 1 p * I 2 p ∂μ) / (d 0 * d 1 * d 2) = 6 := by
  let E (i : Fin 3) (p : Ω) := a i * Z p
  let I (i : Fin 3) (p : Ω) := ‖E i p‖ ^ 2
  let d (i : Fin 3) := intensity μ (E i)
  let Γ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => normalizedOpticalCoherence μ (E i) (E j)
  have hNorm (i : Fin 3) : 0 < ‖a i‖ := norm_pos_iff.mpr (ha i)
  have hd (i : Fin 3) : d i = ‖a i‖ ^ 2 := by
    simp only [d, intensity, E, norm_mul, mul_pow, integral_const_mul]
    change ‖a i‖ ^ 2 * intensity μ Z = _
    rw [hI, mul_one]
  have hdPos (i : Fin 3) : 0 < d i := by rw [hd]; exact pow_pos (hNorm i) 2
  have hΓ (i j : Fin 3) : Γ i j = conj (a i) * a j / ((‖a i‖ * ‖a j‖ : ℝ) : ℂ) := by
    change cross μ (E i) (E j) / (Real.sqrt (d i * d j) : ℂ) = _
    rw [show cross μ (E i) (E j) = conj (a i) * a j * (intensity μ Z : ℂ) from cross_scaled_scalar_field Z _ _,
      hI, Complex.ofReal_one, mul_one, hd, hd, ← mul_pow, Real.sqrt_sq (mul_nonneg (hNorm i).le (hNorm j).le)]
  let u (i : Fin 3) := a i / (‖a i‖ : ℂ)
  have hu (i : Fin 3) : ‖u i‖ = 1 := by
    simp [u, (hNorm i).ne']
  have huΓ (i j : Fin 3) : Γ i j = conj (u i) * u j := by
    simp only [u, hΓ, map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.ofReal_mul]
  have hΓNorm (i j : Fin 3) : ‖Γ i j‖ = 1 := by
    rw [huΓ, norm_mul, Complex.norm_conj, hu, hu, mul_one]
  have hunit (i : Fin 3) : conj (u i) * u i = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have hB : triangleLoopProduct Γ = 1 := by
    unfold triangleLoopProduct
    rw [huΓ, huΓ, huΓ]
    calc
      _ = (conj (u 0) * u 0) * (conj (u 1) * u 1) * (conj (u 2) * u 2) := by ring
      _ = _ := by simp only [hunit, mul_one]
  have hIeq (i : Fin 3) (p : Ω) : I i p = d i * ‖Z p‖ ^ 2 := by
    simp only [I, E, norm_mul, mul_pow, hd]
  have hPerSample (i : Fin 3) (p : Ω) : I i p / d i = ‖Z p‖ ^ 2 := by
    rw [hIeq]
    field_simp [(hdPos i).ne']
  have hLaw := unitProperOpticalScalar_exponential Z hZ hI
  have hMeas : AEMeasurable (fun p => ‖Z p‖ ^ 2) μ := hZ.memLp.aemeasurable.norm.pow_const 2
  have hPow : Measurable (fun x : ℝ => x ^ 3) := by fun_prop
  have hMom : (∫ p, (‖Z p‖ ^ 2) ^ 3 ∂μ) = 6 := by
    rw [← integral_map hMeas hPow.aestronglyMeasurable, hLaw, unitExponential_third_moment]
  refine ⟨fun i j => ⟨hΓ i j, hΓNorm i j⟩, hB, hPerSample, hLaw, ?_⟩
  let D := d 0 * d 1 * d 2
  have hRaw : (fun p => I 0 p * I 1 p * I 2 p) = fun p => D * (‖Z p‖ ^ 2) ^ 3 := by
    funext p
    rw [hIeq, hIeq, hIeq]
    dsimp only [D]
    ring
  change (∫ p, I 0 p * I 1 p * I 2 p ∂μ) / D = 6
  have hD : 0 < D := mul_pos (mul_pos (hdPos 0) (hdPos 1)) (hdPos 2)
  rw [hRaw, integral_const_mul, hMom]
  field_simp [hD.ne']

end MathLibrary.OpticalCoherence
