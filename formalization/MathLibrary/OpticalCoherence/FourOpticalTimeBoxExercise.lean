import MathLibrary.OpticalCoherence.IndependentOpticalTimeBoxes
import MathLibrary.OpticalCoherence.TwoFifthsOpticalClosure

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Instantaneous intensity inherits all finite moments of a Gaussian amplitude. -/
theorem gaussianOpticalIntensity_memLp {E : Ω → ℂ} (hE : HasGaussianLaw E μ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω => ‖E ω‖ ^ 2) p μ := by
  have h := (hE.memLp (ENNReal.mul_ne_top hp (by norm_num : (2 : ℝ≥0∞) ≠ ∞))).norm_rpow_div 2
  simpa only [ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Reassembling a raw third moment from its centered moment and covariances
for three actual variables normalized to have mean one. -/
theorem meanOneOpticalTriple_raw [IsProbabilityMeasure μ] (U : Fin 3 → Ω → ℝ)
    (hLp : ∀ i, MemLp (U i) 4 μ) (hMean : ∀ i, (∫ p, U i p ∂μ) = 1) :
    (∫ p, U 0 p * U 1 p * U 2 p ∂μ) =
      (∫ p, (U 0 p - 1) * (U 1 p - 1) * (U 2 p - 1) ∂μ) +
        cov[U 0, U 1; μ] + cov[U 1, U 2; μ] + cov[U 2, U 0; μ] + 1 := by
  let C (i : Fin 3) (p : Ω) := U i p - 1
  have hU₂ (i : Fin 3) : MemLp (U i) 2 μ := (hLp i).mono_exponent (by norm_num)
  have hU₁ (i : Fin 3) : Integrable (U i) μ := (hLp i).integrable (by norm_num)
  have hC₄ (i : Fin 3) : MemLp (C i) 4 μ := (hLp i).sub (memLp_const _)
  have hC₂ (i : Fin 3) : MemLp (C i) 2 μ := (hC₄ i).mono_exponent (by norm_num)
  letI : ENNReal.HolderTriple 4 4 2 := by
    constructor
    have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using congrArg (fun c : ℝ≥0 => (c : ℝ≥0∞)) h
  let F (p : Ω) := C 0 p * C 1 p * C 2 p
  let G (p : Ω) := U 1 p * U 2 p
  let H (p : Ω) := C 0 p * U 2 p
  let J (p : Ω) := C 0 p * C 1 p
  have hF : Integrable F μ := ((hC₄ 1).mul (hC₄ 0) (r := 2)).integrable_mul (hC₂ 2)
  have hG : Integrable G μ := (hU₂ 1).integrable_mul (hU₂ 2)
  have hH : Integrable H μ := (hC₂ 0).integrable_mul (hU₂ 2)
  have hJ : Integrable J μ := (hC₂ 0).integrable_mul (hC₂ 1)
  have hGel : (∫ p, G p ∂μ) = cov[U 1, U 2; μ] + 1 := by
    have h := covariance_eq_sub (hU₂ 1) (hU₂ 2)
    change _ = (∫ p, G p ∂μ) - (∫ p, U 1 p ∂μ) * (∫ p, U 2 p ∂μ) at h
    rw [hMean, hMean, one_mul] at h
    linarith
  have hHel : (∫ p, H p ∂μ) = cov[U 2, U 0; μ] := by
    have h := covariance_eq_sub (hU₂ 2) (hU₂ 0)
    change _ = (∫ p, U 2 p * U 0 p ∂μ) - (∫ p, U 2 p ∂μ) * (∫ p, U 0 p ∂μ) at h
    change (∫ p, (U 0 p - 1) * U 2 p ∂μ) = _
    simp_rw [sub_mul, one_mul, mul_comm (U 0 _) (U 2 _)]
    have hInt : Integrable (fun p => U 2 p * U 0 p) μ := (hU₂ 2).integrable_mul (hU₂ 0)
    rw [integral_sub hInt (hU₁ 2), h, hMean 2, hMean 0, one_mul]
  have hJel : (∫ p, J p ∂μ) = cov[U 0, U 1; μ] := by
    unfold ProbabilityTheory.covariance
    rw [hMean, hMean]
  calc
    _ = ∫ p, (F + G + H + J) p ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        simp only [Pi.add_apply, F, G, H, J, C]
        ring
    _ = _ := by
      rw [integral_add' ((hF.add hG).add hH) hJ, integral_add' (hF.add hG) hH,
        integral_add' hF hG, hGel, hHel, hJel]
      dsimp only [F, C]
      ring

/-- Math Workspace anchor: h-0bffcd92fc598e38.
Math Workspace anchor: h-6208e52e0a527011.
Four independent optical exposures at the parameters of exercise 8.2 give
the stated correlations of the actual averaged intensities. Their marginal
laws cannot come from a single centered Gaussian amplitude. -/
theorem fourOpticalTimeBox_exercise [IsProbabilityMeasure μ]
    (A : Fin 4 → Ω → EuclideanSpace ℂ (Fin 3))
    (hIndep : iIndepFun (fun q p => finiteIntensityVector (A q p)) μ)
    (hLaw : ∀ q, IdentDistrib (fun p => finiteIntensityVector (A q p))
      (fun p => finiteIntensityVector (A 0 p)) μ μ)
    (hA : HasGaussianLaw (A 0) μ) (hm : ∀ i, (∫ p, (A 0 p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A 0 p).ofLp i * (A 0 p).ofLp j ∂μ) = 0)
    (hI : ∀ i, 0 < intensity μ (fun p => (A 0 p).ofLp i))
    (h₁ : ‖normalizedOpticalTriangle μ (A 0) 0 1‖ = 2 / 5)
    (h₂ : ‖normalizedOpticalTriangle μ (A 0) 1 2‖ = 2 / 5)
    (h₃ : ‖normalizedOpticalTriangle μ (A 0) 2 0‖ = 2 / 5)
    (φ : ℝ) (hSign : φ = Real.pi / 3 ∨ φ = -(Real.pi / 3))
    (hφ : (triangleLoopProduct (normalizedOpticalTriangle μ (A 0))).arg = φ) :
    let X (q : Fin 4) (p : Ω) := finiteIntensityVector (A q p)
    let d (i : Fin 3) := intensity μ (fun p => (A 0 p).ofLp i)
    let I := opticalTimeBoxAverage X
    let U (i : Fin 3) (p : Ω) := I i p / d i
    (∀ i j, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) →
      cov[U i, U j; μ] = 1 / 25 ∧ (∫ p, U i p * U j p ∂μ) = 26 / 25) ∧
    (∫ p, (U 0 p - 1) * (U 1 p - 1) * (U 2 p - 1) ∂μ) = 1 / 250 ∧
    (∫ p, U 0 p * U 1 p * U 2 p ∂μ) = 281 / 250 ∧
    (∫ p, X 0 p 0 * X 0 p 1 * X 0 p 2 ∂μ) / (d 0 * d 1 * d 2) = 193 / 125 ∧
    2 * (1 / 5 : ℝ) ^ 3 * Real.cos φ = 1 / 125 ∧
    ∀ {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {Z : Ω' → ℂ},
      HasGaussianLaw Z ν → (∫ p, Z p ∂ν) = 0 → ∀ i,
        ¬ IdentDistrib (I i) (fun p => ‖Z p‖ ^ 2) μ ν := by
  let X (q : Fin 4) (p : Ω) := finiteIntensityVector (A q p)
  let d (i : Fin 3) := intensity μ (fun p => (A 0 p).ofLp i)
  let I := opticalTimeBoxAverage X
  let U (i : Fin 3) (p : Ω) := I i p / d i
  let Γ := normalizedOpticalTriangle μ (A 0)
  let B := triangleLoopProduct Γ
  let D := d 0 * d 1 * d 2
  have hd (i) : 0 < d i := hI i
  obtain ⟨hMean, hCov, hCenter⟩ := gaussianOpticalTimeBox_closure 0 A hIndep hLaw hA hm hp hI
  obtain ⟨_, _, hRawInst, hCenteredInst⟩ :=
    opticalTwoFifths_intensity_values (A 0) hA hm hp hI h₁ h₂ h₃ φ hSign hφ
  have hRe : 2 * B.re = 8 / 125 :=
    (gaussianTripleIntensity_closure (A 0) hA hm hp hI).2.symm.trans hCenteredInst
  have hCenterRaw : (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) / D = 1 / 250 := by
    change _ = 2 / (4 : ℝ) ^ 2 * B.re at hCenter
    exact hCenter.trans (by linarith)
  have hA4 (i : Fin 3) : MemLp (fun p => X 0 p i) 4 μ := by
    let L : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℂ) i
    exact gaussianOpticalIntensity_memLp (hA.map L) (by norm_num)
  have hX₄ (q : Fin 4) (i : Fin 3) : MemLp (fun p => X q p i) 4 μ :=
    (((hLaw q).comp (measurable_pi_apply i)).symm.memLp_snd (hA4 i))
  have hI₄ (i : Fin 3) : MemLp (I i) 4 μ :=
    (memLp_finset_sum Finset.univ (fun q _ => hX₄ q i)).const_mul (4 : ℝ)⁻¹
  have hUeq (i : Fin 3) : U i = fun p => (d i)⁻¹ * I i p := by
    funext p
    dsimp only [U]
    ring
  have hU₄ (i : Fin 3) : MemLp (U i) 4 μ := by
    rw [hUeq]
    exact (hI₄ i).const_mul _
  have hUmean (i : Fin 3) : (∫ p, U i p ∂μ) = 1 := by
    rw [hUeq, integral_const_mul, show (∫ p, I i p ∂μ) = d i from hMean i, inv_mul_cancel₀ (hd i).ne']
  have hUCov (i j : Fin 3) : cov[U i, U j; μ] = (4 : ℝ)⁻¹ * ‖Γ i j‖ ^ 2 := by
    rw [hUeq, hUeq, covariance_const_mul_left, covariance_const_mul_right]
    calc
      _ = cov[I i, I j; μ] / (d i * d j) := by ring
      _ = _ := hCov i j
  have hPair (i j : Fin 3) (hij : ‖Γ i j‖ = 2 / 5) :
      cov[U i, U j; μ] = 1 / 25 ∧ (∫ p, U i p * U j p ∂μ) = 26 / 25 := by
    have h : cov[U i, U j; μ] = 1 / 25 := by rw [hUCov, hij]; norm_num
    have hp' := covariance_eq_sub ((hU₄ i).mono_exponent (by norm_num)) ((hU₄ j).mono_exponent (by norm_num))
    change _ = (∫ p, U i p * U j p ∂μ) - (∫ p, U i p ∂μ) * (∫ p, U j p ∂μ) at hp'
    rw [h, hUmean, hUmean, one_mul] at hp'
    exact ⟨h, by linarith⟩
  have hUC : (∫ p, (U 0 p - 1) * (U 1 p - 1) * (U 2 p - 1) ∂μ) = 1 / 250 := by
    have hpoint : (fun p => (U 0 p - 1) * (U 1 p - 1) * (U 2 p - 1)) =
        fun p => D⁻¹ * ((I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2)) := by
      funext p
      dsimp only [U, D]
      field_simp [(hd 0).ne', (hd 1).ne', (hd 2).ne']
    rw [hpoint, integral_const_mul, mul_comm, ← div_eq_mul_inv, hCenterRaw]
  have hUraw : (∫ p, U 0 p * U 1 p * U 2 p ∂μ) = 281 / 250 := by
    rw [meanOneOpticalTriple_raw U hU₄ hUmean, hUC, (hPair 0 1 h₁).1, (hPair 1 2 h₂).1, (hPair 2 0 h₃).1]
    norm_num
  have hRefit : 2 * (1 / 5 : ℝ) ^ 3 * Real.cos φ = 1 / 125 := by
    rcases hSign with rfl | rfl <;> norm_num [Real.cos_pi_div_three]
  refine ⟨?_, hUC, hUraw, hRawInst, hRefit, ?_⟩
  · rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hPair 0 1 h₁
    · exact hPair 1 2 h₂
    · exact hPair 2 0 h₃
  · intro Ω' _ ν Z hZ hmZ i hEq
    have hDiag : Γ i i = 1 := by
      change normalizedOpticalCoherence μ (fun p => (A 0 p).ofLp i) (fun p => (A 0 p).ofLp i) = 1
      rw [normalizedOpticalCoherence, cross_self]
      change (d i : ℂ) / (Real.sqrt (d i * d i) : ℂ) = 1
      rw [← pow_two, Real.sqrt_sq (hd i).le, div_self (Complex.ofReal_ne_zero.mpr (hd i).ne')]
    have hVar := hCov i i
    change cov[I i, I i; μ] / (d i * d i) = (4 : ℝ)⁻¹ * ‖Γ i i‖ ^ 2 at hVar
    rw [covariance_self (hI₄ i).aemeasurable, hDiag, norm_one, one_pow, mul_one] at hVar
    have hActual : Var[I i; μ] = (4 : ℝ)⁻¹ * (d i * d i) :=
      (div_eq_iff (mul_pos (hd i) (hd i)).ne').mp hVar
    have hIdentity : intensity ν Z = d i := hEq.integral_eq.symm.trans (hMean i)
    have hZZ : HasGaussianLaw (fun p => (Z p, Z p)) ν :=
      hZ.map ((ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ))
    have hGaussian := centeredComplexGaussian_intensity_covariance hZZ hmZ hmZ
    rw [covariance_self ((gaussianInstantaneousIntensity_memLp hZ).aemeasurable), cross_self,
      hIdentity, Complex.norm_real, Real.norm_of_nonneg (hd i).le] at hGaussian
    rw [hEq.variance_eq, hGaussian] at hActual
    nlinarith [sq_pos_of_pos (hd i), sq_nonneg ‖opticalPseudoCorrelation ν Z Z‖]

end MathLibrary.OpticalCoherence
