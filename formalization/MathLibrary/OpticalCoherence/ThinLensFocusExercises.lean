import MathLibrary.OpticalCoherence.ThinLensWaist

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-370bb5531165ea72.
Math Workspace anchor: h-d8c7cf83a806214b.
Exercise 12.2, including the threshold and the exact coincidence at unit lens strength. -/
theorem thinLensPositiveWaist_exercise :
    (∀ c : ℝ,
      (∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 ≤ t →
        thinLensPositionVariance 2 1 1 c τ ≤ thinLensPositionVariance 2 1 1 c t) ↔ 1 / 2 < c) ∧
    (∀ τ : ℝ, 0 < τ → thinLensPositionVariance 2 1 1 (1 / 2) 0 <
      thinLensPositionVariance 2 1 1 (1 / 2) τ) ∧
    let Bₗ : ℝ := 1 - 1 * 2
    let Cₗ : ℝ := 1 - 2 * 1 * 1 + 1 ^ 2 * 2
    Bₗ = -1 ∧ Cₗ = 1 ∧ -Bₗ / Cₗ = 1 ∧ 1 / (1 : ℝ) = 1 ∧ (1 : ℝ) = 1 * 1 ∧
    ∀ τ : ℝ, 0 ≤ τ → τ ≠ 1 → thinLensPositionVariance 2 1 1 1 1 < thinLensPositionVariance 2 1 1 1 τ := by
  have hD : 0 < gaussianCovarianceDelta 2 1 1 := by norm_num [gaussianCovarianceDelta]
  have hWaist (c : ℝ) := thinLensWaist_source 2 1 1 c (by norm_num) hD
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro c
    obtain ⟨_, _, hNegative, hNonneg, _, _⟩ := hWaist c
    constructor
    · rintro ⟨τ, hτ, hMin⟩
      by_contra! h
      have hB : 0 ≤ 1 - c * 2 := by linarith
      exact (not_lt_of_ge (hMin 0 le_rfl)) ((hNonneg hB).2 τ hτ)
    · intro hc
      have hB : 1 - c * 2 < 0 := by linarith
      obtain ⟨hτ, _, hlt⟩ := hNegative hB
      refine ⟨_, hτ, ?_⟩
      intro t ht
      by_cases h : t = -(1 - c * 2) / (1 - 2 * c * 1 + c ^ 2 * 2)
      · rw [h]
      · exact (hlt t ht h).le
  · obtain ⟨_, _, _, hNonneg, _, _⟩ := hWaist (1 / 2)
    exact (hNonneg (by norm_num)).2
  · obtain ⟨_, _, hNegative, _, _, _⟩ := hWaist 1
    have h := (hNegative (by norm_num)).2.2
    norm_num at h
    exact h

/-- The focal-plane kernel after the actual thin-lens phase and free Fourier multiplier. -/
def gaussianThinLensFocalKernel (s β I₀ c : ℝ) (r : NNReal) (x y : ℝ) : ℂ :=
  let βₗ := β - c
  let A := s ^ 2
  let B := βₗ * A
  let C := βₗ ^ 2 * A + gaussianPhaseAlpha s r
  paraxialAngularKernel (gaussianMixedAngularSpectrum A B C (gaussianCoherenceTrace s I₀)) (1 / c) x y

/-- The actual field covariance after both optical operations. -/
def gaussianThinLensFocalCovariance (s β I₀ c : ℝ) (r : NNReal) : RealLineL2 →L[ℂ] RealLineL2 :=
  let F := phaseMultiply (fun x : ℝ => -c * x ^ 2 / 2) (gaussianPhaseField s β I₀)
  let E := sectionField (volume : Measure ℝ) F
  covariance (gaussianReal 0 r) (fun t => quadraticFourierOperator (1 / c) (E t))

private theorem gaussianFocalPlane_unitAngle_intensity (s I₀ x : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 < I₀)
    (hα : gaussianPhaseAlpha s r = 1) :
    gaussianThinLensFocalKernel s 0 I₀ (1 / 2) r x x =
      (gaussianCoherenceTrace s I₀ / Real.sqrt (8 * Real.pi) : ℝ) * Complex.exp (-(x : ℂ) ^ 2 / 8) := by
  let β : ℝ := 0 - 1 / 2
  let A := s ^ 2
  let B := β * A
  let C := β ^ 2 * A + gaussianPhaseAlpha s r
  let Aτ := A + 2 * 2 * B + 2 ^ 2 * C
  let T := gaussianCoherenceTrace s I₀
  let G := gaussianMixedAngularSpectrum A B C T
  obtain ⟨_, _, _, _, _, _, _, hAng, hKernel, _⟩ := gaussianFreePropagation_widths_and_modes s β I₀ 2 r hs hI
  have h : paraxialAngularKernel G 2 x x = (T / Real.sqrt (2 * Real.pi * Aτ) : ℝ) *
      Complex.exp (-(x : ℂ) ^ 2 / (2 * (Aτ : ℂ))) := by
    simpa only [zero_div, add_zero, sub_zero, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hAng x 0).trans (hKernel x 0)
  have hAτ : Aτ = 4 := by
    dsimp only [Aτ, B, C, A, β]
    rw [hα]
    ring
  have hTau : 1 / (1 / 2 : ℝ) = 2 := by norm_num
  change paraxialAngularKernel G (1 / (1 / 2 : ℝ)) x x = _
  rw [hTau, h, hAτ, show 2 * Real.pi * 4 = 8 * Real.pi by ring]
  norm_num [T]

private theorem gaussianFocalPlane_unitAngle_law (s : ℝ) (r : NNReal) (hs : 0 < s)
    (hα : gaussianPhaseAlpha s r = 1) :
    gaussianPhasePairMeasure s 0 r = generalGaussianMeasure (s ^ 2) 0 1 := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := gaussianFreeShear_exact_law s 0 0 r hs
  have hId : (freePhaseSpaceShear 0 : ℝ × ℝ → ℝ × ℝ) = id := by
    funext z
    simp [freePhaseSpaceShear_apply]
  simpa [gaussianFreeShearMeasure, hId, hα] using h

private theorem gaussianThinLensFocal_modal (s I₀ c : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 < I₀) :
    let D : ℝ := 2 * Real.sqrt (1 / 4 + s ^ 2 * (r : ℝ))
    OpticalModeFractions (gaussianThinLensFocalCovariance s 0 I₀ c r) (gaussianCoherenceTrace s I₀) (2 / (1 + D)) D := by
  unfold gaussianThinLensFocalCovariance
  rw [(thinLensGaussianSchell_field_and_law s 0 I₀ c r).1]
  exact gaussianFreePropagation_modeFractions s (0 - c) I₀ (1 / c) r hs hI

/-- Math Workspace anchor: h-61f146f682c59413.
Math Workspace anchor: h-b0e1a42d8c29db87.
Exercise 12.4. Two actual input laws have the same focal-plane intensity at
every position, with different modal fractions. -/
theorem thinLensEqualFocalIntensity_exercise (T : ℝ) (hT : 0 < T) :
    let c : ℝ := 1 / 2
    let r₁ : NNReal := 3 / 4
    let r₂ : NNReal := 15 / 16
    let I₁ := gaussianInversePeak 1 T
    let I₂ := gaussianInversePeak 4 T
    let K₁ := gaussianThinLensFocalCovariance 1 0 I₁ c r₁
    let K₂ := gaussianThinLensFocalCovariance 2 0 I₂ c r₂
    gaussianPhasePairMeasure 1 0 r₁ = generalGaussianMeasure 1 0 1 ∧
    gaussianPhasePairMeasure 2 0 r₂ = generalGaussianMeasure 4 0 1 ∧
    gaussianCovarianceDelta 1 0 1 = 1 ∧ gaussianCovarianceDelta 4 0 1 = 4 ∧
    thinLensPositionVariance 1 0 1 c 2 = 4 ∧ thinLensPositionVariance 4 0 1 c 2 = 4 ∧
    (∀ x : ℝ, gaussianThinLensFocalKernel 1 0 I₁ c r₁ x x = gaussianThinLensFocalKernel 2 0 I₂ c r₂ x x) ∧
    OpticalModeFractions K₁ T (2 / 3) 2 ∧ OpticalModeFractions K₂ T (2 / 5) 4 := by
  let c : ℝ := 1 / 2
  let r₁ : NNReal := 3 / 4
  let r₂ : NNReal := 15 / 16
  let I₁ := gaussianInversePeak 1 T
  let I₂ := gaussianInversePeak 4 T
  have hI₁ : 0 < I₁ := by dsimp [I₁, gaussianInversePeak]; positivity
  have hI₂ : 0 < I₂ := by dsimp [I₂, gaussianInversePeak]; positivity
  have hα₁ : gaussianPhaseAlpha 1 r₁ = 1 := by norm_num [gaussianPhaseAlpha, r₁]
  have hα₂ : gaussianPhaseAlpha 2 r₂ = 1 := by norm_num [gaussianPhaseAlpha, r₂]
  have hT₁ : gaussianCoherenceTrace 1 I₁ = T := by
    simpa [gaussianInverseScale, I₁] using gaussian_inverse_trace_exact 1 T (by norm_num)
  have hT₂ : gaussianCoherenceTrace 2 I₂ = T := by
    have hs : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [gaussianInverseScale, hs, I₂] using gaussian_inverse_trace_exact 4 T (by norm_num)
  have hLaw₁ := gaussianFocalPlane_unitAngle_law 1 r₁ (by norm_num) hα₁
  have hLaw₂ := gaussianFocalPlane_unitAngle_law 2 r₂ (by norm_num) hα₂
  norm_num at hLaw₁ hLaw₂
  have hV (A : ℝ) (hA : 0 < A) : thinLensPositionVariance A 0 1 c 2 = 4 := by
    have hD : 0 < gaussianCovarianceDelta A 0 1 := by simpa [gaussianCovarianceDelta] using hA
    obtain ⟨_, _, _, _, hFocus, _⟩ := thinLensWaist_source A 0 1 c hA hD
    have h := (hFocus (by norm_num [c])).1
    norm_num [c] at h
    exact h
  have hModes₁ := gaussianThinLensFocal_modal 1 I₁ c r₁ (by norm_num) hI₁
  have hModes₂ := gaussianThinLensFocal_modal 2 I₂ c r₂ (by norm_num) hI₂
  norm_num [hT₁, r₁] at hModes₁
  norm_num [hT₂, r₂, Real.sqrt_eq_cases] at hModes₂
  refine ⟨hLaw₁, hLaw₂, by norm_num [gaussianCovarianceDelta], by norm_num [gaussianCovarianceDelta],
    hV 1 (by norm_num), hV 4 (by norm_num), ?_, hModes₁, hModes₂⟩
  intro x
  rw [gaussianFocalPlane_unitAngle_intensity 1 I₁ x r₁ (by norm_num) hI₁ hα₁,
    gaussianFocalPlane_unitAngle_intensity 2 I₂ x r₂ (by norm_num) hI₂ hα₂, hT₁, hT₂]

end MathLibrary.OpticalCoherence
