import MathLibrary.OpticalCoherence.GaussianPropagationModes

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The recovered position–angular-frequency covariance in (12.3). -/
def threePlaneCrossMoment (d A₀ A₁ A₂ : ℝ) : ℝ :=
  (4 * A₁ - A₂ - 3 * A₀) / (4 * d)

/-- The recovered angular-frequency variance in (12.3). -/
def threePlaneAngularVariance (d A₀ A₁ A₂ : ℝ) : ℝ :=
  (A₂ - 2 * A₁ + A₀) / (2 * d ^ 2)

/-- The actual centered position variance at the specified free-propagation plane. -/
def gaussianPlanePositionVariance (s β : ℝ) (r : NNReal) (τ : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, z.1 ^ 2 ∂gaussianFreeShearMeasure s β τ r

/-- The optical model has the specified energy and the three measured variances. -/
def GaussianSchellPlaneReadings (T d A₀ A₁ A₂ s β : ℝ) (r : NNReal) (I₀ : ℝ) : Prop :=
  let F := gaussianPhaseField s β I₀
  let E := sectionField (volume : Measure ℝ) F
  0 < s ∧ 0 < I₀ ∧ meanEnergy (gaussianReal 0 r) E = T ∧
    gaussianPlanePositionVariance s β r 0 = A₀ ∧
    gaussianPlanePositionVariance s β r d = A₁ ∧
    gaussianPlanePositionVariance s β r (2 * d) = A₂

private theorem gaussianPlanePositionVariance_exact (s β : ℝ) (r : NNReal) (τ : ℝ) (hs : 0 < s) :
    gaussianPlanePositionVariance s β r τ =
      s ^ 2 + 2 * τ * (β * s ^ 2) + τ ^ 2 * (β ^ 2 * s ^ 2 + gaussianPhaseAlpha s r) :=
  (gaussianFreeShear_exact_law s β τ r hs).2.2.2.2.1

private theorem threePlane_solve (d A B C : ℝ) (hd : 0 < d) :
    let A₁ := A + 2 * d * B + d ^ 2 * C
    let A₂ := A + 2 * (2 * d) * B + (2 * d) ^ 2 * C
    threePlaneCrossMoment d A A₁ A₂ = B ∧ threePlaneAngularVariance d A A₁ A₂ = C := by
  dsimp only [threePlaneCrossMoment, threePlaneAngularVariance]
  constructor <;> field_simp [hd.ne'] <;> ring

private theorem threePlane_interpolate (d A₀ A₁ A₂ : ℝ) (hd : 0 < d) :
    let B := threePlaneCrossMoment d A₀ A₁ A₂
    let C := threePlaneAngularVariance d A₀ A₁ A₂
    A₀ + 2 * d * B + d ^ 2 * C = A₁ ∧ A₀ + 2 * (2 * d) * B + (2 * d) ^ 2 * C = A₂ := by
  dsimp only [threePlaneCrossMoment, threePlaneAngularVariance]
  constructor <;> field_simp [hd.ne'] <;> ring

/-- Three free-propagation measurements recover the centered covariance of
any finite law with square-integrable coordinates. -/
theorem threePlaneMoments_exact (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (d : ℝ) (hd : 0 < d)
    (hU : MemLp (fun z : ℝ × ℝ => z.1) 2 μ) (hP : MemLp (fun z : ℝ × ℝ => z.2) 2 μ)
    (hu : (∫ z : ℝ × ℝ, z.1 ∂μ) = 0) (hp : (∫ z : ℝ × ℝ, z.2 ∂μ) = 0) :
    let V (τ : ℝ) := ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ.map (freePhaseSpaceShear τ)
    V 0 = (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ) ∧
    threePlaneCrossMoment d (V 0) (V d) (V (2 * d)) = (∫ z : ℝ × ℝ, z.1 * z.2 ∂μ) ∧
    threePlaneAngularVariance d (V 0) (V d) (V (2 * d)) = (∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ) := by
  let V (τ : ℝ) := ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ.map (freePhaseSpaceShear τ)
  let A := ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ
  let B := ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ
  let C := ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ
  have hV (τ : ℝ) : V τ = A + 2 * τ * B + τ ^ 2 * C :=
    (freePhaseSpaceShear_centered_moments μ τ hU hP hu hp).2.2.1
  have h₀ : V 0 = A := (hV 0).trans (by ring)
  refine ⟨h₀, ?_⟩
  change threePlaneCrossMoment d (V 0) (V d) (V (2 * d)) = B ∧
    threePlaneAngularVariance d (V 0) (V d) (V (2 * d)) = C
  rw [h₀, hV d, hV (2 * d)]
  exact threePlane_solve d A B C hd

/-- Math Workspace anchor: h-75a4320c9efb76c1.
Proposition 12.2. Exact three-plane measurements determine the covariance.
The physical condition is necessary and sufficient, and the positive scale,
chirp, coherence decay, and intensity peak are uniquely determined. -/
theorem gaussianThreePlaneInference_source (T d A₀ A₁ A₂ : ℝ) (hT : 0 < T) (hd : 0 < d) :
    let B := threePlaneCrossMoment d A₀ A₁ A₂
    let C := threePlaneAngularVariance d A₀ A₁ A₂
    let Δ := gaussianCovarianceDelta A₀ B C
    (∀ (s β : ℝ) (r : NNReal) (I₀ : ℝ), GaussianSchellPlaneReadings T d A₀ A₁ A₂ s β r I₀ →
      0 < A₀ ∧ 1 / 4 ≤ Δ ∧
      s ^ 2 = A₀ ∧ β * s ^ 2 = B ∧ β ^ 2 * s ^ 2 + gaussianPhaseAlpha s r = C ∧
      s = gaussianInverseScale A₀ ∧ β = gaussianInverseChirp A₀ B ∧
      r = gaussianInverseRate A₀ B C ∧ I₀ = gaussianInversePeak A₀ T) ∧
    (0 < A₀ → 1 / 4 ≤ Δ →
      GaussianSchellPlaneReadings T d A₀ A₁ A₂ (gaussianInverseScale A₀) (gaussianInverseChirp A₀ B)
        (gaussianInverseRate A₀ B C) (gaussianInversePeak A₀ T) ∧
      (gaussianInverseRate A₀ B C = 0 ↔ Δ = 1 / 4) ∧
      (1 / 4 < Δ → ∃ l : ℝ, 0 < l ∧ l = Real.sqrt (A₀ / (Δ - 1 / 4)) ∧
        1 / l ^ 2 = (gaussianInverseRate A₀ B C : ℝ))) := by
  let B := threePlaneCrossMoment d A₀ A₁ A₂
  let C := threePlaneAngularVariance d A₀ A₁ A₂
  let Δ := gaussianCovarianceDelta A₀ B C
  constructor
  · intro s β r I₀ h
    obtain ⟨hs, hI, hEnergy, h₀, h₁, h₂⟩ := h
    change gaussianPlanePositionVariance s β r 0 = A₀ at h₀
    change gaussianPlanePositionVariance s β r d = A₁ at h₁
    change gaussianPlanePositionVariance s β r (2 * d) = A₂ at h₂
    rw [gaussianPlanePositionVariance_exact s β r 0 hs] at h₀
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at h₀
    rw [gaussianPlanePositionVariance_exact s β r d hs] at h₁
    rw [gaussianPlanePositionVariance_exact s β r (2 * d) hs] at h₂
    obtain ⟨hB, hC⟩ := threePlane_solve d (s ^ 2) (β * s ^ 2) (β ^ 2 * s ^ 2 + gaussianPhaseAlpha s r) hd
    change threePlaneCrossMoment d _ _ _ = _ at hB
    change threePlaneAngularVariance d _ _ _ = _ at hC
    rw [h₁, h₂] at hB hC
    nth_rw 1 [h₀] at hB
    nth_rw 1 [h₀] at hC
    change B = β * s ^ 2 at hB
    change C = β ^ 2 * s ^ 2 + gaussianPhaseAlpha s r at hC
    have hA : 0 < A₀ := h₀ ▸ pow_pos hs _
    have hDidentity : Δ = 1 / 4 + s ^ 2 * (r : ℝ) := by
      change gaussianCovarianceDelta A₀ B C = _
      rw [← h₀, hB, hC]
      unfold gaussianCovarianceDelta gaussianPhaseAlpha
      field_simp [hs.ne']
      ring
    have hD : 1 / 4 ≤ Δ := by
      rw [hDidentity]
      exact le_add_of_nonneg_right (by positivity)
    have hScale : s = gaussianInverseScale A₀ := by
      rw [← h₀, gaussianInverseScale, Real.sqrt_sq hs.le]
    have hChirp : β = gaussianInverseChirp A₀ B := by
      rw [gaussianInverseChirp, ← h₀, hB]
      field_simp [hs.ne']
    have hRate : r = gaussianInverseRate A₀ B C := by
      apply NNReal.eq
      rw [gaussian_inverse_rate_exact A₀ B C hA hD]
      change (r : ℝ) = (Δ - 1 / 4) / A₀
      rw [hDidentity, ← h₀]
      field_simp [hs.ne']
      ring
    have hTrace : gaussianCoherenceTrace s I₀ = T :=
      (gaussian_phase_trace s β I₀ r hs hI.le).symm.trans hEnergy
    have hPeak : I₀ = gaussianInversePeak A₀ T := by
      have h := gaussian_inverse_trace_exact A₀ T hA
      rw [← hScale] at h
      have hEq := hTrace.trans h.symm
      have hp : 0 < Real.sqrt (2 * Real.pi) := by positivity
      unfold gaussianCoherenceTrace at hEq
      exact mul_right_cancel₀ hp.ne' (mul_right_cancel₀ hs.ne' hEq)
    exact ⟨hA, hD, h₀, hB.symm, hC.symm, hScale, hChirp, hRate, hPeak⟩
  · intro hA hD
    let s := gaussianInverseScale A₀
    let β := gaussianInverseChirp A₀ B
    let r := gaussianInverseRate A₀ B C
    let I₀ := gaussianInversePeak A₀ T
    have hs : 0 < s := Real.sqrt_pos.mpr hA
    have hI : 0 < I₀ := by dsimp [I₀, gaussianInversePeak]; positivity
    have hS : s ^ 2 = A₀ := Real.sq_sqrt hA.le
    have hB : β * s ^ 2 = B := by
      rw [hS]
      exact div_mul_cancel₀ B hA.ne'
    have hC : β ^ 2 * s ^ 2 + gaussianPhaseAlpha s r = C := by
      rw [hS, gaussian_inverse_alpha A₀ B C hA hD]
      dsimp [β, gaussianInverseChirp, gaussianCovarianceDelta]
      field_simp [hA.ne']
      ring
    have hV (τ : ℝ) : gaussianPlanePositionVariance s β r τ = A₀ + 2 * τ * B + τ ^ 2 * C := by
      rw [gaussianPlanePositionVariance_exact s β r τ hs, hB, hC, hS]
    have ⟨h₁, h₂⟩ := threePlane_interpolate d A₀ A₁ A₂ hd
    refine ⟨⟨hs, hI,
      (gaussian_phase_trace s β I₀ r hs hI.le).trans (gaussian_inverse_trace_exact A₀ T hA),
      (hV 0).trans (by ring), (hV d).trans h₁, (hV (2 * d)).trans h₂⟩,
      gaussian_inverse_rate_zero_iff A₀ B C hA hD, ?_⟩
    intro hFinite
    obtain ⟨hl, hr, _⟩ := gaussian_inverse_finite_length A₀ B C hA hFinite
    exact ⟨gaussianInverseLength A₀ B C, hl, rfl, hr⟩

/-- Math Workspace anchor: h-8269e281cbdae113.
Math Workspace anchor: h-21e31cb2fc72ae2e.
Exercise 12.3, by the actual measured Gaussian model and its covariance spectrum. -/
theorem gaussianThreePlane_positive_exercise (T : ℝ) (hT : 0 < T) :
    let B := threePlaneCrossMoment 1 2 3 6
    let C := threePlaneAngularVariance 1 2 3 6
    let s := gaussianInverseScale 2
    let β := gaussianInverseChirp 2 B
    let r := gaussianInverseRate 2 B C
    let I₀ := gaussianInversePeak 2 T
    let F := gaussianPhaseField s β I₀
    let K := covariance (gaussianReal 0 r) (sectionField (volume : Measure ℝ) F)
    B = 0 ∧ C = 1 ∧ gaussianCovarianceDelta 2 B C = 2 ∧
    GaussianSchellPlaneReadings T 1 2 3 6 s β r I₀ ∧
    gaussianInverseLength 2 B C = Real.sqrt (8 / 7) ∧
    1 / gaussianInverseLength 2 B C ^ 2 = (r : ℝ) ∧
    OpticalModeFractions K T (2 / (1 + 2 * Real.sqrt 2)) (2 * Real.sqrt 2) := by
  let B := threePlaneCrossMoment 1 2 3 6
  let C := threePlaneAngularVariance 1 2 3 6
  let s := gaussianInverseScale 2
  let β := gaussianInverseChirp 2 B
  let r := gaussianInverseRate 2 B C
  let I₀ := gaussianInversePeak 2 T
  have hB : B = 0 := by norm_num [B, threePlaneCrossMoment]
  have hC : C = 1 := by norm_num [C, threePlaneAngularVariance]
  have hΔ : gaussianCovarianceDelta 2 B C = 2 := by norm_num [gaussianCovarianceDelta, hB, hC]
  have hD : 1 / 4 < gaussianCovarianceDelta 2 B C := by norm_num [hΔ]
  have hRead : GaussianSchellPlaneReadings T 1 2 3 6 s β r I₀ :=
    ((gaussianThreePlaneInference_source T 1 2 3 6 hT (by norm_num)).2 (by norm_num) hD.le).1
  have hl : gaussianInverseLength 2 B C = Real.sqrt (8 / 7) := by
    unfold gaussianInverseLength
    rw [hΔ]
    norm_num
  have hRate : 1 / gaussianInverseLength 2 B C ^ 2 = (r : ℝ) :=
    (gaussian_inverse_finite_length 2 B C (by norm_num) hD).2.1
  have hModal := gaussianPhase_modeFractions s β I₀ r hRead.1 hRead.2.1
  have hScale : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (r : ℝ) = (gaussianCovarianceDelta 2 B C - 1 / 4) / 2 :=
    gaussian_inverse_rate_exact 2 B C (by norm_num) hD.le
  have hInvariant : 1 / 4 + s ^ 2 * (r : ℝ) = 2 := by rw [hScale, hr, hΔ]; norm_num
  have hTrace : gaussianCoherenceTrace s I₀ = T := gaussian_inverse_trace_exact 2 T (by norm_num)
  refine ⟨hB, hC, hΔ, hRead, hl, hRate, ?_⟩
  simpa only [hTrace, hInvariant] using hModal

/-- Math Workspace anchor: h-fb8a657af61a79e4.
Math Workspace anchor: h-416cb7aee9e14c08.
Exercise 12.5. Positive definite recovered data fail the optical constraint. -/
theorem gaussianThreePlane_inadmissible_exercise (T : ℝ) (hT : 0 < T) :
    let B := threePlaneCrossMoment 1 1 (11 / 10) (7 / 5)
    let C := threePlaneAngularVariance 1 1 (11 / 10) (7 / 5)
    let Δ := gaussianCovarianceDelta 1 B C
    B = 0 ∧ C = 1 / 10 ∧ Δ = 1 / 10 ∧ 0 < Δ ∧ Δ < 1 / 4 ∧
    (∀ x p : ℝ, x ≠ 0 ∨ p ≠ 0 → 0 < x ^ 2 + 2 * B * x * p + C * p ^ 2) ∧
    ∀ (s β : ℝ) (r : NNReal) (I₀ : ℝ), ¬ GaussianSchellPlaneReadings T 1 1 (11 / 10) (7 / 5) s β r I₀ := by
  let B := threePlaneCrossMoment 1 1 (11 / 10) (7 / 5)
  let C := threePlaneAngularVariance 1 1 (11 / 10) (7 / 5)
  have hB : B = 0 := by norm_num [B, threePlaneCrossMoment]
  have hC : C = 1 / 10 := by norm_num [C, threePlaneAngularVariance]
  have hΔ : gaussianCovarianceDelta 1 B C = 1 / 10 := by norm_num [gaussianCovarianceDelta, hB, hC]
  have hPos : 0 < gaussianCovarianceDelta 1 B C := by norm_num [hΔ]
  have hSmall : gaussianCovarianceDelta 1 B C < 1 / 4 := by norm_num [hΔ]
  refine ⟨hB, hC, hΔ, hPos, hSmall, ?_, ?_⟩
  · intro x p h
    change 0 < x ^ 2 + 2 * B * x * p + C * p ^ 2
    rw [hB, hC]
    simp only [mul_zero, zero_mul, add_zero]
    obtain hx | hp := h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero hp))
  · intro s β r I₀ h
    have hNecessary : 1 / 4 ≤ gaussianCovarianceDelta 1 B C :=
      ((gaussianThreePlaneInference_source T 1 1 (11 / 10) (7 / 5) hT (by norm_num)).1 s β r I₀ h).2.1
    exact (not_le_of_gt hSmall) hNecessary

end MathLibrary.OpticalCoherence
