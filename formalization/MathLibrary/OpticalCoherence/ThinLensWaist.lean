import MathLibrary.OpticalCoherence.GaussianPropagationModes

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The actual law on the observation plane, obtained by the lens and free shears. -/
def thinLensObservationLaw (A B C c τ : ℝ) : Measure (ℝ × ℝ) :=
  ((generalGaussianMeasure A B C).map (gaussianPhaseShear (-c))).map (freePhaseSpaceShear τ)

/-- The second position moment of the centered observation law. -/
def thinLensPositionVariance (A B C c τ : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, z.1 ^ 2 ∂thinLensObservationLaw A B C c τ

private theorem thinLens_determinant (A B C c : ℝ) :
    gaussianCovarianceDelta A (B - c * A) (C - 2 * c * B + c ^ 2 * A) = gaussianCovarianceDelta A B C := by
  unfold gaussianCovarianceDelta
  ring

private theorem thinLens_shear_comp (β c : ℝ) :
    gaussianPhaseShear (-c) ∘ gaussianPhaseShear β = gaussianPhaseShear (β - c) := by
  funext z
  refine Prod.ext rfl ?_
  change -c * z.1 + (β * z.1 + z.2) = (β - c) * z.1 + z.2
  ring

/-- The lens pushforward is an actual Gaussian law with the covariance of (12.1). -/
theorem thinLensGaussianLaw_exact (A B C c : ℝ) (hA : 0 < A) :
    (generalGaussianMeasure A B C).map (gaussianPhaseShear (-c)) =
      generalGaussianMeasure A (B - c * A) (C - 2 * c * B + c ^ 2 * A) := by
  have hVar : generalGaussianConditionalVar A (B - c * A) (C - 2 * c * B + c ^ 2 * A) =
      generalGaussianConditionalVar A B C := by
    unfold generalGaussianConditionalVar
    rw [thinLens_determinant]
  have hChirp : (B - c * A) / A = B / A - c := by field_simp [hA.ne']
  unfold generalGaussianMeasure normalPairMeasure
  rw [hVar, hChirp, Measure.map_map (gaussian_phase_shear_measurable (-c))
    (gaussian_phase_shear_measurable (B / A)), thinLens_shear_comp]

/-- The optical phase of a thin lens subtracts its strength from the chirp,
on the point field and on its actual phase-space probability law. -/
theorem thinLensGaussianSchell_field_and_law (s β I₀ c : ℝ) (r : NNReal) :
    phaseMultiply (fun x : ℝ => -c * x ^ 2 / 2) (gaussianPhaseField s β I₀) =
      gaussianPhaseField s (β - c) I₀ ∧
    (gaussianPhasePairMeasure s β r).map (gaussianPhaseShear (-c)) = gaussianPhasePairMeasure s (β - c) r := by
  constructor
  · funext z
    unfold gaussianPhaseField phaseMultiply
    rw [← mul_assoc, ← temporal_phase_add]
    congr 2
    ring
  · unfold gaussianPhasePairMeasure
    rw [Measure.map_map (gaussian_phase_shear_measurable (-c)) (gaussian_phase_shear_measurable β), thinLens_shear_comp]

/-- The observation position is the actual linear combination of the input
position and angular frequency. -/
theorem thinLensObservation_position_law (A B C c τ : ℝ) :
    (thinLensObservationLaw A B C c τ).map Prod.fst =
      (generalGaussianMeasure A B C).map (fun z => (1 - τ * c) * z.1 + τ * z.2) := by
  have hFree := (freePhaseSpaceShear τ).continuous.measurable
  unfold thinLensObservationLaw
  rw [Measure.map_map measurable_fst hFree,
    Measure.map_map (measurable_fst.comp hFree) (gaussian_phase_shear_measurable (-c))]
  congr 1
  funext z
  simp only [Function.comp_apply, freePhaseSpaceShear_apply, gaussianPhaseShear]
  ring

private theorem thinLensPositionVariance_exact (A B C c τ : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) :
    (∫ z : ℝ × ℝ, z.1 ∂thinLensObservationLaw A B C c τ) = 0 ∧
    thinLensPositionVariance A B C c τ = A + 2 * (B - c * A) * τ + (C - 2 * c * B + c ^ 2 * A) * τ ^ 2 := by
  let Bₗ := B - c * A
  let Cₗ := C - 2 * c * B + c ^ 2 * A
  let μ := generalGaussianMeasure A Bₗ Cₗ
  haveI : IsGaussian μ := generalGaussianIsGaussian A Bₗ Cₗ
  have hDₗ : 0 < gaussianCovarianceDelta A Bₗ Cₗ := (thinLens_determinant A B C c).symm ▸ hD
  obtain ⟨hu, hp, hAu, hBu, hCu⟩ := general_gaussian_centered_moments A Bₗ Cₗ hA hDₗ
  have hU : MemLp (fun z : ℝ × ℝ => z.1) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hP : MemLp (fun z : ℝ × ℝ => z.2) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨hu', _, hA', _, _, _⟩ := freePhaseSpaceShear_centered_moments μ τ hU hP hu hp
  change (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ.map (freePhaseSpaceShear τ)) =
    (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ) + 2 * τ * (∫ z : ℝ × ℝ, z.1 * z.2 ∂μ) +
      τ ^ 2 * (∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ) at hA'
  have hAu' : (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ) = A := hAu
  have hBu' : (∫ z : ℝ × ℝ, z.1 * z.2 ∂μ) = Bₗ := hBu
  have hCu' : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ) = Cₗ := hCu
  rw [hAu', hBu', hCu'] at hA'
  unfold thinLensPositionVariance thinLensObservationLaw
  rw [thinLensGaussianLaw_exact A B C c hA]
  exact ⟨hu', hA'.trans (by change A + 2 * τ * Bₗ + τ ^ 2 * Cₗ = A + 2 * Bₗ * τ + Cₗ * τ ^ 2; ring)⟩

/-- Math Workspace anchor: h-cf9f2fe5a839f9ac.
Theorem 12.1, including uniqueness on the nonnegative propagation interval
and the exact condition for the focal plane to be the waist. -/
theorem thinLensWaist_source (A B C c : ℝ) (hA : 0 < A) (hD : 0 < gaussianCovarianceDelta A B C) :
    let Bₗ := B - c * A
    let Cₗ := C - 2 * c * B + c ^ 2 * A
    let Δ := gaussianCovarianceDelta A B C
    let V := thinLensPositionVariance A B C c
    0 < Cₗ ∧
    (∀ τ : ℝ, (∫ z : ℝ × ℝ, z.1 ∂thinLensObservationLaw A B C c τ) = 0 ∧
      V τ = A + 2 * Bₗ * τ + Cₗ * τ ^ 2 ∧ V τ = Cₗ * (τ + Bₗ / Cₗ) ^ 2 + Δ / Cₗ) ∧
    (Bₗ < 0 → 0 < -Bₗ / Cₗ ∧ V (-Bₗ / Cₗ) = Δ / Cₗ ∧
      ∀ τ : ℝ, 0 ≤ τ → τ ≠ -Bₗ / Cₗ → V (-Bₗ / Cₗ) < V τ) ∧
    (0 ≤ Bₗ → V 0 = A ∧ ∀ τ : ℝ, 0 < τ → V 0 < V τ) ∧
    (0 < c → V (1 / c) = C / c ^ 2 ∧
      (thinLensObservationLaw A B C c (1 / c)).map Prod.fst =
        (generalGaussianMeasure A B C).map (fun z => z.2 / c) ∧
      ((∀ τ : ℝ, 0 ≤ τ → V (1 / c) ≤ V τ) ↔ C = c * B)) ∧
    (B = 0 → 0 < c → -Bₗ / Cₗ = c * A / (C + c ^ 2 * A) ∧ -Bₗ / Cₗ < 1 / c) := by
  let Bₗ := B - c * A
  let Cₗ := C - 2 * c * B + c ^ 2 * A
  let Δ := gaussianCovarianceDelta A B C
  let V := thinLensPositionVariance A B C c
  have hDet : A * Cₗ - Bₗ ^ 2 = Δ := thinLens_determinant A B C c
  have hCL : 0 < Cₗ := (mul_pos_iff_of_pos_left hA).mp (by linarith [sq_nonneg Bₗ])
  have hMoment (τ : ℝ) : (∫ z : ℝ × ℝ, z.1 ∂thinLensObservationLaw A B C c τ) = 0 ∧
      V τ = A + 2 * Bₗ * τ + Cₗ * τ ^ 2 := thinLensPositionVariance_exact A B C c τ hA hD
  have hSquare (τ : ℝ) : V τ = Cₗ * (τ + Bₗ / Cₗ) ^ 2 + Δ / Cₗ := by
    rw [(hMoment τ).2, ← hDet]
    field_simp [hCL.ne']
    ring
  have hNegative (h : Bₗ < 0) : 0 < -Bₗ / Cₗ ∧ V (-Bₗ / Cₗ) = Δ / Cₗ ∧
      ∀ τ : ℝ, 0 ≤ τ → τ ≠ -Bₗ / Cₗ → V (-Bₗ / Cₗ) < V τ := by
    have hAt : V (-Bₗ / Cₗ) = Δ / Cₗ := by rw [hSquare, neg_div, neg_add_cancel]; ring
    refine ⟨div_pos (neg_pos.mpr h) hCL, hAt, ?_⟩
    intro τ _ hτ
    have ht : τ + Bₗ / Cₗ ≠ 0 := by
      intro hn
      apply hτ
      rw [neg_div]
      linarith
    rw [hAt, hSquare]
    exact lt_add_of_pos_left _ (mul_pos hCL (sq_pos_of_ne_zero ht))
  have hNonneg (h : 0 ≤ Bₗ) : V 0 = A ∧ ∀ τ : ℝ, 0 < τ → V 0 < V τ := by
    have hAt : V 0 = A := by rw [(hMoment 0).2]; ring
    refine ⟨hAt, ?_⟩
    intro τ hτ
    rw [hAt, (hMoment τ).2, add_assoc]
    exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
  refine ⟨hCL, fun τ => ⟨(hMoment τ).1, (hMoment τ).2, hSquare τ⟩, hNegative, hNonneg, ?_, ?_⟩
  · intro hc
    have hAtFocus : V (1 / c) = C / c ^ 2 := by
      rw [(hMoment (1 / c)).2]
      dsimp only [Bₗ, Cₗ]
      field_simp [hc.ne']
      ring
    have hAtFocusLaw : (thinLensObservationLaw A B C c (1 / c)).map Prod.fst =
        (generalGaussianMeasure A B C).map (fun z => z.2 / c) := by
      rw [thinLensObservation_position_law]
      congr 1
      funext z
      field_simp [hc.ne']
      ring
    have hSame : 1 / c = -Bₗ / Cₗ ↔ C = c * B := by
      rw [div_eq_div_iff hc.ne' hCL.ne']
      dsimp only [Bₗ, Cₗ]
      constructor <;> intro h <;> linear_combination h
    refine ⟨hAtFocus, hAtFocusLaw, ?_⟩
    constructor
    · intro hm
      by_cases hB : Bₗ < 0
      · apply hSame.mp
        by_contra hne
        obtain ⟨hPos, _, hUnique⟩ := hNegative hB
        exact (not_lt_of_ge (hm (-Bₗ / Cₗ) hPos.le))
          (hUnique (1 / c) (one_div_pos.mpr hc).le hne)
      · have hc' := (hNonneg (le_of_not_gt hB)).2 (1 / c) (one_div_pos.mpr hc)
        exact False.elim ((not_lt_of_ge (hm 0 le_rfl)) hc')
    · intro hh τ hτ
      have hf := hSame.mpr hh
      have hB : Bₗ < 0 := by
        have hpos : 0 < -Bₗ / Cₗ := hf ▸ one_div_pos.mpr hc
        exact neg_pos.mp ((div_pos_iff_of_pos_right hCL).mp hpos)
      rw [hf]
      by_cases hn : τ = -Bₗ / Cₗ
      · rw [hn]
      · exact ((hNegative hB).2.2 τ hτ hn).le
  · intro hB hc
    have hCL' : 0 < C + c ^ 2 * A := by simpa [Cₗ, hB] using hCL
    have hC : 0 < C := by
      apply (mul_pos_iff_of_pos_left hA).mp
      simpa [gaussianCovarianceDelta, hB] using hD
    have hRatio : -Bₗ / Cₗ = c * A / (C + c ^ 2 * A) := by simp [Bₗ, Cₗ, hB]
    refine ⟨hRatio, ?_⟩
    rw [hRatio, div_lt_div_iff₀ hCL' hc]
    nlinarith

/-- Math Workspace anchor: h-582e04bf49ba0e56.
Math Workspace anchor: h-61d3dcc2dd639efd.
Exercise 12.1. The named observation planes have the stated actual variances
and modal fractions for every positive intensity. -/
theorem thinLensWaist_exercise (I₀ : ℝ) (hI : 0 < I₀) :
    let c : ℝ := 1 / 2
    let Bₗ : ℝ := 0 - c * 4
    let Cₗ : ℝ := 1 - 2 * c * 0 + c ^ 2 * 4
    let V := thinLensPositionVariance 4 0 1 c
    let r : NNReal := 15 / 16
    let F := phaseMultiply (fun x : ℝ => -c * x ^ 2 / 2) (gaussianPhaseField 2 0 I₀)
    let E := sectionField (volume : Measure ℝ) F
    let K (τ : ℝ) := covariance (gaussianReal 0 r) (fun t => quadraticFourierOperator τ (E t))
    gaussianPhasePairMeasure 2 0 r = generalGaussianMeasure 4 0 1 ∧
    Bₗ = -2 ∧ Cₗ = 2 ∧ gaussianCovarianceDelta 4 0 1 = 4 ∧
    -Bₗ / Cₗ = 1 ∧ 1 / c = 2 ∧ V 1 = 2 ∧ V 2 = 4 ∧
    (∀ τ : ℝ, 0 ≤ τ → τ ≠ 1 → V 1 < V τ) ∧
    OpticalModeFractions (K 1) (gaussianCoherenceTrace 2 I₀) (2 / 5) 4 ∧
    OpticalModeFractions (K 2) (gaussianCoherenceTrace 2 I₀) (2 / 5) 4 := by
  let c : ℝ := 1 / 2
  let r : NNReal := 15 / 16
  let V := thinLensPositionVariance 4 0 1 c
  let F := phaseMultiply (fun x : ℝ => -c * x ^ 2 / 2) (gaussianPhaseField 2 0 I₀)
  have hD : 0 < gaussianCovarianceDelta 4 0 1 := by norm_num [gaussianCovarianceDelta]
  obtain ⟨_, hMoment, hNegative, _, _, _⟩ := thinLensWaist_source 4 0 1 c (by norm_num) hD
  have hW := hNegative (by norm_num [c])
  have hAtOne : V 1 = 2 := by
    have h := hW.2.1
    norm_num [c, gaussianCovarianceDelta] at h
    exact h
  have hAtTwo : V 2 = 4 := by
    have h := (hMoment 2).2.1
    norm_num [c] at h
    exact h
  have hField : F = gaussianPhaseField 2 (-(1 / 2)) I₀ := by
    simpa only [zero_sub] using (thinLensGaussianSchell_field_and_law 2 0 I₀ c r).1
  have hLaw : gaussianPhasePairMeasure 2 0 r = generalGaussianMeasure 4 0 1 := by
    unfold gaussianPhasePairMeasure generalGaussianMeasure normalPairMeasure
    rw [zero_div]
    congr 1
    unfold gaussianPhasePairBase normalPairBase
    have hV : gaussianPhaseVar 2 = generalGaussianV 4 := by
      apply NNReal.eq
      norm_num [gaussianPhaseVar, generalGaussianV]
    have hR : gaussianPhaseConditionalVar 2 r = generalGaussianConditionalVar 4 0 1 := by
      apply NNReal.eq
      norm_num [gaussianPhaseConditionalVar, generalGaussianConditionalVar, gaussianPhaseAlpha,
        gaussianCovarianceDelta, r]
      rfl
    rw [hV, hR]
  have hModes (τ : ℝ) : OpticalModeFractions (covariance (gaussianReal 0 r)
      (fun t => quadraticFourierOperator τ (sectionField volume F t))) (gaussianCoherenceTrace 2 I₀) (2 / 5) 4 := by
    rw [hField]
    have h := gaussianFreePropagation_modeFractions 2 (-(1 / 2)) I₀ τ r (by norm_num) hI
    norm_num [r, Real.sqrt_eq_cases] at h
    exact h
  refine ⟨hLaw, by norm_num [c], by norm_num [c], by norm_num [gaussianCovarianceDelta],
    by norm_num [c], by norm_num [c], hAtOne, hAtTwo, ?_, hModes 1, hModes 2⟩
  have h := hW.2.2
  norm_num [c] at h
  exact h

end MathLibrary.OpticalCoherence
