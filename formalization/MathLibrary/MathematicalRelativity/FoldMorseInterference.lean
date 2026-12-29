import MathLibrary.MathematicalRelativity.FoldWaveDarkSide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! The exact geometric-model phase interference of the two bright fold images. -/

open Complex

namespace MathLibrary.MathematicalRelativity

/-- foldMorseUnit.
Math Workspace anchor: h-8a318b9b5d3a2619 -/
noncomputable def foldMorseUnit (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

private theorem fold_morse_unit_add (θ ψ : ℝ) :
    foldMorseUnit (θ + ψ) = foldMorseUnit θ * foldMorseUnit ψ := by
  unfold foldMorseUnit
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem fold_morse_unit_pi_half : foldMorseUnit (Real.pi / 2) = I := by
  unfold foldMorseUnit
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- The exact normalized two-dimensional signature phase for Morse index m.
Math Workspace anchor: h-8a318b9b5d3a2619 -/
theorem fold_morse_normalized_phase {w : ℝ} (hw : 0 < w) (m : ℕ) :
    foldWaveFresnelPrefactor w * (2 * (Real.pi : ℂ) / w) *
        foldMorseUnit (Real.pi * (2 - 2 * (m : ℝ)) / 4) =
      foldMorseUnit (-(Real.pi * (m : ℝ) / 2)) := by
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hP : foldWaveFresnelPrefactor w * (2 * (Real.pi : ℂ) / w) = -I := by
    unfold foldWaveFresnelPrefactor
    field_simp [hw', Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [pow_two I, Complex.I_mul_I]
    ring
  rw [hP, show Real.pi * (2 - 2 * (m : ℝ)) / 4 =
    Real.pi / 2 + -(Real.pi * (m : ℝ) / 2) by ring, fold_morse_unit_add, fold_morse_unit_pi_half,
    ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- foldExactGeometricPhase.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldExactGeometricPhase (base curvature β : ℝ) : (ℝ × ℝ) → ℝ :=
  foldDarkPhase base curvature (-β)

/-- foldExactGradient.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldExactGradient (curvature β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 ^ 2 - β, curvature * z.2)

/-- foldExactHessianEigenvalues.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldExactHessianEigenvalues (curvature : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * z.1, curvature)

/-- foldExactHessianDet.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldExactHessianDet (curvature : ℝ) (z : ℝ × ℝ) : ℝ :=
  (foldExactHessianEigenvalues curvature z).1 * (foldExactHessianEigenvalues curvature z).2

/-- foldExactMorseIndex.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldExactMorseIndex (curvature : ℝ) (z : ℝ × ℝ) : ℕ :=
  (if (foldExactHessianEigenvalues curvature z).1 < 0 then 1 else 0) +
    (if (foldExactHessianEigenvalues curvature z).2 < 0 then 1 else 0)

/-- fold geometric phase hasFDerivAt.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_phase_hasFDerivAt (base curvature β : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (foldExactGeometricPhase base curvature β)
      ((foldExactGradient curvature β z).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (foldExactGradient curvature β z).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := (((h₂.pow 2).const_mul (curvature / 2)).const_add base).add
    (((h₁.pow 3).const_mul (1 / 3)).sub (h₁.const_mul β))
  convert h using 1
  · funext x
    unfold foldExactGeometricPhase foldDarkPhase
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro x
    simp [foldExactGradient, div_eq_mul_inv]
    ring

/-- fold geometric gradient hasFDerivAt.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_gradient_hasFDerivAt (curvature β : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (foldExactGradient curvature β)
      (((foldExactHessianEigenvalues curvature z).1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((foldExactHessianEigenvalues curvature z).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := ((h₁.pow 2).sub_const β).prodMk (h₂.const_mul curvature)
  simpa [foldExactGradient, foldExactHessianEigenvalues, ← Nat.cast_smul_eq_nsmul] using h

/-- fold geometric stationary images.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_stationary_images {base curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β)
    (z : ℝ × ℝ) : fderiv ℝ (foldExactGeometricPhase base curvature β) z = 0 ↔
      z = (Real.sqrt β, 0) ∨ z = (-Real.sqrt β, 0) := by
  rw [(fold_geometric_phase_hasFDerivAt base curvature β z).fderiv]
  constructor
  · intro h
    have ht := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) h
    have hx := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) h
    simp [foldExactGradient] at ht hx
    have hx' := hx.resolve_left hC.ne'
    have hS : z.1 ^ 2 = (Real.sqrt β) ^ 2 := by rw [Real.sq_sqrt hβ.le]; linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hS with hh | hh
    · exact Or.inl (Prod.ext hh hx')
    · exact Or.inr (Prod.ext hh hx')
  · rintro (rfl | rfl) <;> simp [foldExactGradient, Real.sq_sqrt hβ.le]

/-- foldGeometricDelay.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldGeometricDelay (β : ℝ) : ℝ := 4 * (Real.sqrt β) ^ 3 / 3

/-- fold geometric delay values.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_delay_values {β : ℝ} (hβ : 0 < β) (base curvature : ℝ) :
    foldExactGeometricPhase base curvature β (Real.sqrt β, 0) = base - foldGeometricDelay β / 2 ∧
      foldExactGeometricPhase base curvature β (-Real.sqrt β, 0) = base + foldGeometricDelay β / 2 ∧
      0 < foldGeometricDelay β := by
  let r := Real.sqrt β
  have hr : 0 < r := Real.sqrt_pos.mpr hβ
  have hs : r ^ 2 = β := Real.sq_sqrt hβ.le
  refine ⟨?_, ?_, by unfold foldGeometricDelay; positivity⟩
  · change base + curvature * (0 : ℝ) ^ 2 / 2 + r ^ 3 / 3 + (-β) * r = base - (4 * r ^ 3 / 3) / 2
    linear_combination r * hs
  · change base + curvature * (0 : ℝ) ^ 2 / 2 + (-r) ^ 3 / 3 + (-β) * (-r) = base + (4 * r ^ 3 / 3) / 2
    linear_combination -r * hs

/-- fold geometric morse indices.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_morse_indices {curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β) :
    foldExactMorseIndex curvature (Real.sqrt β, 0) = 0 ∧
      foldExactMorseIndex curvature (-Real.sqrt β, 0) = 1 := by
  have hr := Real.sqrt_pos.mpr hβ
  have hPlus : ¬ 2 * Real.sqrt β < 0 := by linarith
  have hMinus : 2 * -Real.sqrt β < 0 := by linarith
  simp only [foldExactMorseIndex, foldExactHessianEigenvalues, hC.not_gt, hPlus, hMinus,
    if_false, if_true, add_zero]
  decide

/-- foldGeometricFactor.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldGeometricFactor (curvature : ℝ) (point : ℝ × ℝ) : ℝ :=
  (Real.sqrt |foldExactHessianDet curvature point|)⁻¹

/-- fold geometric equal factors.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_equal_factors {curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β) :
    foldGeometricFactor curvature (Real.sqrt β, 0) = (Real.sqrt (2 * curvature * Real.sqrt β))⁻¹ ∧
      foldGeometricFactor curvature (-Real.sqrt β, 0) = (Real.sqrt (2 * curvature * Real.sqrt β))⁻¹ := by
  have hr := Real.sqrt_pos.mpr hβ
  have hValue : 0 < 2 * Real.sqrt β * curvature := by positivity
  have he : 2 * Real.sqrt β * curvature = 2 * curvature * Real.sqrt β := by ring
  have hNeg : 2 * -Real.sqrt β * curvature = -(2 * Real.sqrt β * curvature) := by ring
  unfold foldGeometricFactor foldExactHessianDet foldExactHessianEigenvalues
  change (Real.sqrt |2 * Real.sqrt β * curvature|)⁻¹ = _ ∧
    (Real.sqrt |2 * -Real.sqrt β * curvature|)⁻¹ = _
  rw [hNeg, abs_neg, abs_of_pos hValue, he]
  exact ⟨rfl, rfl⟩

/-- foldGeometricModePhase.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldGeometricModePhase (w base curvature β : ℝ) (point : ℝ × ℝ) : ℝ :=
  w * foldExactGeometricPhase base curvature β point -
    Real.pi * (foldExactMorseIndex curvature point : ℝ) / 2

/-- foldGeometricRelativePhase.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldGeometricRelativePhase (w β : ℝ) : ℝ :=
  w * foldGeometricDelay β - Real.pi / 2

/-- foldGeometricField.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
noncomputable def foldGeometricField (w base curvature β : ℝ) : ℂ :=
  let plus := (Real.sqrt β, (0 : ℝ))
  let minus := (-Real.sqrt β, (0 : ℝ))
  (foldGeometricFactor curvature plus : ℂ) * foldMorseUnit (foldGeometricModePhase w base curvature β plus) +
    (foldGeometricFactor curvature minus : ℂ) * foldMorseUnit (foldGeometricModePhase w base curvature β minus)

/-- fold geometric relative phase eq.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_relative_phase_eq {curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β)
    (w base : ℝ) :
    foldGeometricModePhase w base curvature β (-Real.sqrt β, 0) -
      foldGeometricModePhase w base curvature β (Real.sqrt β, 0) = foldGeometricRelativePhase w β := by
  obtain ⟨hp, hm, _⟩ := fold_geometric_delay_values hβ base curvature
  obtain ⟨hM₀, hM₁⟩ := fold_geometric_morse_indices hC hβ
  unfold foldGeometricModePhase foldGeometricRelativePhase
  rw [hp, hm, hM₀, hM₁]
  push_cast
  ring

private theorem fold_unit_sum_norm_sq (x y : ℝ) :
    ‖foldMorseUnit x + foldMorseUnit y‖ ^ 2 = 2 * (1 + Real.cos (y - x)) := by
  have hP : foldMorseUnit x * foldMorseUnit (y - x) = foldMorseUnit y := by
    rw [← fold_morse_unit_add]
    congr 1
    ring
  have hFac : foldMorseUnit x + foldMorseUnit y =
      foldMorseUnit x * (1 + foldMorseUnit (y - x)) := by rw [mul_add, mul_one, hP]
  have hN : ‖foldMorseUnit x‖ = 1 := by simp [foldMorseUnit, Complex.norm_exp]
  rw [hFac, norm_mul, hN, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [foldMorseUnit, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (y - x)]

/-- fold geometric intensity cos.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_intensity_cos {curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β)
    (w base : ℝ) :
    ‖foldGeometricField w base curvature β‖ ^ 2 =
      (1 + Real.cos (foldGeometricRelativePhase w β)) / (curvature * Real.sqrt β) := by
  let plus := (Real.sqrt β, (0 : ℝ))
  let minus := (-Real.sqrt β, (0 : ℝ))
  let P := (Real.sqrt (2 * curvature * Real.sqrt β))⁻¹
  let θp := foldGeometricModePhase w base curvature β plus
  let θm := foldGeometricModePhase w base curvature β minus
  obtain ⟨hP, hM⟩ := fold_geometric_equal_factors hC hβ
  have hE : foldGeometricField w base curvature β = (P : ℂ) * (foldMorseUnit θp + foldMorseUnit θm) := by
    dsimp only [foldGeometricField]
    rw [hP, hM, mul_add]
  have hPos : 0 < 2 * curvature * Real.sqrt β := by positivity
  have hPSq : P ^ 2 = (2 * curvature * Real.sqrt β)⁻¹ := by
    unfold P
    rw [inv_pow, Real.sq_sqrt hPos.le]
  rw [hE, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hPSq,
    fold_unit_sum_norm_sq, fold_geometric_relative_phase_eq hC hβ]
  have hr := Real.sqrt_pos.mpr hβ
  field_simp [hC.ne', hr.ne']

/-- fold geometric intensity.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_intensity {curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β)
    (w base : ℝ) :
    ‖foldGeometricField w base curvature β‖ ^ 2 =
      (1 + Real.sin (w * foldGeometricDelay β)) / (curvature * Real.sqrt β) := by
  rw [fold_geometric_intensity_cos hC hβ, foldGeometricRelativePhase, Real.cos_sub_pi_div_two]

/-- fold geometric bright.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_bright {curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β)
    (w base : ℝ) (n : ℤ) (hn : foldGeometricRelativePhase w β = n * (2 * Real.pi)) :
    ‖foldGeometricField w base curvature β‖ ^ 2 = 2 / (curvature * Real.sqrt β) := by
  rw [fold_geometric_intensity_cos hC hβ, hn, Real.cos_int_mul_two_pi]
  norm_num

/-- fold geometric dark.
Math Workspace anchor: h-e0bdbef6e78eedb9 -/
theorem fold_geometric_dark {curvature β : ℝ} (hC : 0 < curvature) (hβ : 0 < β)
    (w base : ℝ) (n : ℤ) (hn : foldGeometricRelativePhase w β = n * (2 * Real.pi) + Real.pi) :
    ‖foldGeometricField w base curvature β‖ ^ 2 = 0 := by
  rw [fold_geometric_intensity_cos hC hβ, hn, Real.cos_int_mul_two_pi_add_pi]
  norm_num

end MathLibrary.MathematicalRelativity
