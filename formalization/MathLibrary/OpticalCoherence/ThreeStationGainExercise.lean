import MathLibrary.OpticalCoherence.InterferometerStationGains

open MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem quarterPhase_norm (θ : ℝ) : ‖(1 / 4 : ℂ) * phase θ‖ = 1 / 4 := by
  norm_num [norm_mul, norm_phase, norm_div]

private theorem quarterPhase_triple (a b c : ℝ) :
    ((1 / 4 : ℂ) * phase a) * ((1 / 4 : ℂ) * phase b) * ((1 / 4 : ℂ) * phase c) =
      (1 / 64 : ℂ) * phase (a + b + c) := by
  calc
    _ = (1 / 4 : ℂ) ^ 3 * ((phase a * phase b) * phase c) := by ring
    _ = _ := by rw [← temporal_phase_add, ← temporal_phase_add]; norm_num

private theorem positivePhase_arg {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (Complex.arg ((r : ℂ) * phase θ) : Real.Angle) = (θ : Real.Angle) := by
  rw [phase, Complex.exp_mul_I]
  simpa only [Real.Angle.sin_coe, Real.Angle.cos_coe, Complex.ofReal_sin, Complex.ofReal_cos] using
    Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (θ : Real.Angle)

/-- Math Workspace anchor: h-b90f894dce3baff8.
Math Workspace anchor: h-1fe2d022220a26a3.
The three specified stations, their gain-corrected baselines, and their original and transformed closure. -/
theorem threeStation_gain_exercise (E : Fin 3 → Ω → ℂ)
    (hI : ∀ i, intensity μ (E i) = 1)
    (h₁₂ : normalizedOpticalCoherence μ (E 0) (E 1) = (1 / 4 : ℂ) * phase (Real.pi / 6))
    (h₂₃ : normalizedOpticalCoherence μ (E 1) (E 2) = (1 / 4 : ℂ) * phase (-Real.pi / 4))
    (h₃₁ : normalizedOpticalCoherence μ (E 2) (E 0) = (1 / 4 : ℂ) * phase (Real.pi / 3)) :
    let g : Fin 3 → ℂ := ![2 * phase (Real.pi / 3), 3 * phase (-Real.pi / 2), phase (Real.pi / 6)]
    let F := opticalStationGainField g E
    let Γ' (i j : Fin 3) := normalizedOpticalCoherence μ (F i) (F j)
    let K' (i j : Fin 3) := cross μ (F i) (F j)
    let K (i j : Fin 3) := cross μ (E i) (E j)
    Γ' 0 1 = (1 / 4 : ℂ) * phase (-2 * Real.pi / 3) ∧
      Γ' 1 2 = (1 / 4 : ℂ) * phase (5 * Real.pi / 12) ∧
      Γ' 2 0 = (1 / 4 : ℂ) * phase (Real.pi / 2) ∧
      Γ' 0 1 * Γ' 1 2 * Γ' 2 0 = (1 / 64 : ℂ) * phase (Real.pi / 4) ∧
      (Complex.arg (Γ' 0 1 * Γ' 1 2 * Γ' 2 0) : Real.Angle) = (Real.pi / 4 : ℝ) ∧
      (Complex.arg (K 0 1 * K 1 2 * K 2 0) : Real.Angle) = (Real.pi / 4 : ℝ) ∧
      ‖K 0 1 * K 1 2 * K 2 0‖ = 1 / 64 ∧
      ‖K' 0 1 * K' 1 2 * K' 2 0‖ = 9 / 16 ∧
      ‖K' 0 1 * K' 1 2 * K' 2 0‖ / ‖K 0 1 * K 1 2 * K 2 0‖ = 36 := by
  let g : Fin 3 → ℂ := ![2 * phase (Real.pi / 3), 3 * phase (-Real.pi / 2), phase (Real.pi / 6)]
  let r : Fin 3 → ℝ := ![2, 3, 1]
  let θ : Fin 3 → ℝ := ![Real.pi / 3, -Real.pi / 2, Real.pi / 6]
  let Γ (i j : Fin 3) := normalizedOpticalCoherence μ (E i) (E j)
  let Γ' (i j : Fin 3) := normalizedOpticalCoherence μ (opticalStationGainField g E i) (opticalStationGainField g E j)
  let K (i j : Fin 3) := cross μ (E i) (E j)
  let K' (i j : Fin 3) := cross μ (opticalStationGainField g E i) (opticalStationGainField g E j)
  have hr (i : Fin 3) : 0 < r i := by fin_cases i <;> norm_num [r]
  have hg (i : Fin 3) : g i = (r i : ℂ) * phase (θ i) := by
    fin_cases i <;> norm_num [g, r, θ]
  have hIpos (i : Fin 3) : 0 < intensity μ (E i) := by rw [hI]; exact one_pos
  have hstep (i j : Fin 3) (a b : ℝ) (ha : Γ i j = (1 / 4 : ℂ) * phase a)
      (hab : θ j - θ i + a = b) : Γ' i j = (1 / 4 : ℂ) * phase b := by
    change normalizedOpticalCoherence μ (opticalStationGainField g E i) (opticalStationGainField g E j) = _
    rw [opticalStationGain_normalized_of_polar g E r θ hr hg hIpos]
    change phase (θ j - θ i) * Γ i j = _
    rw [ha]
    calc
      _ = (1 / 4 : ℂ) * (phase (θ j - θ i) * phase a) := by ring
      _ = _ := by rw [← temporal_phase_add, hab]
  have g₁₂ : Γ' 0 1 = (1 / 4 : ℂ) * phase (-2 * Real.pi / 3) := by
    apply hstep _ _ _ _ h₁₂
    norm_num [θ]
    ring
  have g₂₃ : Γ' 1 2 = (1 / 4 : ℂ) * phase (5 * Real.pi / 12) := by
    apply hstep _ _ _ _ h₂₃
    change Real.pi / 6 - (-Real.pi / 2) + (-Real.pi / 4) = 5 * Real.pi / 12
    ring
  have g₃₁ : Γ' 2 0 = (1 / 4 : ℂ) * phase (Real.pi / 2) := by
    apply hstep _ _ _ _ h₃₁
    change Real.pi / 3 - Real.pi / 6 + Real.pi / 3 = Real.pi / 2
    ring
  have hΓClosure : Γ' 0 1 * Γ' 1 2 * Γ' 2 0 = (1 / 64 : ℂ) * phase (Real.pi / 4) := by
    rw [g₁₂, g₂₃, g₃₁, quarterPhase_triple]
    congr 2
    ring
  have hk (i j : Fin 3) : K i j = Γ i j := by
    simp only [K, Γ, normalizedOpticalCoherence, hI, mul_one, Real.sqrt_one, Complex.ofReal_one, div_one]
  have hKClosure : K 0 1 * K 1 2 * K 2 0 = (1 / 64 : ℂ) * phase (Real.pi / 4) := by
    rw [hk, hk, hk, show Γ 0 1 = _ from h₁₂, show Γ 1 2 = _ from h₂₃, show Γ 2 0 = _ from h₃₁,
      quarterPhase_triple]
    congr 2
    ring
  have hGainNorm (i : Fin 3) : ‖g i‖ = r i := by
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr i).le, norm_phase, mul_one]
  have hkg (i j : Fin 3) : ‖K' i j‖ = r i * r j * ‖Γ i j‖ := by
    simp only [K', opticalStationGain_cross, norm_mul, Complex.norm_conj, hGainNorm, show
      ∀ i j, cross μ (E i) (E j) = Γ i j from hk]
  have hRaw : ‖K 0 1 * K 1 2 * K 2 0‖ = 1 / 64 := by
    rw [hKClosure, norm_mul, norm_phase, mul_one]
    norm_num [norm_div]
  have hRaw' : ‖K' 0 1 * K' 1 2 * K' 2 0‖ = 9 / 16 := by
    simp only [norm_mul, hkg, show Γ 0 1 = _ from h₁₂, show Γ 1 2 = _ from h₂₃,
      show Γ 2 0 = _ from h₃₁]
    have hr₂ : r (2 : Fin 3) = 1 := rfl
    simp only [hr₂]
    norm_num [r, norm_div, norm_phase]
  refine ⟨g₁₂, g₂₃, g₃₁, hΓClosure, ?_, ?_, hRaw, hRaw', ?_⟩
  · change (Complex.arg (Γ' 0 1 * Γ' 1 2 * Γ' 2 0) : Real.Angle) = _
    rw [hΓClosure]
    simpa using positivePhase_arg (show (0 : ℝ) < 1 / 64 by norm_num) (Real.pi / 4)
  · change (Complex.arg (K 0 1 * K 1 2 * K 2 0) : Real.Angle) = _
    rw [hKClosure]
    simpa using positivePhase_arg (show (0 : ℝ) < 1 / 64 by norm_num) (Real.pi / 4)
  · change ‖K' 0 1 * K' 1 2 * K' 2 0‖ / ‖K 0 1 * K 1 2 * K 2 0‖ = _
    rw [hRaw', hRaw]
    norm_num

end MathLibrary.OpticalCoherence
