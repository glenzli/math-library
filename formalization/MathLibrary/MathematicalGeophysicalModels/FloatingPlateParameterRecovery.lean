import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MathLibrary.MathematicalGeophysicalModels

/-- The static Fourier-mode equation for a floating elastic plate, with real material
parameters and complex amplitudes. -/
def floatingPlateObservation (D K k : ℝ) (Q W : ℂ) : Prop :=
  (↑(D * k ^ 4 + K : ℝ) : ℂ) * W = Q

/-- Two distinct positive wavenumbers determine the rigidity and restoring coefficient.
The observations fit positive real parameters exactly when the recovered coefficients
are real and strictly positive.

Math Workspace anchor: h-57ce09868cbf821f
Math Workspace anchor: h-bb2cbe8a422c2a6e
-/
theorem floating_plate_recover_from_two_modes (k₁ k₂ : ℝ) (Q₁ Q₂ W₁ W₂ : ℂ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hneq : k₁ ≠ k₂) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0) :
    let M₁ := Q₁ / W₁
    let M₂ := Q₂ / W₂
    let rigidity := (M₂ - M₁) / ((k₂ : ℂ) ^ 4 - (k₁ : ℂ) ^ 4)
    let restoring := M₁ - rigidity * (k₁ : ℂ) ^ 4
    (∀ D K : ℝ, floatingPlateObservation D K k₁ Q₁ W₁ ∧ floatingPlateObservation D K k₂ Q₂ W₂ ↔
      (D : ℂ) = rigidity ∧ (K : ℂ) = restoring) ∧
    ((∃ D K : ℝ, 0 < D ∧ 0 < K ∧ floatingPlateObservation D K k₁ Q₁ W₁ ∧
      floatingPlateObservation D K k₂ Q₂ W₂) ↔
        rigidity.im = 0 ∧ restoring.im = 0 ∧ 0 < rigidity.re ∧ 0 < restoring.re) := by
  dsimp only
  let M₁ := Q₁ / W₁
  let M₂ := Q₂ / W₂
  let Δ := (k₂ : ℂ) ^ 4 - (k₁ : ℂ) ^ 4
  let rigidity := (M₂ - M₁) / Δ
  let restoring := M₁ - rigidity * (k₁ : ℂ) ^ 4
  have hpow : k₂ ^ 4 ≠ k₁ ^ 4 := by
    rcases lt_or_gt_of_ne hneq with h | h
    · exact (pow_lt_pow_left₀ h hk₁.le (by decide : (4 : ℕ) ≠ 0)).ne'
    · exact (pow_lt_pow_left₀ h hk₂.le (by decide : (4 : ℕ) ≠ 0)).ne
  have hΔ : Δ ≠ 0 := by
    have h : k₂ ^ 4 - k₁ ^ 4 ≠ 0 := sub_ne_zero.mpr hpow
    dsimp only [Δ]
    exact_mod_cast h
  have identify (D K : ℝ) :
      floatingPlateObservation D K k₁ Q₁ W₁ ∧ floatingPlateObservation D K k₂ Q₂ W₂ ↔
      (D : ℂ) = rigidity ∧ (K : ℂ) = restoring := by
    unfold floatingPlateObservation
    rw [← eq_div_iff hW₁, ← eq_div_iff hW₂]
    push_cast
    constructor
    · rintro ⟨h₁, h₂⟩
      have hD : (D : ℂ) = rigidity := by
        apply (eq_div_iff hΔ).mpr
        dsimp only [Δ, M₁, M₂]
        linear_combination h₂ - h₁
      refine ⟨hD, ?_⟩
      dsimp only [restoring, M₁]
      rw [← hD]
      linear_combination h₁
    · rintro ⟨hD, hK⟩
      have hdifference := (eq_div_iff hΔ).mp hD
      dsimp only [restoring, M₁] at hK
      dsimp only [Δ, M₁, M₂] at hdifference
      rw [← hD] at hK
      exact ⟨by linear_combination hK, by linear_combination hK + hdifference⟩
  refine ⟨identify, ?_⟩
  change (∃ D K : ℝ, 0 < D ∧ 0 < K ∧ floatingPlateObservation D K k₁ Q₁ W₁ ∧
      floatingPlateObservation D K k₂ Q₂ W₂) ↔
    rigidity.im = 0 ∧ restoring.im = 0 ∧ 0 < rigidity.re ∧ 0 < restoring.re
  constructor
  · rintro ⟨D, K, hD, hK, h₁, h₂⟩
    obtain ⟨hd, hk⟩ := (identify D K).mp ⟨h₁, h₂⟩
    rw [← hd, ← hk]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_im _, hD, hK⟩
  · rintro ⟨hdi, hki, hdr, hkr⟩
    have hd : (rigidity.re : ℂ) = rigidity := by apply Complex.ext <;> simp [hdi]
    have hk : (restoring.re : ℂ) = restoring := by apply Complex.ext <;> simp [hki]
    obtain ⟨h₁, h₂⟩ := (identify rigidity.re restoring.re).mpr ⟨hd, hk⟩
    exact ⟨rigidity.re, restoring.re, hdr, hkr, h₁, h₂⟩

/-- One positive wavenumber determines only the sum D k⁴ + K. For consistent positive
parameters, all positive fits are parametrized by an open interval of rigidities.

Math Workspace anchor: h-57ce09868cbf821f
Math Workspace anchor: h-bb2cbe8a422c2a6e
-/
theorem floating_plate_one_mode_parameter_interval (k D K : ℝ) (Q W : ℂ)
    (hk : 0 < k) (hD : 0 < D) (hK : 0 < K) (hW : W ≠ 0)
    (hobs : floatingPlateObservation D K k Q W) :
    let M := D * k ^ 4 + K
    0 < M / k ^ 4 ∧ ∀ D' K' : ℝ, (0 < D' ∧ 0 < K' ∧ floatingPlateObservation D' K' k Q W) ↔
      0 < D' ∧ D' < M / k ^ 4 ∧ K' = M - D' * k ^ 4 := by
  dsimp only
  let M := D * k ^ 4 + K
  have hM : (M : ℂ) = Q / W := (eq_div_iff hW).mpr hobs
  have hk₄ : 0 < k ^ 4 := pow_pos hk 4
  refine ⟨by positivity, ?_⟩
  intro D' K'
  change (0 < D' ∧ 0 < K' ∧ floatingPlateObservation D' K' k Q W) ↔
    0 < D' ∧ D' < M / k ^ 4 ∧ K' = M - D' * k ^ 4
  have same (D' K' : ℝ) : floatingPlateObservation D' K' k Q W ↔ D' * k ^ 4 + K' = M := by
    unfold floatingPlateObservation
    rw [← eq_div_iff hW, ← hM, Complex.ofReal_inj]
  rw [same]
  constructor
  · rintro ⟨hD', hK', heq⟩
    exact ⟨hD', (lt_div_iff₀ hk₄).mpr (by linarith only [hK', heq]), by linarith only [heq]⟩
  · rintro ⟨hD', hbound, heq⟩
    have hlt := (lt_div_iff₀ hk₄).mp hbound
    exact ⟨hD', by linarith only [hlt, heq], by linarith only [heq]⟩

end MathLibrary.MathematicalGeophysicalModels
