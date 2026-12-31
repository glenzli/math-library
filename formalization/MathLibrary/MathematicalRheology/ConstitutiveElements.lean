import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parallel and series viscoelastic elements -/

namespace MathLibrary.MathematicalRheology

open Set

/-- The parallel spring and dashpot share the total strain and add their stresses.

Math Workspace anchor: h-9447db9a98a8bd55
-/
def KelvinVoigtRealizable (I : Set ℝ) (E η : ℝ) (ε σ : ℝ → ℝ) : Prop :=
  ∃ spring dashpot : ℝ → ℝ, ∀ t ∈ I,
    spring t = E * ε t ∧ HasDerivWithinAt ε (dashpot t / η) I t ∧
      spring t + dashpot t = σ t

/-- The series spring and dashpot share the total stress and add their strains.

Math Workspace anchor: h-9447db9a98a8bd55
-/
def MaxwellRealizable (I : Set ℝ) (E η : ℝ) (ε σ : ℝ → ℝ) : Prop :=
  ∃ spring dashpot : ℝ → ℝ, ∀ t ∈ I,
    E * spring t = σ t ∧ HasDerivWithinAt dashpot (σ t / η) I t ∧ spring t + dashpot t = ε t

/-- The parallel realization is equivalent to the Kelvin–Voigt constitutive equation.

Math Workspace anchor: h-9447db9a98a8bd55
-/
theorem kelvin_voigt_realizable_iff {I : Set ℝ} (hI : IsOpen I) (E : ℝ) {η : ℝ}
    (hη : 0 < η) {ε : ℝ → ℝ} (hε : ContDiffOn ℝ 1 ε I) (σ : ℝ → ℝ) :
    KelvinVoigtRealizable I E η ε σ ↔ ∀ t ∈ I,
      η * derivWithin ε I t + E * ε t = σ t := by
  constructor
  · rintro ⟨spring, dashpot, h⟩ t ht
    obtain ⟨hs, hd, hsum⟩ := h t ht
    rw [hd.derivWithin (hI.uniqueDiffOn t ht), mul_div_cancel₀ _ hη.ne', ← hs]
    exact (add_comm _ _).trans hsum
  · intro h
    refine ⟨fun t => E * ε t, fun t => η * derivWithin ε I t, fun t ht =>
      ⟨rfl, ?_, (add_comm _ _).trans (h t ht)⟩⟩
    exact (hε.differentiableOn_one t ht).hasDerivWithinAt.congr_deriv
      (by simp [hη.ne'])

/-- The series realization is equivalent to the Maxwell constitutive equation
on an open time interval.

Math Workspace anchor: h-9447db9a98a8bd55
-/
theorem maxwell_realizable_iff {I : Set ℝ} (hI : IsOpen I) {E η : ℝ}
    (hE : 0 < E) (hη : 0 < η) {ε σ : ℝ → ℝ}
    (hε : ContDiffOn ℝ 1 ε I) (hσ : ContDiffOn ℝ 1 σ I) :
    MaxwellRealizable I E η ε σ ↔ ∀ t ∈ I,
      derivWithin σ I t + E / η * σ t = E * derivWithin ε I t := by
  have hDashpot (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun u => ε u - σ u / E)
        (derivWithin ε I t - derivWithin σ I t / E) I t :=
    HasDerivWithinAt.sub (hε.differentiableOn_one t ht).hasDerivWithinAt
      ((hσ.differentiableOn_one t ht).hasDerivWithinAt.div_const E)
  constructor
  · rintro ⟨spring, dashpot, h⟩ t ht
    have hEq : EqOn (fun u => ε u - σ u / E) dashpot I := by
      intro u hu
      obtain ⟨hs, _, hsum⟩ := h u hu
      have hs' : spring u = σ u / E :=
        (eq_div_iff hE.ne').2 (by simpa [mul_comm] using hs)
      linarith
    have hd := ((h t ht).2.1.congr_of_mem hEq ht).derivWithin (hI.uniqueDiffOn t ht)
    rw [(hDashpot t ht).derivWithin (hI.uniqueDiffOn t ht)] at hd
    field_simp [hE.ne', hη.ne'] at hd ⊢
    nlinarith only [hd]
  · intro h
    refine ⟨fun t => σ t / E, fun t => ε t - σ t / E, ?_⟩
    intro t ht
    refine ⟨?_, (hDashpot t ht).congr_deriv ?_, ?_⟩
    · exact mul_div_cancel₀ (σ t) hE.ne'
    · have he := h t ht
      field_simp [hE.ne', hη.ne'] at he ⊢
      nlinarith only [he]
    · dsimp
      ring

/-- The Kelvin–Voigt strain after a stress step from rest, at a nonnegative time.

Math Workspace anchor: h-fa0bdbc4ac91380a
-/
noncomputable def kelvinVoigtStepStrain (stress E η time : ℝ) : ℝ :=
  stress / E * (1 - Real.exp (-(time / (η / E))))

private theorem step_strain_even (stress E η : ℝ) (n : ℕ) :
    kelvinVoigtStepStrain stress E η (2 * n) =
      stress / E * (1 - Real.exp (-(2 / (η / E))) ^ n) := by
  unfold kelvinVoigtStepStrain
  rw [show -(2 * (n : ℝ) / (η / E)) = (n : ℝ) * -(2 / (η / E)) by ring, Real.exp_nat_mul]

/-- The two given creep readings uniquely determine the positive parameters in
kilopascals and seconds and fix the strain at six seconds.

Math Workspace anchor: h-fa0bdbc4ac91380a
-/
theorem kelvin_voigt_step_calibration :
    let modulus : ℝ := 20
    let viscosity : ℝ := 40 / Real.log 2
    0 < modulus ∧ 0 < viscosity ∧
    viscosity / modulus = 2 / Real.log 2 ∧
    kelvinVoigtStepStrain (6 / 25) modulus viscosity 2 = 3 / 500 ∧
    kelvinVoigtStepStrain (6 / 25) modulus viscosity 4 = 9 / 1000 ∧
    kelvinVoigtStepStrain (6 / 25) modulus viscosity 6 = 21 / 2000 ∧
    ∀ E η : ℝ, 0 < E → 0 < η →
      kelvinVoigtStepStrain (6 / 25) E η 2 = 3 / 500 →
      kelvinVoigtStepStrain (6 / 25) E η 4 = 9 / 1000 →
      E = modulus ∧ η = viscosity := by
  let logTwo := Real.log 2
  have hlog : 0 < logTwo := Real.log_pos (by norm_num)
  have hEstimate : Real.exp (-(2 / ((40 / logTwo) / 20))) = (1 : ℝ) / 2 := by
    rw [show -(2 / ((40 / logTwo) / 20)) = -logTwo by
      field_simp [hlog.ne']
      ring]
    rw [Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    norm_num
  refine ⟨by norm_num, div_pos (by norm_num) hlog, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [show Real.log 2 ≠ 0 from hlog.ne']
    ring
  · have h := step_strain_even (6 / 25) 20 (40 / logTwo) 1
    norm_num [hEstimate] at h ⊢
    exact h
  · have h := step_strain_even (6 / 25) 20 (40 / logTwo) 2
    norm_num [hEstimate] at h ⊢
    exact h
  · have h := step_strain_even (6 / 25) 20 (40 / logTwo) 3
    norm_num [hEstimate] at h ⊢
    exact h
  · intro E η hE hη ht₂ ht₄
    let B := (6 / 25 : ℝ) / E
    let r := Real.exp (-(2 / (η / E)))
    have eq₂ : B * (1 - r) = 3 / 500 := by
      have h := step_strain_even (6 / 25) E η 1
      norm_num at h
      rwa [h] at ht₂
    have eq₄ : B * (1 - r ^ 2) = 9 / 1000 := by
      have h := step_strain_even (6 / 25) E η 2
      norm_num at h
      rwa [h] at ht₄
    have hr : r = 1 / 2 := by
      have h : (3 / 500 : ℝ) * (1 + r) = 9 / 1000 := calc
        _ = (B * (1 - r)) * (1 + r) := by rw [eq₂]
        _ = B * (1 - r ^ 2) := by ring
        _ = _ := eq₄
      linarith
    have hB : B = 3 / 250 := by
      rw [hr] at eq₂
      linarith
    have hModulus : E = 20 := by
      have h := (div_eq_iff hE.ne').1 hB
      linarith
    have hExp : Real.exp (-(2 / (η / E))) = Real.exp (-logTwo) := by
      change r = _
      rw [hr, Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      norm_num
    have hRatio := Real.exp_injective hExp
    rw [hModulus] at hRatio
    refine ⟨hModulus, (eq_div_iff hlog.ne').2 ?_⟩
    field_simp [hη.ne'] at hRatio
    linarith

end MathLibrary.MathematicalRheology
