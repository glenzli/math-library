import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Initial-slope calibration for two Kelvin–Voigt branches -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped Topology

/-- Creep compliance for retardation times one and four, with the spring
compliance and the two branch compliances as coefficients.

Math Workspace anchor: h-1d2832fb195467dd
-/
noncomputable def twoKelvinCreep (w₀ w₁ w₂ t : ℝ) : ℝ :=
  w₀ + w₁ * (1 - Real.exp (-t)) + w₂ * (1 - Real.exp (-(t / 4)))

/-- The instantaneous value, terminal limit and right derivative of the
two-branch creep compliance.

Math Workspace anchor: h-1d2832fb195467dd
-/
theorem two_kelvin_creep_readouts (w₀ w₁ w₂ : ℝ) :
    twoKelvinCreep w₀ w₁ w₂ 0 = w₀ ∧
    Tendsto (twoKelvinCreep w₀ w₁ w₂) atTop (𝓝 (w₀ + w₁ + w₂)) ∧
    derivWithin (twoKelvinCreep w₀ w₁ w₂) (Ici 0) 0 = w₁ + w₂ / 4 := by
  refine ⟨by simp [twoKelvinCreep], ?_, ?_⟩
  · have hFast : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hScale : Tendsto (fun t : ℝ => t / 4) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) tendsto_id
    have hSlow : Tendsto (fun t : ℝ => Real.exp (-(t / 4))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hScale)
    have h₀ : Tendsto (fun _ : ℝ => w₀) atTop (𝓝 w₀) := tendsto_const_nhds
    have h₁ : Tendsto (fun t : ℝ => w₁ * (1 - Real.exp (-t))) atTop (𝓝 (w₁ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hFast)
    have h₂ : Tendsto (fun t : ℝ => w₂ * (1 - Real.exp (-(t / 4)))) atTop (𝓝 (w₂ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hSlow)
    simpa [twoKelvinCreep] using (h₀.add h₁).add h₂
  · have h₁ : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
    have h₂ : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(t / 4))) (1 / 4) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const 4).neg.exp).const_sub 1
    have h : HasDerivAt (twoKelvinCreep w₀ w₁ w₂) (w₁ + w₂ / 4) 0 := by
      simpa [twoKelvinCreep, div_eq_mul_inv] using
        ((hasDerivAt_const (0 : ℝ) w₀).add (h₁.const_mul w₁)).add (h₂.const_mul w₂)
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- The three specified creep readings uniquely determine the positive
moduli and viscosities at the prescribed retardation times.

Math Workspace anchor: h-1d2832fb195467dd
-/
theorem kelvin_creep_calibration {E₀ E₁ E₂ η₁ η₂ : ℝ}
    (_h₀ : 0 < E₀) (h₁ : 0 < E₁) (h₂ : 0 < E₂)
    (hη₁ : η₁ / E₁ = 1) (hη₂ : η₂ / E₂ = 4) :
    let J := twoKelvinCreep (1 / E₀) (1 / E₁) (1 / E₂)
    (J 0 = 1 / 8 ∧ Tendsto J atTop (𝓝 (5 / 8)) ∧ derivWithin J (Ici 0) 0 = 1 / 4) ↔
      E₀ = 8 ∧ E₁ = 6 ∧ η₁ = 6 ∧ E₂ = 3 ∧ η₂ = 12 := by
  dsimp
  constructor
  · rintro ⟨hStart, hEnd, hSlope⟩
    obtain ⟨hStart', hEnd', hSlope'⟩ := two_kelvin_creep_readouts (1 / E₀) (1 / E₁) (1 / E₂)
    have hSpring := hStart'.symm.trans hStart
    have hTerminal := tendsto_nhds_unique hEnd' hEnd
    have hDerivative := hSlope'.symm.trans hSlope
    have hWeight₁ : 1 / E₁ = 1 / 6 := by linarith
    have hWeight₂ : 1 / E₂ = 1 / 3 := by linarith
    have hE₀ : E₀ = 8 := inv_injective (by simpa only [one_div] using hSpring)
    have hE₁ : E₁ = 6 := inv_injective (by simpa only [one_div] using hWeight₁)
    have hE₂ : E₂ = 3 := inv_injective (by simpa only [one_div] using hWeight₂)
    have hViscosity₁ := (div_eq_iff h₁.ne').mp hη₁
    have hViscosity₂ := (div_eq_iff h₂.ne').mp hη₂
    exact ⟨hE₀, hE₁, by linarith, hE₂, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h := two_kelvin_creep_readouts (1 / 8) (1 / 6) (1 / 3)
    norm_num at h
    exact h

/-- With the initial and terminal compliances fixed, the physically feasible
right slopes form exactly the stated open interval.

Math Workspace anchor: h-1d2832fb195467dd
-/
theorem kelvin_creep_feasible_slopes (b : ℝ) :
    (∃ E₁ E₂ : ℝ, 0 < E₁ ∧ 0 < E₂ ∧
      Tendsto (twoKelvinCreep (1 / 8) (1 / E₁) (1 / E₂)) atTop (𝓝 (5 / 8)) ∧
      derivWithin (twoKelvinCreep (1 / 8) (1 / E₁) (1 / E₂)) (Ici 0) 0 = b) ↔
    b ∈ Ioo (1 / 8) (1 / 2) := by
  constructor
  · rintro ⟨E₁, E₂, hE₁, hE₂, hEnd, hDerivative⟩
    obtain ⟨_, hEnd', hDerivative'⟩ := two_kelvin_creep_readouts (1 / 8) (1 / E₁) (1 / E₂)
    have hSum := tendsto_nhds_unique hEnd' hEnd
    have hSlope := hDerivative'.symm.trans hDerivative
    have hW₁ : 0 < 1 / E₁ := one_div_pos.mpr hE₁
    have hW₂ : 0 < 1 / E₂ := one_div_pos.mpr hE₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    let w₁ := (4 / 3 : ℝ) * (b - 1 / 8)
    let w₂ := 1 / 2 - w₁
    have hW₁ : 0 < w₁ := by dsimp [w₁]; linarith
    have hW₂ : 0 < w₂ := by dsimp [w₂, w₁]; linarith
    obtain ⟨_, hEnd, hDerivative⟩ := two_kelvin_creep_readouts (1 / 8) w₁ w₂
    have hLimit : (1 / 8 : ℝ) + w₁ + w₂ = 5 / 8 := by dsimp [w₂]; ring
    have hSlope : w₁ + w₂ / 4 = b := by dsimp [w₂, w₁]; ring
    refine ⟨1 / w₁, 1 / w₂, one_div_pos.mpr hW₁, one_div_pos.mpr hW₂, ?_, ?_⟩
    · simpa only [one_div_one_div, hLimit] using hEnd
    · simpa only [one_div_one_div, hSlope] using hDerivative

/-- Each endpoint of the slope interval corresponds to removal of one branch.

Math Workspace anchor: h-1d2832fb195467dd
-/
theorem kelvin_creep_endpoint_weights {w₁ w₂ : ℝ} (h : w₁ + w₂ = 1 / 2) :
    (w₁ + w₂ / 4 = 1 / 8 ↔ w₁ = 0) ∧ (w₁ + w₂ / 4 = 1 / 2 ↔ w₂ = 0) := by
  exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
    ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

end MathLibrary.MathematicalRheology
