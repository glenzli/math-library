import MathLibrary.MathematicalGeophysicalModels.TopographicRossbyLattice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field

namespace MathLibrary.MathematicalGeophysicalModels

open Filter Set
open scoped Topology

/-- The coefficient on the left side of the forced modal evolution equation. -/
noncomputable def topographicRossbyModeRate (deformation β U r k ℓ : ℝ) : ℂ :=
  (r : ℂ) + Complex.I * ↑(topographicRossbyFrequency deformation β U k ℓ)

/-- The Fourier forcing from a stationary topographic coefficient. -/
noncomputable def topographicRossbyModeDrive (deformation U k ℓ : ℝ) (h : ℂ) : ℂ :=
  Complex.I * (k : ℂ) * (U : ℂ) * h / ↑(topographicRossbyInversionFactor deformation k ℓ)

/-- The unique response at nonzero complex rate, with its exact deviation from the
steady coefficient. The real part of the rate determines the decay of that deviation. -/
theorem topographic_rossby_constant_rate_evolution (c p w₀ : ℂ) (hc : c ≠ 0) :
    let steady := p / c
    let w := fun t : ℝ => steady + Complex.exp (-c * (t : ℂ)) * (w₀ - steady)
    w 0 = w₀ ∧
    (∀ t : ℝ, HasDerivAt w (p - c * w t) t) ∧
    (∀ t : ℝ, ‖w t - steady‖ = Real.exp (-c.re * t) * ‖w₀ - steady‖) ∧
    (∀ (v : ℝ → ℂ), v 0 = w₀ → ContinuousOn v (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v (p - c * v t) (Ici t) t) → EqOn v w (Ici 0)) := by
  let steady := p / c
  let w := fun t : ℝ => steady + Complex.exp (-c * (t : ℂ)) * (w₀ - steady)
  have hsteady : c * steady = p := by
    dsimp only [steady]
    field_simp [hc]
  have w_init : w 0 = w₀ := by simp [w]
  have expDeriv (z : ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ))) (z * Complex.exp (z * (t : ℂ))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul z).cexp
  have dw (t : ℝ) : HasDerivAt w (p - c * w t) t := by
    convert (((expDeriv (-c) t).mul_const (w₀ - steady)).const_add steady) using 1
    dsimp only [w]
    linear_combination -hsteady
  refine ⟨w_init, dw, ?_, ?_⟩
  · intro t
    dsimp only [w]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_exp]
    simp [Complex.mul_re, Complex.neg_re]
  · intro v hv0 hvCont hvEq
    let factor := fun s : ℝ => Complex.exp (c * (s : ℂ))
    let d := fun s : ℝ => factor s * (v s - w s)
    have hfac : Continuous factor := by dsimp [factor]; fun_prop
    have hcw : Continuous w := continuous_iff_continuousAt.mpr (fun t => (dw t).continuousAt)
    have hcont : ContinuousOn d (Ici 0) := hfac.continuousOn.mul (hvCont.sub hcw.continuousOn)
    have hzero (s : ℝ) (hs : s ∈ Ici 0) : HasDerivWithinAt d 0 (Ici s) s := by
      convert (expDeriv c s).hasDerivWithinAt.mul ((hvEq s hs).sub (dw s).hasDerivWithinAt) using 1
      simp only [Pi.sub_apply]
      ring
    intro t ht
    have hcon := constant_of_has_deriv_right_zero (hcont.mono (fun _ hs => hs.1))
      (fun s hs => hzero s hs.1) t (right_mem_Icc.mpr ht)
    have hcancel : factor t * (v t - w t) = 0 := by simpa [d, hv0, w_init] using hcon
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (Complex.exp_ne_zero _))

/-- The stationary coefficient with positive damping is unique, and deviations
from it follow the damped homogeneous evolution.

Math Workspace anchor: h-f144d577164e34ac
-/
theorem topographic_rossby_damped_evolution (deformation β U r k ℓ : ℝ) (h w₀ : ℂ) (hr : 0 < r) :
    let μ := topographicRossbyInversionFactor deformation k ℓ
    let c := topographicRossbyModeRate deformation β U r k ℓ
    let p := topographicRossbyModeDrive deformation U k ℓ h
    let steady := Complex.I * (k : ℂ) * (U : ℂ) * h / ((μ : ℂ) * c)
    let w := fun t : ℝ => steady + Complex.exp (-c * (t : ℂ)) * (w₀ - steady)
    (∀ a, topographicRossbySteady deformation β U r k ℓ h a ↔ a = steady) ∧
    w 0 = w₀ ∧
    (∀ t : ℝ, HasDerivAt w (p - c * w t) t) ∧
    (∀ t : ℝ, ‖w t - steady‖ = Real.exp (-r * t) * ‖w₀ - steady‖) ∧
    Tendsto w atTop (𝓝 steady) ∧
    (∀ (v : ℝ → ℂ), v 0 = w₀ → ContinuousOn v (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v (p - c * v t) (Ici t) t) → EqOn v w (Ici 0)) := by
  dsimp only
  let c := topographicRossbyModeRate deformation β U r k ℓ
  let p := topographicRossbyModeDrive deformation U k ℓ h
  have hcre : c.re = r := by
    simp [c, topographicRossbyModeRate, Complex.add_re, Complex.mul_re]
  have hc : c ≠ 0 := by
    intro hz
    exact hr.ne' (by simpa [hz] using hcre.symm)
  have hsol := topographic_rossby_constant_rate_evolution c p w₀ hc
  dsimp only at hsol
  have hsteady : p / c =
      Complex.I * (k : ℂ) * (U : ℂ) * h / ((topographicRossbyInversionFactor deformation k ℓ : ℂ) * c) := by
    unfold p topographicRossbyModeDrive
    rw [div_div]
  refine ⟨fun a => ?_, ?_⟩
  · change c * a = p ↔ _
    rw [← hsteady, eq_div_iff hc, mul_comm a c]
  · rw [hsteady, hcre] at hsol
    obtain ⟨hinit, hODE, hnorm, huniq⟩ := hsol
    refine ⟨hinit, hODE, hnorm, ?_, huniq⟩
    have hexp : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let a := Complex.I * (k : ℂ) * (U : ℂ) * h / ((topographicRossbyInversionFactor deformation k ℓ : ℂ) * c)
    have hlimit : Tendsto (fun t : ℝ => Real.exp (-r * t) * ‖w₀ - a‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hexp.mul (tendsto_const_nhds (x := ‖w₀ - a‖))
    exact hlimit.congr (fun t => (hnorm t).symm)

/-- With zero damping at a stationary resonance, nonzero topography gives nonzero
constant forcing, so no steady response exists and the time-dependent deviation is linear.

Math Workspace anchor: h-f144d577164e34ac
-/
theorem topographic_rossby_undamped_resonance (deformation β U k ℓ : ℝ) (h w₀ : ℂ)
    (hdeformation : 0 ≤ deformation) (hU : 0 < U) (hk : k ≠ 0)
    (hω : topographicRossbyFrequency deformation β U k ℓ = 0) (hh : h ≠ 0) :
    let p := topographicRossbyModeDrive deformation U k ℓ h
    let w := fun t : ℝ => w₀ + (t : ℂ) * p
    p ≠ 0 ∧
    (¬ ∃ a, topographicRossbySteady deformation β U 0 k ℓ h a) ∧
    w 0 = w₀ ∧ (∀ t : ℝ, HasDerivAt w p t) ∧
    (∀ t : ℝ, ‖w t - w₀‖ = |t| * ‖p‖) ∧
    (∀ (v : ℝ → ℂ), v 0 = w₀ → ContinuousOn v (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v p (Ici t) t) → EqOn v w (Ici 0)) := by
  let p := topographicRossbyModeDrive deformation U k ℓ h
  let w := fun t : ℝ => w₀ + (t : ℂ) * p
  have hμ : 0 < topographicRossbyInversionFactor deformation k ℓ := by
    unfold topographicRossbyInversionFactor
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (sq_nonneg ℓ))
      hdeformation
  have hp : p ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hk)) (Complex.ofReal_ne_zero.mpr hU.ne')) hh)
      (Complex.ofReal_ne_zero.mpr hμ.ne')
  have hw0 : w 0 = w₀ := by simp [w]
  have hw (t : ℝ) : HasDerivAt w p t := by
    simpa only [w, Complex.ofReal_one, one_mul] using
      ((((hasDerivAt_id t).ofReal_comp).mul_const p).const_add w₀)
  refine ⟨hp, ?_, hw0, hw, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hsteady : ((0 : ℂ) + Complex.I * ↑(topographicRossbyFrequency deformation β U k ℓ)) * a = p := ha
    exact hp (by simpa [hω] using hsteady.symm)
  · intro t
    simp [Complex.norm_real, Real.norm_eq_abs]
  · intro v hv0 hvCont hvDeriv t ht
    have hwCont : Continuous w := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
    exact eq_of_has_deriv_right_eq (fun s hs => hvDeriv s hs.1)
      (fun s _ => (hw s).hasDerivWithinAt) (hvCont.mono (fun _ hs => hs.1)) hwCont.continuousOn
      (hv0.trans hw0.symm) t (right_mem_Icc.mpr ht)

/-- At nonzero frequency and zero damping, the steady coefficient exists but the
 deviation of a general solution from it has constant magnitude.

Math Workspace anchor: h-f144d577164e34ac
-/
theorem topographic_rossby_undamped_nonresonance (deformation β U k ℓ : ℝ) (h w₀ : ℂ)
    (hω : topographicRossbyFrequency deformation β U k ℓ ≠ 0) :
    let μ := topographicRossbyInversionFactor deformation k ℓ
    let ω := topographicRossbyFrequency deformation β U k ℓ
    let c := topographicRossbyModeRate deformation β U 0 k ℓ
    let p := topographicRossbyModeDrive deformation U k ℓ h
    let steady := (k : ℂ) * (U : ℂ) * h / ((μ : ℂ) * (ω : ℂ))
    let w := fun t : ℝ => steady + Complex.exp (-c * (t : ℂ)) * (w₀ - steady)
    (∀ a, topographicRossbySteady deformation β U 0 k ℓ h a ↔ a = steady) ∧
    w 0 = w₀ ∧
    (∀ t : ℝ, HasDerivAt w (p - c * w t) t) ∧
    (∀ t : ℝ, ‖w t - steady‖ = ‖w₀ - steady‖) ∧
    (∀ (v : ℝ → ℂ), v 0 = w₀ → ContinuousOn v (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v (p - c * v t) (Ici t) t) → EqOn v w (Ici 0)) := by
  dsimp only
  let μ := topographicRossbyInversionFactor deformation k ℓ
  let ω := topographicRossbyFrequency deformation β U k ℓ
  let c := topographicRossbyModeRate deformation β U 0 k ℓ
  let p := topographicRossbyModeDrive deformation U k ℓ h
  let numerator := (k : ℂ) * (U : ℂ) * h
  have hc0 : c = Complex.I * (ω : ℂ) := by simp [c, ω, topographicRossbyModeRate]
  have hcre : c.re = 0 := by simp [hc0, Complex.mul_re]
  have hc : c ≠ 0 := hc0.symm ▸ mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hsteady : p / c = numerator / ((μ : ℂ) * (ω : ℂ)) := by
    change (Complex.I * (k : ℂ) * (U : ℂ) * h / (μ : ℂ)) / c = _
    rw [hc0, div_div, show (μ : ℂ) * (Complex.I * (ω : ℂ)) = Complex.I * ((μ : ℂ) * (ω : ℂ)) by ring,
      show Complex.I * (k : ℂ) * (U : ℂ) * h = Complex.I * numerator by dsimp [numerator]; ring,
      mul_div_mul_left _ _ Complex.I_ne_zero]
  have hsol := topographic_rossby_constant_rate_evolution c p w₀ hc
  dsimp only at hsol
  refine ⟨fun a => ?_, ?_⟩
  · change c * a = p ↔ a = numerator / ((μ : ℂ) * (ω : ℂ))
    rw [← hsteady, eq_div_iff hc, mul_comm a c]
  · rw [hsteady, hcre] at hsol
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hsol

end MathLibrary.MathematicalGeophysicalModels
