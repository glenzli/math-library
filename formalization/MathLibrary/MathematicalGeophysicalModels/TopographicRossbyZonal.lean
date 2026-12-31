import MathLibrary.MathematicalGeophysicalModels.TopographicRossbyCosine
import MathLibrary.MathematicalGeophysicalModels.HalfSpaceReboundLoading
import Mathlib.Order.Filter.AtTopBot.Field

namespace MathLibrary.MathematicalGeophysicalModels

open Filter Set
open scoped Topology

/-- A nonzero Fourier mode of topography varying only across the flow has zero frequency
and zero forcing. Its response is pure damping, with no driven resonance.

Math Workspace anchor: h-4477fa91e6724134
Math Workspace anchor: h-40c3ccfe6b21496a
-/
theorem topographic_rossby_zero_along_flow_response (deformation β U r ℓ : ℝ) (h w₀ : ℂ)
    (hdeformation : 0 ≤ deformation) (hℓ : ℓ ≠ 0) (hr : 0 ≤ r) :
    let w := fun t : ℝ => (↑(Real.exp (-r * t)) : ℂ) * w₀
    0 < topographicRossbyInversionFactor deformation 0 ℓ ∧
    topographicRossbyFrequency deformation β U 0 ℓ = 0 ∧
    Complex.I * (0 : ℂ) * (U : ℂ) * h / ↑(topographicRossbyInversionFactor deformation 0 ℓ) = 0 ∧
    w 0 = w₀ ∧
    (∀ t : ℝ, HasDerivAt w (-(r : ℂ) * w t) t) ∧
    (∀ v : ℝ → ℂ, v 0 = w₀ → ContinuousOn v (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v (-(r : ℂ) * v t) (Ici t) t) → EqOn v w (Ici 0)) ∧
    (w₀ = 0 → w = fun _ => 0) ∧
    ((r = 0 ∧ w = fun _ => w₀) ∨ (0 < r ∧ Tendsto w atTop (𝓝 0))) := by
  dsimp only
  let w := fun t : ℝ => (↑(Real.exp (-r * t)) : ℂ) * w₀
  change 0 < topographicRossbyInversionFactor deformation 0 ℓ ∧
    topographicRossbyFrequency deformation β U 0 ℓ = 0 ∧
    Complex.I * (0 : ℂ) * (U : ℂ) * h / ↑(topographicRossbyInversionFactor deformation 0 ℓ) = 0 ∧
    w 0 = w₀ ∧
    (∀ t : ℝ, HasDerivAt w (-(r : ℂ) * w t) t) ∧
    (∀ v : ℝ → ℂ, v 0 = w₀ → ContinuousOn v (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v (-(r : ℂ) * v t) (Ici t) t) → EqOn v w (Ici 0)) ∧
    (w₀ = 0 → w = fun _ => 0) ∧
    ((r = 0 ∧ w = fun _ => w₀) ∨ (0 < r ∧ Tendsto w atTop (𝓝 0)))
  have hμ : 0 < topographicRossbyInversionFactor deformation 0 ℓ := by
    simpa [topographicRossbyInversionFactor] using
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hℓ) hdeformation
  refine ⟨hμ, by simp [topographicRossbyFrequency], by simp, by simp [w], ?_, ?_, ?_, ?_⟩
  · intro t
    have hd := (((hasDerivAt_id t).const_mul (-r)).exp.ofReal_comp).mul_const w₀
    simpa only [w, mul_one, Complex.ofReal_mul, Complex.ofReal_neg, mul_left_comm, mul_assoc] using hd
  · intro v hv₀ hvcont hvODE t ht
    have hODE (x : ℝ) (hx : x ∈ Ico 0 t) :
        HasDerivWithinAt v ((r : ℂ) * (0 - v x)) (Ici x) x := by
      simpa only [zero_sub, mul_neg, neg_mul] using hvODE x (mem_Ici.mpr hx.1)
    have hsegment := halfSpace_const_load_segment r 0 t 0 v (hvcont.mono (fun _ hx => hx.1))
      hODE t (right_mem_Icc.mpr ht)
    simpa [w, hv₀] using hsegment
  · intro hz
    simp [w, hz]
  · rcases hr.eq_or_lt with hz | hp
    · have hz' := hz.symm
      exact Or.inl ⟨hz', by simp [w, hz']⟩
    · refine Or.inr ⟨hp, ?_⟩
      have harg : Tendsto (fun t : ℝ => -r * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp)
      have hexp : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp harg
      have hreal : Tendsto (fun t : ℝ => (↑(Real.exp (-r * t)) : ℂ)) atTop (𝓝 0) := by
        simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hexp
      simpa [w] using hreal.mul (tendsto_const_nhds (x := w₀))

end MathLibrary.MathematicalGeophysicalModels
