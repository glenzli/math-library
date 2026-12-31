import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace MathLibrary.MathematicalGeophysicalModels

/-- The potential-vorticity inversion factor for a Fourier wavevector. -/
noncomputable def topographicRossbyInversionFactor (deformation k ℓ : ℝ) : ℝ := k ^ 2 + ℓ ^ 2 + deformation

/-- The background potential-vorticity gradient of the topographic Rossby model. -/
noncomputable def topographicRossbyBackgroundGradient (deformation β U : ℝ) : ℝ := β + deformation * U

/-- The frequency of a free mode in the presence of the uniform background flow. -/
noncomputable def topographicRossbyFrequency (deformation β U k ℓ : ℝ) : ℝ :=
  k * (U - topographicRossbyBackgroundGradient deformation β U / topographicRossbyInversionFactor deformation k ℓ)

/-- The stationary Fourier-mode equation, with complex amplitudes taken in the
real-part convention for individual real waves. -/
def topographicRossbySteady (deformation β U r k ℓ : ℝ) (h ψ : ℂ) : Prop :=
  ((r : ℂ) + Complex.I * ↑(topographicRossbyFrequency deformation β U k ℓ)) * ψ =
    Complex.I * (k : ℂ) * (U : ℂ) * h / ↑(topographicRossbyInversionFactor deformation k ℓ)

/-- With the parameters of Exercise 17.1 the topography is exactly resonant.
The unique steady wave has magnitude 1/(7r) and phase advance π/2 relative to the cosine.

Math Workspace anchor: h-7efd8af746b8e78c
Math Workspace anchor: h-171c7e817bd0d11a
-/
theorem topographic_rossby_resonant_cosine (r : ℝ) (hr : 0 < r) :
    let coefficient := Complex.I / (↑(7 * r : ℝ) : ℂ)
    topographicRossbyInversionFactor 2 1 2 = 7 ∧
    topographicRossbyBackgroundGradient 2 5 1 = 7 ∧
    topographicRossbyFrequency 2 5 1 1 2 = 0 ∧
    (∀ a : ℂ, topographicRossbySteady 2 5 1 r 1 2 1 a ↔ a = coefficient) ∧
    ‖coefficient‖ = 1 / (7 * r) ∧
    (∀ x y : ℝ,
      let θ := x + 2 * y
      (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ ∧
      (coefficient * Complex.exp ((θ : ℂ) * Complex.I)).re = -Real.sin θ / (7 * r) ∧
      (coefficient * Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos (θ + Real.pi / 2) / (7 * r)) := by
  dsimp only
  have hμ : topographicRossbyInversionFactor 2 1 2 = 7 := by norm_num [topographicRossbyInversionFactor]
  have hB : topographicRossbyBackgroundGradient 2 5 1 = 7 := by norm_num [topographicRossbyBackgroundGradient]
  have hω : topographicRossbyFrequency 2 5 1 1 2 = 0 := by norm_num [topographicRossbyFrequency, hμ, hB]
  have h7r : 0 < 7 * r := by positivity
  refine ⟨hμ, hB, hω, ?_, ?_, ?_⟩
  · intro a
    unfold topographicRossbySteady
    rw [hω, hμ]
    push_cast
    simp only [mul_zero, add_zero, mul_one]
    rw [eq_div_iff (by exact_mod_cast h7r.ne' : (7 : ℂ) * r ≠ 0)]
    constructor
    · intro h
      field_simp at h
      linear_combination h
    · intro h
      field_simp
      linear_combination h
  · rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h7r]
  · intro x y
    let θ := x + 2 * y
    change (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ ∧
      ((Complex.I / (↑(7 * r : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re =
        -Real.sin θ / (7 * r) ∧
      ((Complex.I / (↑(7 * r : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re =
        Real.cos (θ + Real.pi / 2) / (7 * r)
    have hpart :
        ((Complex.I / (↑(7 * r : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re =
          -Real.sin θ / (7 * r) := by
      have hcoeff : Complex.I / (↑(7 * r : ℝ) : ℂ) = (↑(1 / (7 * r) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_div, Complex.ofReal_one, one_div, div_eq_mul_inv, mul_comm]
      rw [hcoeff, mul_assoc]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_sub, sub_zero, Complex.exp_ofReal_mul_I_im]
      ring
    exact ⟨Complex.exp_ofReal_mul_I_re θ, hpart, by simpa only [Real.cos_add_pi_div_two] using hpart⟩

end MathLibrary.MathematicalGeophysicalModels
