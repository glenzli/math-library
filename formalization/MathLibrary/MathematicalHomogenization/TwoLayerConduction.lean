import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective readouts for two scalar layers

The two coordinates record the normal and tangential components. The layer
gradient uses the constant normal-flux formula (2.3), with the minus sign
inserted when converting to the physical heat flux.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- Arithmetic conductivity of a layer of fraction `f` followed by its complement. -/
def layerArithmetic (b c f : ℝ) : ℝ :=
  f * b + (1 - f) * c

/-- The reciprocal of the thickness-weighted resistance. -/
def layerHarmonic (b c f : ℝ) : ℝ :=
  (f / b + (1 - f) / c)⁻¹

/-- The effective tensor in coordinates normal and tangent to the layers. -/
def layerTensor (H M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![H, M]

/-- The temperature gradient inside a layer of conductivity `a`. -/
def layerGradient (H a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (H * p.1 / a, p.2)

/-- Physical heat flux from the layer's gradient. -/
def layerFlux (a : ℝ) (g : ℝ × ℝ) : ℝ × ℝ :=
  (-a * g.1, -a * g.2)

/-- Average the two physical fluxes with their layer thicknesses. -/
def averageLayerFlux (f : ℝ) (q₁ q₂ : ℝ × ℝ) : ℝ × ℝ :=
  (f * q₁.1 + (1 - f) * q₂.1, f * q₁.2 + (1 - f) * q₂.2)

/-- Example 2.5. Both directional experiments on the equal-thickness cell.
Math Workspace anchor: h-d580e9432011fee0 -/
theorem equal_thickness_directional_fluxes :
    let H := layerHarmonic 1 4 (1 / 2)
    let M := layerArithmetic 1 4 (1 / 2)
    let g₁ := layerGradient H 1 (1, 0)
    let g₂ := layerGradient H 4 (1, 0)
    let s₁ := layerGradient H 1 (0, 1)
    let s₂ := layerGradient H 4 (0, 1)
    H = 8 / 5 ∧ M = 5 / 2 ∧
    g₁ = (8 / 5, 0) ∧ g₂ = (2 / 5, 0) ∧
    g₁.1 / 2 = 4 / 5 ∧ g₂.1 / 2 = 1 / 5 ∧
    g₁.1 / 2 + g₂.1 / 2 = 1 ∧
    layerFlux 1 g₁ = (-8 / 5, 0) ∧ layerFlux 4 g₂ = (-8 / 5, 0) ∧
    averageLayerFlux (1 / 2) (layerFlux 1 g₁) (layerFlux 4 g₂) = (-8 / 5, 0) ∧
    s₁ = (0, 1) ∧ s₂ = (0, 1) ∧
    layerFlux 1 s₁ = (0, -1) ∧ layerFlux 4 s₂ = (0, -4) ∧
    averageLayerFlux (1 / 2) (layerFlux 1 s₁) (layerFlux 4 s₂) = (0, -5 / 2) := by
  norm_num [layerHarmonic, layerArithmetic, layerGradient, layerFlux, averageLayerFlux]

/-- Exercise 2.1. The full flux calculation for thicknesses one third and two thirds.
Math Workspace anchor: h-41d1fc99932aa575 -/
theorem oblique_gradient_two_layers :
    let H := layerHarmonic 2 8 (1 / 3)
    let M := layerArithmetic 2 8 (1 / 3)
    let p : ℝ × ℝ := (1, 2)
    let g₁ := layerGradient H 2 p
    let g₂ := layerGradient H 8 p
    let q₁ := layerFlux 2 g₁
    let q₂ := layerFlux 8 g₂
    let q := averageLayerFlux (1 / 3) q₁ q₂
    H = 4 ∧ M = 6 ∧ layerTensor H M = Matrix.diagonal ![(4 : ℝ), 6] ∧
    g₁ = (2, 2) ∧ g₂ = (1 / 2, 2) ∧ q₁ = (-4, -4) ∧ q₂ = (-4, -16) ∧
    q₁.1 = q₂.1 ∧ q₁.2 ≠ q₂.2 ∧ q = (-4, -12) ∧
    ¬ ∃ k : ℝ, q = k • p := by
  have notCollinear : ¬ ∃ k : ℝ, ((-4, -12) : ℝ × ℝ) = k • ((1, 2) : ℝ × ℝ) := by
    rintro ⟨k, h⟩
    have h₁ : -4 = k * 1 := congrArg Prod.fst h
    have h₂ : -12 = k * 2 := congrArg Prod.snd h
    linarith
  norm_num [layerHarmonic, layerArithmetic, layerTensor, layerGradient, layerFlux,
    averageLayerFlux, notCollinear]

private theorem layer_ratio_formula {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (f : ℝ) :
    layerArithmetic b c f / layerHarmonic b c f =
      1 + f * (1 - f) * ((c - b) ^ 2 / (b * c)) := by
  rw [layerArithmetic, layerHarmonic, div_inv_eq_mul]
  field_simp
  ring

/-- Exercise 2.2. The exact anisotropy ratio, its sharp maximum, and both equality loci.
Math Workspace anchor: h-b15039d135ec9f1c -/
theorem two_layer_anisotropy {b c f : ℝ} (hb : 0 < b) (hbc : b ≤ c)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1) :
    let ratio := fun x => layerArithmetic b c x / layerHarmonic b c x
    0 < layerHarmonic b c f ∧
    ratio f = 1 + f * (1 - f) * ((c - b) ^ 2 / (b * c)) ∧
    ratio (1 / 2) = (b + c) ^ 2 / (4 * b * c) ∧
    1 ≤ ratio f ∧
    ratio f ≤ (b + c) ^ 2 / (4 * b * c) ∧
    (ratio f = (b + c) ^ 2 / (4 * b * c) ↔ b = c ∨ f = 1 / 2) ∧
    (ratio f = 1 ↔ b = c ∨ f = 0 ∨ f = 1) := by
  dsimp only
  have hc := hb.trans_le hbc
  have hb' := ne_of_gt hb
  have hc' := ne_of_gt hc
  have hresistance : 0 < f / b + (1 - f) / c := by
    rcases hf₀.eq_or_lt with hf | hf
    · simpa [← hf, one_div] using inv_pos.mpr hc
    · exact add_pos_of_pos_of_nonneg (div_pos hf hb) (div_nonneg (sub_nonneg.mpr hf₁) hc.le)
  have hH : 0 < layerHarmonic b c f := inv_pos.mpr hresistance
  have maximum :
      1 + 1 / 4 * ((c - b) ^ 2 / (b * c)) = (b + c) ^ 2 / (4 * b * c) := by
    field_simp
    ring
  have gap :
      (b + c) ^ 2 / (4 * b * c) - layerArithmetic b c f / layerHarmonic b c f =
        (f - 1 / 2) ^ 2 * ((c - b) ^ 2 / (b * c)) := by
    rw [layer_ratio_formula hb' hc', ← maximum]
    ring
  refine ⟨hH, layer_ratio_formula hb' hc' f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [layer_ratio_formula hb' hc', ← maximum]
    ring
  · rw [layer_ratio_formula hb' hc']
    have hweight := mul_nonneg hf₀ (sub_nonneg.mpr hf₁)
    exact le_add_of_nonneg_right
      (mul_nonneg hweight (div_nonneg (sq_nonneg _) (mul_pos hb hc).le))
  · apply sub_nonneg.mp
    rw [gap]
    positivity
  · constructor
    · intro heq
      have hz : (f - 1 / 2) ^ 2 * ((c - b) ^ 2 / (b * c)) = 0 := by
        rw [← gap, heq, sub_self]
      rcases mul_eq_zero.mp hz with hf | hcontrast
      · exact Or.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hf))
      · have hcontrast' : (c - b) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hcontrast).resolve_right (mul_ne_zero hb' hc')
        exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcontrast')).symm
    · intro h
      symm
      apply sub_eq_zero.mp
      rw [gap]
      rcases h with rfl | rfl <;> ring
  · rw [layer_ratio_formula hb' hc']
    constructor
    · intro h
      have hz : f * (1 - f) * ((c - b) ^ 2 / (b * c)) = 0 := by linarith
      rcases mul_eq_zero.mp hz with hw | hcontrast
      · rcases mul_eq_zero.mp hw with hf | hf
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr (sub_eq_zero.mp hf).symm)
      · have hcontrast' : (c - b) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hcontrast).resolve_right (mul_ne_zero hb' hc')
        exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcontrast')).symm
    · rintro (rfl | rfl | rfl) <;> ring

end

end MathLibrary.MathematicalHomogenization
