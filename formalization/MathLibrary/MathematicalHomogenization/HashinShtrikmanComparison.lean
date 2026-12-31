import MathLibrary.MathematicalHomogenization.TwoLayerConduction
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The endpoints of the two-phase Hashin–Shtrikman trace interval -/

set_option autoImplicit false

open scoped Matrix

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- Lower endpoint of (16.4), where `f` is the volume fraction of the lower phase. -/
def hashinShtrikmanLower (d : ℕ) (b c f : ℝ) : ℝ :=
  b + (1 - f) / ((c - b)⁻¹ + f / ((d : ℝ) * b))

/-- Upper endpoint of (16.4), where `f` is the volume fraction of the lower phase. -/
def hashinShtrikmanUpper (d : ℕ) (b c f : ℝ) : ℝ :=
  c - f / ((c - b)⁻¹ - (1 - f) / ((d : ℝ) * c))

/-- Exercise 16.3. Both endpoints and both comparison means in the three-dimensional
example. A trace satisfying (16.4) lies between the stated rational endpoints.
Math Workspace anchor: h-73b7f5b18115fe67 -/
theorem hashin_shtrikman_three_dimensional_example :
    hashinShtrikmanLower 3 1 5 (3 / 4) = 3 / 2 ∧
    hashinShtrikmanUpper 3 1 5 (3 / 4) = 25 / 14 ∧
    layerHarmonic 1 5 (3 / 4) = 5 / 4 ∧ layerArithmetic 1 5 (3 / 4) = 2 ∧
    (∀ m : ℝ, hashinShtrikmanLower 3 1 5 (3 / 4) ≤ m ∧
      m ≤ hashinShtrikmanUpper 3 1 5 (3 / 4) ↔ 3 / 2 ≤ m ∧ m ≤ 25 / 14) ∧
    (5 / 4 : ℝ) < 3 / 2 ∧ (25 / 14 : ℝ) < 2 := by
  norm_num [hashinShtrikmanLower, hashinShtrikmanUpper, layerHarmonic, layerArithmetic]

/-- Exercise 16.4. The one-dimensional endpoints both equal the harmonic mean,
including pure phases. In higher dimensions the improvements over the harmonic
and arithmetic endpoints are strict when the two fractions are positive.
Math Workspace anchor: h-f55f56cd849dbe0a -/
theorem hashin_shtrikman_endpoints_vs_layer_means {b c f : ℝ} (hb : 0 < b) (hbc : b < c)
    (hf₀ : 0 ≤ f) :
    hashinShtrikmanLower 1 b c f = layerHarmonic b c f ∧
    hashinShtrikmanUpper 1 b c f = layerHarmonic b c f ∧
    ∀ d : ℕ, 1 < d → 0 < f → f < 1 →
      layerHarmonic b c f < hashinShtrikmanLower d b c f ∧
      hashinShtrikmanUpper d b c f < layerArithmetic b c f := by
  have hc := hb.trans hbc
  have hΔ : 0 < c - b := sub_pos.mpr hbc
  let s := b + f * (c - b)
  have hs : 0 < s := add_pos_of_pos_of_nonneg hb (mul_nonneg hf₀ hΔ.le)
  have hH : layerHarmonic b c f = b * c / s := by
    rw [layerHarmonic, show f / b + (1 - f) / c = s / (b * c) by
      dsimp [s]
      field_simp [hb.ne', hc.ne']
      ring, inv_div]
  have hdenLower : (c - b)⁻¹ + f / b = s / (b * (c - b)) := by
    dsimp [s]
    field_simp [hb.ne', hΔ.ne']
  have hdenUpper : (c - b)⁻¹ - (1 - f) / c = s / (c * (c - b)) := by
    dsimp [s]
    field_simp [hc.ne', hΔ.ne']
    ring
  have hL₁ : hashinShtrikmanLower 1 b c f = layerHarmonic b c f := by
    rw [hashinShtrikmanLower, Nat.cast_one, one_mul, hdenLower, hH]
    field_simp [hb.ne', hΔ.ne', hs.ne']
    dsimp [s]
    ring
  have hU₁ : hashinShtrikmanUpper 1 b c f = layerHarmonic b c f := by
    rw [hashinShtrikmanUpper, Nat.cast_one, one_mul, hdenUpper, hH]
    field_simp [hc.ne', hΔ.ne', hs.ne']
    dsimp [s]
    ring
  refine ⟨hL₁, hU₁, ?_⟩
  intro d hd hf hfOne
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hdb : b < (d : ℝ) * b := by
    simpa using mul_lt_mul_of_pos_right hd' hb
  have hdc : c < (d : ℝ) * c := by
    simpa using mul_lt_mul_of_pos_right hd' hc
  have hposf : 0 < 1 - f := sub_pos.mpr hfOne
  constructor
  · rw [← hL₁, hashinShtrikmanLower, hashinShtrikmanLower, Nat.cast_one, one_mul]
    apply add_lt_add_right
    have hpos : 0 < (c - b)⁻¹ + f / ((d : ℝ) * b) :=
      add_pos_of_pos_of_nonneg (inv_pos.mpr hΔ) (div_nonneg hf₀ (hb.trans hdb).le)
    exact div_lt_div_of_pos_left hposf hpos
      (add_lt_add_right (div_lt_div_of_pos_left hf hb hdb) _)
  · have hfraction := div_lt_div_of_pos_left hposf hc hdc
    have hdimPos : 0 < (c - b)⁻¹ - (1 - f) / ((d : ℝ) * c) := by
      have hone : 0 < (c - b)⁻¹ - (1 - f) / c := by
        rw [hdenUpper]
        exact div_pos hs (mul_pos hc hΔ)
      exact hone.trans (sub_lt_sub_left hfraction _)
    have hdimLt : (c - b)⁻¹ - (1 - f) / ((d : ℝ) * c) < (c - b)⁻¹ :=
      sub_lt_self _ (div_pos hposf (hc.trans hdc))
    have hterm := div_lt_div_of_pos_left hf hdimPos hdimLt
    rw [div_inv_eq_mul] at hterm
    rw [hashinShtrikmanUpper, layerArithmetic]
    linarith

/-- Exercise 16.5. The actual layer tensor has exactly the two stated eigenvalues.
Its mean trace lies inside (16.4). The normal and tangential eigenvalues
violate the lower and upper endpoints, respectively.
Math Workspace anchor: h-97417bffdec1d2ce -/
theorem hashin_shtrikman_directional_counterexample :
    let A := layerTensor (layerHarmonic 1 4 (1 / 2)) (layerArithmetic 1 4 (1 / 2))
    let L := hashinShtrikmanLower 2 1 4 (1 / 2)
    let U := hashinShtrikmanUpper 2 1 4 (1 / 2)
    (∀ k : ℝ, (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ A *ᵥ v = k • v) ↔ k = 8 / 5 ∨ k = 5 / 2) ∧
    L = 13 / 7 ∧ U = 28 / 13 ∧ A.trace / 2 = 41 / 20 ∧
    L < A.trace / 2 ∧ A.trace / 2 < U ∧ 8 / 5 < L ∧ U < 5 / 2 := by
  have hH : layerHarmonic 1 4 (1 / 2) = 8 / 5 := by norm_num [layerHarmonic]
  have hM : layerArithmetic 1 4 (1 / 2) = 5 / 2 := by norm_num [layerArithmetic]
  dsimp only
  rw [hH, hM]
  constructor
  · intro k
    constructor
    · rintro ⟨v, hv, heq⟩
      by_contra h
      push Not at h
      apply hv
      ext i
      have he := congrFun heq i
      rw [layerTensor, Matrix.mulVec_diagonal] at he
      change ![(8 / 5 : ℝ), 5 / 2] i * v i = k * v i at he
      have hz : (![(8 / 5 : ℝ), 5 / 2] i - k) * v i = 0 := by
        rw [sub_mul, he, sub_self]
      apply (mul_eq_zero.mp hz).resolve_left
      fin_cases i
      · simpa [sub_ne_zero] using h.1.symm
      · simpa [sub_ne_zero] using h.2.symm
    · rintro (rfl | rfl)
      · refine ⟨![1, 0], ?_, funext fun i => ?_⟩
        · intro h
          have hz := congrFun h 0
          norm_num at hz
        · fin_cases i <;> norm_num [layerTensor, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      · refine ⟨![0, 1], ?_, funext fun i => ?_⟩
        · intro h
          have hz := congrFun h 1
          norm_num at hz
        · fin_cases i <;> norm_num [layerTensor, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  · norm_num [hashinShtrikmanLower, hashinShtrikmanUpper, layerTensor, Matrix.trace_fin_two]

end

end MathLibrary.MathematicalHomogenization
