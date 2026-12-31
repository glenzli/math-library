import MathLibrary.MathematicalGeophysicalModels.TwoLayerModes
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The two-layer quasigeostrophic dispersion relation
-/

namespace MathLibrary.MathematicalGeophysicalModels

open scoped Matrix

noncomputable section

/-- The coefficient matrix in the barotropic and baroclinic coordinates. -/
def twoLayerModeMatrix (s F β U C : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s * C + β, -s * U; (2 * F - s) * U, (s + 2 * F) * C + β]

/-- The rows of the normal-mode matrix applied to the two amplitudes. -/
theorem twoLayerModeMatrix_rows (s F β U C : ℂ) (v : Fin 2 → ℂ) :
    twoLayerModeMatrix s F β U C *ᵥ v = 0 ↔
      (s * C + β) * v 0 + (-s * U) * v 1 = 0 ∧
        ((2 * F - s) * U) * v 0 + ((s + 2 * F) * C + β) * v 1 = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [twoLayerModeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The original layer equations hold exactly when the modal matrix annihilates the amplitude. -/
theorem twoLayerModeEquations_iff_mulVec_eq_zero (s F β U C : ℂ) (v : Fin 2 → ℂ) :
    twoLayerModeEquations s F β U C v ↔ twoLayerModeMatrix s F β U C *ᵥ v = 0 :=
  (twoLayerModeEquations_iff_rows s F β U C v).trans
    (twoLayerModeMatrix_rows s F β U C v).symm

/-- Proposition 15.1. The two-layer dispersion polynomial vanishes exactly at the phase
speeds of nonzero modes.

Math Workspace anchor: h-a18593e09737d2ab
-/
theorem twoLayer_dispersion_iff (F β U mean k ℓ : ℝ) (hF : 0 < F) (hk : 0 < k) (c : ℂ) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    let C : ℂ := c - mean
    (∃ v : Fin 2 → ℂ, (v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0) ∧
      twoLayerModeEquations s F β U C v) ↔
      (C + β / (s : ℂ)) * (C + β / ((s : ℂ) + 2 * F)) +
        (2 * (F : ℂ) - s) / ((s : ℂ) + 2 * F) * (U : ℂ) ^ 2 = 0 := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2 with hs_def
  set C : ℂ := c - mean
  have hs : 0 < s := by
    rw [hs_def]
    exact add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg ℓ)
  have ht : 0 < s + 2 * F := add_pos hs (mul_pos (by norm_num) hF)
  have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have ht₀ : (s : ℂ) + 2 * F ≠ 0 := by exact_mod_cast ht.ne'
  have hnonzero (v : Fin 2 → ℂ) :
      (v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0) ↔ v ≠ 0 := by
    constructor
    · intro hv h
      subst v
      simp at hv
    · intro hv
      by_contra! h
      apply hv
      apply funext
      rw [Fin.forall_fin_two]
      constructor
      · change v 0 = 0
        linear_combination (h.1 + h.2) / 2
      · change v 1 = 0
        linear_combination (h.1 - h.2) / 2
  have hdet :
      ((s : ℂ) * ((s : ℂ) + 2 * F)) *
          ((C + β / (s : ℂ)) * (C + β / ((s : ℂ) + 2 * F)) +
            (2 * (F : ℂ) - s) / ((s : ℂ) + 2 * F) * (U : ℂ) ^ 2) =
        (s * C + β) * (((s : ℂ) + 2 * F) * C + β) -
          (-(s : ℂ) * U) * ((2 * (F : ℂ) - s) * U) := by
    field_simp [hs₀, ht₀]
    ring
  simp only [hnonzero, twoLayerModeEquations_iff_mulVec_eq_zero, Matrix.exists_mulVec_eq_zero_iff,
    twoLayerModeMatrix, Matrix.det_fin_two_of]
  rw [← hdet, mul_eq_zero, or_iff_right (mul_ne_zero hs₀ ht₀)]

end

end MathLibrary.MathematicalGeophysicalModels
