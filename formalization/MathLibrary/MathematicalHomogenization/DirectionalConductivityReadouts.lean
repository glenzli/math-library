import MathLibrary.MathematicalHomogenization.TwoLayerConduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-! # Gradient-controlled and flux-controlled directional conductivity -/

set_option autoImplicit false

open scoped Matrix

namespace MathLibrary.MathematicalHomogenization

/-- Exercise 2.3. The two directional readouts come from prescribing a gradient
and prescribing a flux, respectively. There is a unique gradient for the latter,
and the two readouts agree exactly on principal directions or in the isotropic case.
Math Workspace anchor: h-15980b325141dee4 -/
theorem directional_conductivity_readouts {H M n₁ n₂ : ℝ} (hH : 0 < H) (hHM : H ≤ M)
    (hnorm : n₁ ^ 2 + n₂ ^ 2 = 1) :
    let n : Fin 2 → ℝ := ![n₁, n₂]
    let A := layerTensor H M
    let p : Fin 2 → ℝ := ![n₁ / H, n₂ / M]
    let k₁ := dotProduct n (A *ᵥ n)
    let k₂ := (dotProduct n p)⁻¹
    (∀ v : Fin 2 → ℝ, -(A *ᵥ v) = -n ↔ v = p) ∧
    k₁ = H * n₁ ^ 2 + M * n₂ ^ 2 ∧
    dotProduct n p = n₁ ^ 2 / H + n₂ ^ 2 / M ∧
    0 < dotProduct n p ∧ 0 < k₂ ∧ 0 < k₁ ∧
    k₁ / k₂ = 1 + n₁ ^ 2 * n₂ ^ 2 * ((M - H) ^ 2 / (H * M)) ∧
    k₂ ≤ k₁ ∧ (k₁ = k₂ ↔ n₁ * n₂ = 0 ∨ H = M) := by
  let n : Fin 2 → ℝ := ![n₁, n₂]
  let A := layerTensor H M
  let p : Fin 2 → ℝ := ![n₁ / H, n₂ / M]
  let k₁ := dotProduct n (A *ᵥ n)
  let k₂ := (dotProduct n p)⁻¹
  have hM := hH.trans_le hHM
  have hmultiply (v : Fin 2 → ℝ) (i : Fin 2) : (A *ᵥ v) i = ![H, M] i * v i :=
    Matrix.mulVec_diagonal _ _ _
  have hflux (v : Fin 2 → ℝ) : -(A *ᵥ v) = -n ↔ v = p := by
    rw [neg_inj]
    constructor
    · intro h
      ext i
      have hcomponent := congrFun h i
      rw [hmultiply] at hcomponent
      fin_cases i
      · change v 0 = n₁ / H
        have hx : H * v 0 = n₁ := hcomponent
        exact (eq_div_iff hH.ne').mpr (by simpa [mul_comm] using hx)
      · change v 1 = n₂ / M
        have hx : M * v 1 = n₂ := hcomponent
        exact (eq_div_iff hM.ne').mpr (by simpa [mul_comm] using hx)
    · rintro rfl
      ext i
      rw [hmultiply]
      fin_cases i
      · change H * (n₁ / H) = n₁
        field_simp [hH.ne']
      · change M * (n₂ / M) = n₂
        field_simp [hM.ne']
  have hFirst : k₁ = H * n₁ ^ 2 + M * n₂ ^ 2 := by
    simp only [k₁, dotProduct, Fin.sum_univ_two, hmultiply]
    change n₁ * (H * n₁) + n₂ * (M * n₂) = _
    ring
  have hSecond : dotProduct n p = n₁ ^ 2 / H + n₂ ^ 2 / M := by
    simp only [dotProduct, Fin.sum_univ_two]
    change n₁ * (n₁ / H) + n₂ * (n₂ / M) = _
    ring
  have hWeight : n₂ ^ 2 = 1 - n₁ ^ 2 := by linarith
  have hWeightLe : n₁ ^ 2 ≤ 1 := by linarith [sq_nonneg n₂]
  have hArithmetic : k₁ = layerArithmetic H M (n₁ ^ 2) := by
    rw [hFirst, layerArithmetic, ← hWeight]
    ring
  have hHarmonic : k₂ = layerHarmonic H M (n₁ ^ 2) := by
    change (dotProduct n p)⁻¹ = _
    rw [hSecond, layerHarmonic, ← hWeight]
  obtain ⟨hPositive, hRatio, _, hRatioLe, _, _, hRatioEq⟩ :=
    two_layer_anisotropy hH hHM (sq_nonneg n₁) hWeightLe
  have hSecondPositive : 0 < k₂ := by rw [hHarmonic]; exact hPositive
  have hLe : k₂ ≤ k₁ := by
    rw [hArithmetic, hHarmonic]
    simpa only [one_mul] using (le_div_iff₀ hPositive).mp hRatioLe
  refine ⟨hflux, hFirst, hSecond, inv_pos.mp hSecondPositive, hSecondPositive,
    hSecondPositive.trans_le hLe, ?_, hLe, ?_⟩
  · change k₁ / k₂ = _
    rw [hArithmetic, hHarmonic]
    simpa only [← hWeight] using hRatio
  · change (k₁ = k₂ ↔ _)
    rw [← div_eq_one_iff_eq hSecondPositive.ne', hArithmetic, hHarmonic, hRatioEq]
    constructor
    · rintro (heq | hzero | hone)
      · exact Or.inr heq
      · exact Or.inl (mul_eq_zero.mpr (Or.inl (eq_zero_of_pow_eq_zero hzero)))
      · have hzero₂ : n₂ ^ 2 = 0 := by rw [hWeight, hone, sub_self]
        exact Or.inl (mul_eq_zero.mpr (Or.inr (eq_zero_of_pow_eq_zero hzero₂)))
    · rintro (hzero | heq)
      · rcases mul_eq_zero.mp hzero with hn₁ | hn₂
        · exact Or.inr (Or.inl (by simp [hn₁]))
        · exact Or.inr (Or.inr (by simpa [hn₂] using hnorm))
      · exact Or.inl heq

end MathLibrary.MathematicalHomogenization
