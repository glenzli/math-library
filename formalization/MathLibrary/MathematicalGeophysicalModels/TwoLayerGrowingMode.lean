import MathLibrary.MathematicalGeophysicalModels.TwoLayerModes
import Mathlib.Data.Real.Sqrt

/-!
# A growing mode for the two-layer model
-/

namespace MathLibrary.MathematicalGeophysicalModels

/-- Exercise 15.3. The unique growing phase speed, the corresponding amplitude vector, and
the real-part identity giving a quarter-cycle phase difference. The imaginary part is the
growth rate since the zonal wavenumber is one.

Math Workspace anchor: h-9fd799b739ac7247
Math Workspace anchor: h-76e656c634024685
-/
theorem twoLayer_unit_growing_mode :
    let r : ℝ := 1 / Real.sqrt 3
    let C : ℂ := (r : ℂ) * Complex.I
    (∀ c : ℂ, (0 < c.im ∧ ∃ v ≠ 0, twoLayerModeEquations 1 1 0 1 c v) ↔ c = C) ∧
    twoLayerModeEquations 1 1 0 1 C ![1, C] ∧ C.im = r ∧ 0 < r ∧
    ∀ w : ℂ, (C * w).re = -(r * w.im) := by
  dsimp only
  set r : ℝ := 1 / Real.sqrt 3 with hr_def
  set C : ℂ := (r : ℂ) * Complex.I with hC_def
  have hr : 0 < r := by
    rw [hr_def]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hr_sq : r ^ 2 = 1 / 3 := by
    rw [hr_def, div_pow, one_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  have hr_sqC : (r : ℂ) ^ 2 = (1 : ℂ) / 3 := by
    rw [← Complex.ofReal_pow, hr_sq, Complex.ofReal_div]
    norm_num
  have hCs : C ^ 2 + (1 : ℂ) / 3 = 0 := by
    rw [hC_def, mul_pow, hr_sqC, pow_two Complex.I, Complex.I_mul_I, mul_neg_one,
      neg_add_cancel]
  have hCi : C.im = r := by simp [hC_def]
  have hCr : C.re = 0 := by simp [hC_def]
  have rows (c : ℂ) (v : Fin 2 → ℂ) :
      twoLayerModeEquations 1 1 0 1 c v ↔ c * v 0 - v 1 = 0 ∧ v 0 + 3 * c * v 1 = 0 := by
    rw [twoLayerModeEquations_iff_rows]
    norm_num [sub_eq_add_neg]
  have witness (c : ℂ) (h : c ^ 2 + (1 : ℂ) / 3 = 0) :
      twoLayerModeEquations 1 1 0 1 c ![1, c] := by
    rw [rows]
    constructor
    · simp
    · norm_num
      linear_combination 3 * h
  have mode_iff (c : ℂ) :
      (∃ v ≠ 0, twoLayerModeEquations 1 1 0 1 c v) ↔ c ^ 2 + (1 : ℂ) / 3 = 0 := by
    constructor
    · rintro ⟨v, hv, hm⟩
      obtain ⟨h₀, h₁⟩ := (rows c v).mp hm
      have hz : v 1 = c * v 0 := (sub_eq_zero.mp h₀).symm
      have hp : v 0 ≠ 0 := by
        intro hp
        apply hv
        exact funext (Fin.forall_fin_two.mpr ⟨hp, by simp [hz, hp]⟩)
      rw [hz] at h₁
      have hfactor : (c ^ 2 + (1 : ℂ) / 3) * v 0 = 0 := by
        linear_combination h₁ / 3
      exact (mul_eq_zero.mp hfactor).resolve_right hp
    · intro h
      refine ⟨![1, c], ?_, witness c h⟩
      intro hv
      have h0 := congrFun hv (0 : Fin 2)
      norm_num at h0
  refine ⟨?_, witness C hCs, hCi, hr, ?_⟩
  · intro c
    rw [mode_iff]
    constructor
    · rintro ⟨hc, hroot⟩
      have hfactor : (c - C) * (c + C) = 0 := by linear_combination hroot - hCs
      rcases mul_eq_zero.mp hfactor with h | h
      · exact sub_eq_zero.mp h
      · have hc' : c = -C := eq_neg_iff_add_eq_zero.mpr h
        rw [hc', Complex.neg_im, hCi] at hc
        exact (not_lt_of_ge (neg_nonpos.mpr hr.le) hc).elim
    · rintro rfl
      exact ⟨hCi.symm ▸ hr, hCs⟩
  · intro w
    simp [Complex.mul_re, hCr, hCi]

end MathLibrary.MathematicalGeophysicalModels
