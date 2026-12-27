import MathLibrary.Analysis.ParametricSard.SphereDistanceCriticalPoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.Analysis

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def sphereGreatCircle (q v : E) (t : ℝ) : E := Real.cos t • q + Real.sin t • v

theorem hasDerivAt_sphereGreatCircle (q v : E) (t : ℝ) :
    HasDerivAt (sphereGreatCircle q v) ((-Real.sin t) • q + Real.cos t • v) t :=
  ((Real.hasDerivAt_cos t).smul_const q).add ((Real.hasDerivAt_sin t).smul_const v)

theorem norm_sphereGreatCircle {q v : E} (hq : ‖q‖ = 1) (hv : ‖v‖ = 1)
    (hOrth : ⟪q, v⟫_ℝ = 0) (t : ℝ) : ‖sphereGreatCircle q v t‖ = 1 := by
  have hSquare : ‖sphereGreatCircle q v t‖ ^ 2 = 1 := by
    rw [sphereGreatCircle, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hq, hv, mul_one, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hOrth, mul_zero, add_zero]
    exact Real.cos_sq_add_sin_sq t
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using congrArg Real.sqrt hSquare

theorem sphereGreatCircle_unit_speed {q v : E} (hq : ‖q‖ = 1) (hv : ‖v‖ = 1)
    (hOrth : ⟪q, v⟫_ℝ = 0) (t : ℝ) : ‖deriv (sphereGreatCircle q v) t‖ = 1 := by
  rw [(hasDerivAt_sphereGreatCircle q v t).deriv]
  simpa only [sphereGreatCircle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using
    norm_sphereGreatCircle hq hv hOrth (t + Real.pi / 2)

theorem sphereGreatCircle_initial (q v : E) :
    sphereGreatCircle q v 0 = q ∧ deriv (sphereGreatCircle q v) 0 = v := by
  rw [(hasDerivAt_sphereGreatCircle q v 0).deriv]
  simp [sphereGreatCircle]

/-- Math Workspace anchor: h-c9088fd09192915e
-/
theorem sphereGreatCircle_distance_secondDeriv_zero (b : E) {q v : E} (hq : ‖q‖ = 1)
    (hv : ‖v‖ = 1) (hOrth : ⟪q, v⟫_ℝ = 0) :
    deriv (deriv (fun t => sphereHalfSquaredDistance b (sphereGreatCircle q v t))) 0 = ⟪q, b⟫_ℝ := by
  let a := ⟪q, b⟫_ℝ
  let c := ⟪v, b⟫_ℝ
  let d := (1 + ‖b‖ ^ 2) / 2
  have hFormula : (fun t => sphereHalfSquaredDistance b (sphereGreatCircle q v t)) =
      (fun t => d - (Real.cos t * a + Real.sin t * c)) := by
    funext t
    rw [sphereHalfSquaredDistance_formula (norm_sphereGreatCircle hq hv hOrth t)]
    simp only [sphereGreatCircle, inner_add_left, real_inner_smul_left, a, c, d]
  have hFirst : deriv (fun t => sphereHalfSquaredDistance b (sphereGreatCircle q v t)) =
      (fun t => Real.sin t * a - Real.cos t * c) := by
    funext t
    rw [hFormula]
    have h : HasDerivAt (fun s => d - (Real.cos s * a + Real.sin s * c))
        (0 - (-Real.sin t * a + Real.cos t * c)) t :=
      (hasDerivAt_const t d).sub
        (((Real.hasDerivAt_cos t).mul_const a).add ((Real.hasDerivAt_sin t).mul_const c))
    rw [h.deriv]
    ring
  rw [hFirst]
  have h : HasDerivAt (fun t => Real.sin t * a - Real.cos t * c)
      (Real.cos 0 * a - -Real.sin 0 * c) 0 :=
    ((Real.hasDerivAt_sin 0).mul_const a).sub ((Real.hasDerivAt_cos 0).mul_const c)
  rw [h.deriv]
  simp [a]

theorem inner_sphereDistance_poles {b : E} (hb : b ≠ 0) :
    ⟪‖b‖⁻¹ • b, b⟫_ℝ = ‖b‖ ∧ ⟪-(‖b‖⁻¹ • b), b⟫_ℝ = -‖b‖ := by
  have hNear : ⟪‖b‖⁻¹ • b, b⟫_ℝ = ‖b‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb), one_mul]
  exact ⟨hNear, by rw [inner_neg_left, hNear]⟩

end MathLibrary.Analysis
