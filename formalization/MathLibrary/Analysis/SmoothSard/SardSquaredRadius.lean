import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.LinearMap.DivisionRing

namespace MathLibrary.Analysis

open Set

/-- The squared radius on the Euclidean plane. -/
noncomputable def sardSquaredRadius (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖p‖ ^ 2

theorem sardSquaredRadius_coordinates (p : EuclideanSpace ℝ (Fin 2)) :
    sardSquaredRadius p = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [sardSquaredRadius, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The actual Fréchet derivative is the row vector `(2*x, 2*y)`. -/
theorem fderiv_sardSquaredRadius_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ sardSquaredRadius p v = 2 * p 0 * v 0 + 2 * p 1 * v 1 := by
  change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) p v = _
  rw [fderiv_norm_sq_apply]
  simp only [two_smul, ContinuousLinearMap.add_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two]
  change (v 0 * p 0 + v 1 * p 1) + (v 0 * p 0 + v 1 * p 1) = _
  ring

theorem sardSquaredRadius_critical_iff (p : EuclideanSpace ℝ (Fin 2)) :
    (¬ Function.Surjective (fderiv ℝ sardSquaredRadius p)) ↔ p = 0 := by
  change (¬ Function.Surjective (fderiv ℝ sardSquaredRadius p).toLinearMap) ↔ p = 0
  rw [LinearMap.surjective_iff_ne_zero, not_ne_iff]
  constructor
  · intro hZero
    have hAtP : fderiv ℝ sardSquaredRadius p p = 0 := LinearMap.congr_fun hZero p
    change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) p p = 0 at hAtP
    rw [fderiv_norm_sq_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, two_smul, ← two_mul] at hAtP
    have hSq := (mul_eq_zero.mp hAtP).resolve_left (by norm_num)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSq)
  · rintro rfl
    ext v
    change fderiv ℝ sardSquaredRadius 0 v = 0
    rw [fderiv_sardSquaredRadius_apply]
    simp

/-- Math Workspace anchor: h-2ff2cb6e627da80e
-/
theorem sardSquaredRadius_criticalSet :
    {p | ¬ Function.Surjective (fderiv ℝ sardSquaredRadius p)} = {0} := by
  ext p
  exact (sardSquaredRadius_critical_iff p).trans mem_singleton_iff.symm

/-- Math Workspace anchor: h-2ff2cb6e627da80e
-/
theorem sardSquaredRadius_criticalValues :
    sardSquaredRadius '' {p | ¬ Function.Surjective (fderiv ℝ sardSquaredRadius p)} = {0} := by
  rw [sardSquaredRadius_criticalSet, image_singleton]
  simp [sardSquaredRadius]

/-- A value is regular when the derivative is onto at every point in its fiber.

Math Workspace anchor: h-2ff2cb6e627da80e
-/
theorem sardSquaredRadius_regularValues :
    {y : ℝ | ∀ p, sardSquaredRadius p = y → Function.Surjective (fderiv ℝ sardSquaredRadius p)} =
      (univ : Set ℝ) \ {0} := by
  ext y
  constructor
  · intro hRegular
    refine ⟨mem_univ _, ?_⟩
    intro hZero
    have hy := mem_singleton_iff.mp hZero
    have hAtZero : sardSquaredRadius 0 = y := by simp [sardSquaredRadius, hy]
    exact ((sardSquaredRadius_critical_iff 0).mpr rfl) (hRegular 0 hAtZero)
  · intro hy p hp
    by_contra hFail
    have hZero := (sardSquaredRadius_critical_iff p).mp hFail
    rw [hZero, sardSquaredRadius] at hp
    have hAtZero : y = 0 := by simpa using hp.symm
    exact hy.2 (mem_singleton_iff.mpr hAtZero)

/-- A negative value has an empty fiber and hence is regular.

Math Workspace anchor: h-2ff2cb6e627da80e
-/
theorem sardSquaredRadius_negative_regular_no_preimage {y : ℝ} (hy : y < 0) :
    (∀ p, sardSquaredRadius p = y → Function.Surjective (fderiv ℝ sardSquaredRadius p)) ∧
      sardSquaredRadius ⁻¹' ({y} : Set ℝ) = ∅ := by
  have hNone (p : EuclideanSpace ℝ (Fin 2)) : sardSquaredRadius p ≠ y :=
    ne_of_gt (hy.trans_le (sq_nonneg ‖p‖))
  refine ⟨fun p hp => (hNone p hp).elim, ?_⟩
  ext p
  simp [hNone]

end MathLibrary.Analysis
