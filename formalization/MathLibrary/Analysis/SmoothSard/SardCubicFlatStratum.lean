import MathLibrary.Analysis.SmoothSard.SardFlatHigherTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.Analysis

open MeasureTheory Set

theorem iteratedDeriv_sard_cubic_one :
    iteratedDeriv 1 (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
  funext t
  simp

theorem iteratedDeriv_sard_cubic_two :
    iteratedDeriv 2 (fun t : ℝ => t ^ 3) = fun t => 6 * t := by
  change iteratedDeriv (1 + 1) _ = _
  rw [iteratedDeriv_succ, iteratedDeriv_sard_cubic_one]
  funext t
  calc
    deriv (fun s : ℝ => 3 * s ^ 2) t = 3 * (2 * t) := by
      rw [deriv_const_mul_field]
      simp
    _ = 6 * t := by ring

/-- The auxiliary function is the actual second derivative of the cubic.

Math Workspace anchor: h-376dbc1e62557bd3
-/
theorem hasDerivAt_sard_cubic_auxiliary (t : ℝ) :
    HasDerivAt (iteratedDeriv 2 (fun s : ℝ => s ^ 3)) 6 t := by
  rw [iteratedDeriv_sard_cubic_two]
  simpa only [mul_one] using (hasDerivAt_id' (x := t)).const_mul (6 : ℝ)

theorem iteratedDeriv_sard_cubic_three :
    iteratedDeriv 3 (fun t : ℝ => t ^ 3) = fun _ => 6 := by
  change iteratedDeriv (2 + 1) _ = _
  rw [iteratedDeriv_succ]
  exact funext fun t => (hasDerivAt_sard_cubic_auxiliary t).deriv

/-- The zero of the cubic lies in the second flat stratum, and is its only point.

Math Workspace anchor: h-376dbc1e62557bd3
-/
theorem sardFlatSet_cubic_two_diff_three :
    sardFlatSet (fun t : ℝ => t ^ 3) univ 2 \ sardFlatSet (fun t : ℝ => t ^ 3) univ 3 = {0} := by
  ext t
  constructor
  · intro ht
    have hFirst := ht.1.2 1 Nat.one_pos (by decide)
    have hScalar : iteratedDeriv 1 (fun s : ℝ => s ^ 3) t = 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, hFirst]
      rfl
    rw [iteratedDeriv_sard_cubic_one] at hScalar
    have hSquare := (mul_eq_zero.mp hScalar).resolve_left (by norm_num)
    exact mem_singleton_iff.mpr (sq_eq_zero_iff.mp hSquare)
  · intro ht
    rw [mem_singleton_iff.mp ht]
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · intro j hPositive hAtMostTwo
      have hOrders : j = 1 ∨ j = 2 := by omega
      have hScalar : iteratedDeriv j (fun s : ℝ => s ^ 3) 0 = 0 := by
        rcases hOrders with rfl | rfl
        · rw [iteratedDeriv_sard_cubic_one]
          simp
        · rw [iteratedDeriv_sard_cubic_two]
          simp
      apply ContinuousMultilinearMap.ext
      intro v
      simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hScalar]
    · intro hFlatThree
      have hThird := hFlatThree.2 3 (by decide) le_rfl
      have hScalar : iteratedDeriv 3 (fun s : ℝ => s ^ 3) 0 = 0 := by
        rw [iteratedDeriv_eq_iteratedFDeriv, hThird]
        rfl
      norm_num [iteratedDeriv_sard_cubic_three] at hScalar

theorem sard_cubic_auxiliary_zero_set :
    {t : ℝ | iteratedDeriv 2 (fun s : ℝ => s ^ 3) t = 0} = {0} := by
  ext t
  rw [mem_setOf_eq, mem_singleton_iff, iteratedDeriv_sard_cubic_two]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (by norm_num), fun h => by simp [h]⟩

theorem sard_cubic_auxiliary_image_eq_singleton :
    (fun t : ℝ => t ^ 3) '' {t : ℝ | iteratedDeriv 2 (fun s : ℝ => s ^ 3) t = 0} = {0} := by
  rw [sard_cubic_auxiliary_zero_set, image_singleton]
  norm_num

theorem volume_sard_cubic_auxiliary_image :
    volume ((fun t : ℝ => t ^ 3) '' {t : ℝ | iteratedDeriv 2 (fun s : ℝ => s ^ 3) t = 0}) = 0 := by
  rw [sard_cubic_auxiliary_image_eq_singleton, Real.volume_singleton]

end MathLibrary.Analysis
