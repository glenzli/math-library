import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Multivariate derivatives and directional examples

The Cartesian product represents the two coordinates of the Euclidean plane.
Its norm and the Euclidean norm are equivalent, so both give the same
pointwise continuity and differentiability assertions below.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The function `x²y / (x² + y²)` is continuous at the origin and has
every directional derivative there. These derivatives cannot come from a linear map. -/
theorem directional_derivatives_without_fderiv :
    let q : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)
    ContinuousAt q 0 ∧ (∀ v, HasLineDerivAt ℝ q (q v) 0 v) ∧
      ¬ DifferentiableAt ℝ q 0 := by
  let q : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)
  change ContinuousAt q 0 ∧ (∀ v, HasLineDerivAt ℝ q (q v) 0 v) ∧ ¬ DifferentiableAt ℝ q 0
  have hhomogeneous (t : ℝ) (v : ℝ × ℝ) : q (t • v) = t * q v := by
    by_cases ht : t = 0
    · simp [ht, q]
    · obtain ⟨x, y⟩ := v
      change (t * x) ^ 2 * (t * y) / ((t * x) ^ 2 + (t * y) ^ 2) =
        t * (x ^ 2 * y / (x ^ 2 + y ^ 2))
      calc
        _ = (t ^ 2 * (t * (x ^ 2 * y))) / (t ^ 2 * (x ^ 2 + y ^ 2)) := by
          congr 1 <;> ring
        _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero _ ht), mul_div_assoc]
  have hline (v : ℝ × ℝ) : HasLineDerivAt ℝ q (q v) 0 v := by
    unfold HasLineDerivAt
    simpa only [zero_add, hhomogeneous, one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (q v)
  refine ⟨?_, hline, ?_⟩
  · have hbound (p : ℝ × ℝ) : |q p| ≤ |p.2| := by
      have hsum := add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)
      rw [show |q p| = p.1 ^ 2 * |p.2| / (p.1 ^ 2 + p.2 ^ 2) by
        simp [q, abs_div, abs_mul, abs_of_nonneg hsum, abs_of_nonneg (sq_nonneg p.1)]]
      rcases hsum.eq_or_lt with hz | hz
      · simp [← hz]
      · rw [div_le_iff₀ hz, mul_comm |p.2|]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
    rw [ContinuousAt, show q 0 = 0 by simp [q]]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hy : Tendsto (fun p : ℝ × ℝ => |p.2|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_abs.comp continuous_snd).continuousAt (x := (0 : ℝ × ℝ))).tendsto
    exact squeeze_zero (fun _ => norm_nonneg _) (fun p => by simpa only [Real.norm_eq_abs] using hbound p) hy
  · rintro ⟨A, hA⟩
    have heq (v : ℝ × ℝ) : A v = q v := (hA.hasLineDerivAt v).unique (hline v)
    have hx : A (1, 0) = 0 := by norm_num [heq, q]
    have hy : A (0, 1) = 0 := by norm_num [heq, q]
    have hd : A (1, 1) = 1 / 2 := by norm_num [heq, q]
    have hadd : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by
      ext <;> norm_num
    rw [hadd, map_add, hx, hy, add_zero] at hd
    norm_num at hd

/-- The two-variable polynomial `P(x,y) = x² + xy` has differential
`(u,v) ↦ (2x + y)u + xv`. -/
theorem quadratic_prod_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 2 + x.1 * x.2)
      ((2 * p.1 + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfst : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  convert (hfst.mul hfst).add (hfst.mul hsnd) using 1
  · funext x
    simp only [Pi.add_apply, Pi.mul_apply, pow_two]
  · apply ContinuousLinearMap.ext
    intro x
    simp
    ring

/-- The composites in the example have derivative row `(14, 11)` at the
stated point, obtained by composing the two differential maps. -/
theorem quadratic_sum_product_composition_hasFDerivAt :
    let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2, p.1 * p.2)
    let P : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + q.1 * q.2
    HasFDerivAt (P ∘ T)
      ((14 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (11 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 2) := by
  dsimp only
  let p : ℝ × ℝ := (1, 2)
  have hfst : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  convert (quadratic_prod_hasFDerivAt (p.1 + p.2, p.1 * p.2)).comp p
    ((hfst.add hsnd).prodMk (hfst.mul hsnd)) using 1
  apply ContinuousLinearMap.ext
  intro x
  simp [p]
  ring

end MathLibrary.Analysis
