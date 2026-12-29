import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerTensor.GridStepSlices
import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerGrid.RealGridMassInterpolation

noncomputable section

open MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

private theorem grid_insert_affine {d : ℕ} (t s r : ℝ) (x y : Fin d → ℝ) :
    (1 - t) • (Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) (Fin.last d) s x) +
      t • (Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) (Fin.last d) r y) =
      Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) (Fin.last d)
        ((1 - t) * s + t * r) ((1 - t) • x + t • y) := by
  funext i
  refine (Fin.last d).succAboveCases ?_ (fun j => ?_) i
  · simp only [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_same, smul_eq_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_succAbove]

private theorem integral_zero_coordinates (f : (Fin 0 → ℝ) → ℝ) :
    (∫ x, f x) = f (fun i => Fin.elim0 i) := by
  rw [Measure.volume_pi_eq_dirac (fun i => Fin.elim0 i), integral_dirac]

/-- The finite Cartesian grid form of the Prékopa–Leindler inequality.
The grid predicates include the prescribed values at every lower-dimensional
face, so the pointwise assumption is used on all coordinate slices.

Math Workspace anchor: h-cb267d74d23b0cf3
-/
theorem integral_rpow_mul_le_of_euclideanGridStep {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ {d : ℕ} {f g h : (Fin d → ℝ) → ℝ},
      EuclideanGridStep f → EuclideanGridStep g → EuclideanGridStep h →
      (∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) →
      (∫ x, f x) ^ (1 - t) * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  intro d
  induction d with
  | zero =>
      intro f g h _ _ _ hPoint
      let z : Fin 0 → ℝ := fun i => Fin.elim0 i
      have hAt := hPoint z z
      rw [Subsingleton.elim ((1 - t) • z + t • z) z] at hAt
      simpa only [integral_zero_coordinates] using hAt
  | succ d ih =>
      intro f g h hf hg hh hPoint
      have hMarginal (s r : ℝ) :
          grid_step_marginal f s ^ (1 - t) * grid_step_marginal g r ^ t ≤
            grid_step_marginal h ((1 - t) * s + t * r) := by
        have hPointSection (x y : Fin d → ℝ) :
            grid_step_section f s x ^ (1 - t) * grid_step_section g r y ^ t ≤
              grid_step_section h ((1 - t) * s + t * r) ((1 - t) • x + t • y) := by
          have hxy := hPoint ((Fin.last d).insertNth s x) ((Fin.last d).insertNth r y)
          rw [grid_insert_affine] at hxy
          exact hxy
        exact ih (hf.section s) (hg.section r) (hh.section _) hPointSection
      have hApply := integral_rpow_mul_le_of_realGridStep ht ht' hf.marginal hg.marginal
        hh.marginal hMarginal
      rw [grid_step_integral_eq_marginal hf, grid_step_integral_eq_marginal hg,
        grid_step_integral_eq_marginal hh]
      exact hApply

end MathLibrary.GeometricMeasureTheory
