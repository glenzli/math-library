import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

/-- Two real arguments lie in the same open interval or cut-point cell.
Both strict comparisons retain the prescribed value at a cut. -/
def same_real_grid_cell (C : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ c ∈ C, (x < c ↔ y < c) ∧ (c < x ↔ c < y)

def RealGridStep (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  (∃ B : ℝ, ∀ x, f x ≤ B) ∧
  (∃ R : ℝ, 0 ≤ R ∧ ∀ x, x ∉ Icc (-R) R → f x = 0) ∧
  ∃ C : Finset ℝ, ∀ x y, same_real_grid_cell C x y → f x = f y

/-- A finite grid on real coordinates, including its lower-dimensional faces. -/
structure EuclideanGridStep {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ f x
  bounded : ∃ B : ℝ, ∀ x, f x ≤ B
  bounded_support : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, (∃ i, x i ∉ Icc (-R) R) → f x = 0
  constant_on_cells : ∃ C : Fin d → Finset ℝ, ∀ x y,
    (∀ i, same_real_grid_cell (C i) (x i) (y i)) → f x = f y

end MathLibrary.GeometricMeasureTheory
