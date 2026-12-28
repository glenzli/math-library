import MathLibrary.LinearAlgebra.WeightedHarmonicMeanJointConcavity
import Mathlib.Tactic.NormNum

/-!
# A strict case of harmonic-mean concavity

The scalar inputs are embedded as actual one-by-one complex matrices. The
left-hand side is the mean of the mixed inputs and the right-hand side is the
mixture of the two means.
-/

namespace MathLibrary.LinearAlgebra

open Matrix Set
open scoped ComplexOrder MatrixOrder

private theorem harmonic_scalar_inv (a : ℝ) :
    (Matrix.scalar (Fin 1) (a : ℂ))⁻¹ = Matrix.scalar (Fin 1) ((a⁻¹ : ℝ) : ℂ) := by
  simp only [Matrix.inv_subsingleton, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Ring.inverse_eq_inv, Complex.ofReal_inv]

private theorem harmonic_scalar_smul (r a : ℝ) :
    r • Matrix.scalar (Fin 1) (a : ℂ) = Matrix.scalar (Fin 1) ((r * a : ℝ) : ℂ) := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim i j
  simp [Matrix.smul_apply, Algebra.smul_def]

private theorem harmonic_scalar_posDef {a : ℝ} (ha : 0 < a) :
    (Matrix.scalar (Fin 1) (a : ℂ)).PosDef := by
  rw [Matrix.scalar_apply, Matrix.posDef_diagonal_iff]
  exact fun _ => Complex.zero_lt_real.mpr ha

private theorem harmonic_scalar_value (a b t : ℝ) :
    complexWeightedHarmonicMean (Matrix.scalar (Fin 1) (a : ℂ))
      (Matrix.scalar (Fin 1) (b : ℂ)) t =
        Matrix.scalar (Fin 1) ((((1 - t) * a⁻¹ + t * b⁻¹)⁻¹ : ℝ) : ℂ) := by
  rw [complexWeightedHarmonicMean, harmonic_scalar_inv, harmonic_scalar_inv,
    harmonic_scalar_smul, harmonic_scalar_smul, ← map_add, ← Complex.ofReal_add,
    harmonic_scalar_inv]

/-- In the scalar example of Exercise 178.5, the swapped inputs yield the same
one-by-one harmonic mean. The mixture of the inputs has a larger mean with
strictly positive difference.

Math Workspace anchor: h-43253023ab984b95 -/
theorem exercise_178_5_weighted_harmonic_mean_strict_concavity :
    let cell (x : ℝ) := Matrix.scalar (Fin 1) (x : ℂ)
    let A₁ := cell 1
    let B₁ := cell 4
    let A₂ := cell 4
    let B₂ := cell 1
    let t : ℝ := 1 / 2
    let θ : ℝ := 1 / 2
    let avgA := θ • A₁ + (1 - θ) • A₂
    let avgB := θ • B₁ + (1 - θ) • B₂
    let lhs := complexWeightedHarmonicMean avgA avgB t
    let rhs := θ • complexWeightedHarmonicMean A₁ B₁ t +
      (1 - θ) • complexWeightedHarmonicMean A₂ B₂ t
    A₁.PosDef ∧ B₁.PosDef ∧ A₂.PosDef ∧ B₂.PosDef ∧
      avgA = cell (5 / 2) ∧ avgB = cell (5 / 2) ∧
      complexWeightedHarmonicMean A₁ B₁ t = cell (8 / 5) ∧
      complexWeightedHarmonicMean A₂ B₂ t = cell (8 / 5) ∧
      lhs = cell (5 / 2) ∧ rhs = cell (8 / 5) ∧
      lhs - rhs = cell (9 / 10) ∧ (lhs - rhs).PosDef ∧ rhs < lhs := by
  intro cell A₁ B₁ A₂ B₂ t θ avgA avgB lhs rhs
  have hOne : (cell 1).PosDef := harmonic_scalar_posDef (by norm_num)
  have hFour : (cell 4).PosDef := harmonic_scalar_posDef (by norm_num)
  have hAvgA : avgA = cell (5 / 2) := by
    simp only [avgA, θ, A₁, A₂, cell, harmonic_scalar_smul, ← map_add, ← Complex.ofReal_add]
    norm_num
  have hAvgB : avgB = cell (5 / 2) := by
    simp only [avgB, θ, B₁, B₂, cell, harmonic_scalar_smul, ← map_add, ← Complex.ofReal_add]
    norm_num
  have hFirst : complexWeightedHarmonicMean A₁ B₁ t = cell (8 / 5) := by
    simp only [A₁, B₁, t, cell, harmonic_scalar_value]
    norm_num
  have hSecond : complexWeightedHarmonicMean A₂ B₂ t = cell (8 / 5) := by
    simp only [A₂, B₂, t, cell, harmonic_scalar_value]
    norm_num
  have hLeft : lhs = cell (5 / 2) := by
    simp only [lhs, hAvgA, hAvgB, t, cell, harmonic_scalar_value]
    norm_num
  have hRight : rhs = cell (8 / 5) := by
    simp only [rhs, hFirst, hSecond, θ, cell, harmonic_scalar_smul, ← map_add, ← Complex.ofReal_add]
    norm_num
  have hGap : lhs - rhs = cell (9 / 10) := by
    simp only [hLeft, hRight, cell, ← map_sub, ← Complex.ofReal_sub]
    norm_num
  have hGapPos : (lhs - rhs).PosDef := hGap ▸ harmonic_scalar_posDef (by norm_num)
  have hCompare : rhs ≤ lhs := complexWeightedHarmonicMean_joint_concave
    hOne hFour hFour hOne (by norm_num [t]) (by norm_num [θ])
  have hStrict : rhs < lhs := by
    apply lt_of_le_of_ne hCompare
    intro h
    apply hGapPos.isUnit.ne_zero
    rw [h, sub_self]
  exact ⟨hOne, hFour, hFour, hOne, hAvgA, hAvgB, hFirst, hSecond, hLeft, hRight, hGap,
    hGapPos, hStrict⟩

end MathLibrary.LinearAlgebra
