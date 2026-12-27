import MathLibrary.LinearAlgebra.InverseCompression
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Concavity, compression, and monotonicity of the shifted resolvent

The function is the actual matrix ratio `A * (s • 1 + A)⁻¹` on the
positive semidefinite cone. The shift by a positive real `s` is invertible
even for singular `A`.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n k : ℕ}

/-- The shifted resolvent ratio written as an actual matrix product.
Math Workspace anchor: h-e88f3be544457cd4 -/
noncomputable def matrix_resolvent_ratio (s : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A * (s • (1 : Matrix (Fin n) (Fin n) ℂ) + A)⁻¹

/-- The shift by a positive real multiple of the identity is positive definite.
Math Workspace anchor: h-e88f3be544457cd4 -/
theorem resolvent_shift_posDef {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) :
    (s • (1 : Matrix (Fin n) (Fin n) ℂ) + A).PosDef := by
  have hI : (s • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
    have hDiag : s • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun _ => (s : ℂ)) := by
      ext i j
      rw [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split <;> simp
    rw [hDiag, Matrix.posDef_diagonal_iff]
    intro i
    simpa only [RCLike.ofReal_zero] using (RCLike.ofReal_lt_ofReal (K := ℂ)).mpr hs
  exact hI.add_posSemidef hA

/-- The ratio is the identity minus the scaled shifted inverse.
Math Workspace anchor: h-e88f3be544457cd4 -/
theorem matrix_resolvent_ratio_eq_one_sub {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) :
    matrix_resolvent_ratio s A = 1 - s • (s • 1 + A)⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (resolvent_shift_posDef hA hs).isUnit
  calc
    _ = ((s • 1 + A) - s • 1) * (s • 1 + A)⁻¹ := by rw [matrix_resolvent_ratio, add_sub_cancel_left]
    _ = _ := by rw [sub_mul, Matrix.mul_nonsing_inv _ hu, smul_mul_assoc, one_mul]

private theorem nonneg_smul_psd {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  have h : 0 ≤ algebraMap ℝ ℂ c := Complex.zero_le_real.mpr hc
  simpa only [algebraMap_smul] using hA.smul h

private theorem one_sub_smul_antitone {A B : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hAB : A ≤ B) : 1 - s • B ≤ 1 - s • A := by
  apply Matrix.le_iff.mpr
  rw [show (1 - s • A) - (1 - s • B) = s • (B - A) by module]
  exact nonneg_smul_psd (Matrix.le_iff.mp hAB) hs

-- The inverse Jensen gap is the sum of two positively weighted Gram forms.
private theorem inverse_weighted_le {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hM : (t • P + (1 - t) • Q).PosDef) :
    (t • P + (1 - t) • Q)⁻¹ ≤ t • P⁻¹ + (1 - t) • Q⁻¹ := by
  let M := t • P + (1 - t) • Q
  let R := M⁻¹
  let D (A : Matrix (Fin n) (Fin n) ℂ) := (A⁻¹ - R)ᴴ * A * (A⁻¹ - R)
  have hR : R.IsHermitian := hM.inv.isHermitian
  have hRM : R * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have expandGram (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
      D A = A⁻¹ - R - R + R * A * R := by
    have hUnit := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
    have hLeft := Matrix.nonsing_inv_mul A hUnit
    have hRight := Matrix.mul_nonsing_inv A hUnit
    have hRAR : R * A * A⁻¹ = R := by rw [mul_assoc, hRight, mul_one]
    simp only [D, Matrix.conjTranspose_sub, hA.inv.isHermitian.eq, hR.eq,
      Matrix.sub_mul, Matrix.mul_sub, hLeft, Matrix.one_mul, hRAR]
    abel
  have hMix : t • (R * P * R) + (1 - t) • (R * Q * R) = R := by
    calc
      _ = R * M * R := by
        simp only [M, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [hRM, one_mul]
  have hGap : t • D P + (1 - t) • D Q = t • P⁻¹ + (1 - t) • Q⁻¹ - R := by
    rw [expandGram P hP, expandGram Q hQ]
    calc
      _ = (t • P⁻¹ + (1 - t) • Q⁻¹ - (2 : ℝ) • R) +
          (t • (R * P * R) + (1 - t) • (R * Q * R)) := by module
      _ = _ := by rw [hMix]; module
  apply Matrix.le_iff.mpr
  change (t • P⁻¹ + (1 - t) • Q⁻¹ - R).PosSemidef
  rw [← hGap]
  exact (nonneg_smul_psd (hP.posSemidef.conjTranspose_mul_mul_same (P⁻¹ - R)) ht₀).add
    (nonneg_smul_psd (hQ.posSemidef.conjTranspose_mul_mul_same (Q⁻¹ - R)) (sub_nonneg.mpr ht₁))

/-- The shifted resolvent ratio is Löwner-concave on the positive semidefinite cone.
Math Workspace anchor: h-e88f3be544457cd4 -/
theorem matrix_resolvent_ratio_concave {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {s t : ℝ}
    (hs : 0 < s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • matrix_resolvent_ratio s A + (1 - t) • matrix_resolvent_ratio s B ≤
      matrix_resolvent_ratio s (t • A + (1 - t) • B) := by
  have hMix : (t • A + (1 - t) • B).PosSemidef :=
    (nonneg_smul_psd hA ht₀).add (nonneg_smul_psd hB (sub_nonneg.mpr ht₁))
  let X := s • (1 : Matrix (Fin n) (Fin n) ℂ) + A
  let Y := s • (1 : Matrix (Fin n) (Fin n) ℂ) + B
  have hShift : s • 1 + (t • A + (1 - t) • B) = t • X + (1 - t) • Y := by
    dsimp [X, Y]
    module
  have hM : (t • X + (1 - t) • Y).PosDef := hShift ▸ resolvent_shift_posDef hMix hs
  have hInv := inverse_weighted_le (resolvent_shift_posDef hA hs)
    (resolvent_shift_posDef hB hs) ht₀ ht₁ hM
  have hAffine :
      t • (1 - s • X⁻¹) + (1 - t) • (1 - s • Y⁻¹) =
        1 - s • (t • X⁻¹ + (1 - t) • Y⁻¹) := by module
  rw [matrix_resolvent_ratio_eq_one_sub hA hs, matrix_resolvent_ratio_eq_one_sub hB hs,
    matrix_resolvent_ratio_eq_one_sub hMix hs, hShift]
  change t • (1 - s • X⁻¹) + (1 - t) • (1 - s • Y⁻¹) ≤
    1 - s • (t • X + (1 - t) • Y)⁻¹
  rw [hAffine]
  exact one_sub_smul_antitone hs.le hInv

private theorem compress_real_smul (V : Matrix (Fin n) (Fin k) ℂ)
    (s : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Vᴴ * (s • A) * V = s • (Vᴴ * A * V) := by
  calc
    _ = (s • (Vᴴ * A)) * V := congrArg (· * V) (Matrix.mul_smul Vᴴ s A)
    _ = _ := Matrix.smul_mul s (Vᴴ * A) V

/-- Every isometric compression satisfies the concave Jensen inequality.
Math Workspace anchor: h-e88f3be544457cd4 -/
theorem matrix_resolvent_ratio_compression {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) {V : Matrix (Fin n) (Fin k) ℂ}
    (hV : Vᴴ * V = 1) :
    Vᴴ * matrix_resolvent_ratio s A * V ≤ matrix_resolvent_ratio s (Vᴴ * A * V) := by
  have hComp : (Vᴴ * A * V).PosSemidef := hA.conjTranspose_mul_mul_same V
  have hShift : Vᴴ * (s • 1 + A) * V = s • 1 + Vᴴ * A * V := by
    simp only [Matrix.mul_add, Matrix.add_mul, compress_real_smul, Matrix.mul_one, hV]
  have hInv := (inverse_compression_le_and_eq_iff (resolvent_shift_posDef hA hs) hV).1
  rw [hShift] at hInv
  calc
    Vᴴ * matrix_resolvent_ratio s A * V = 1 - s • (Vᴴ * (s • 1 + A)⁻¹ * V) := by
      rw [matrix_resolvent_ratio_eq_one_sub hA hs]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, compress_real_smul, hV]
    _ ≤ 1 - s • (s • 1 + Vᴴ * A * V)⁻¹ := one_sub_smul_antitone hs.le hInv
    _ = _ := (matrix_resolvent_ratio_eq_one_sub hComp hs).symm

-- Use the operator-norm structure locally to apply Mathlib’s inverse order theorem.
open scoped Matrix.Norms.L2Operator in
private noncomputable abbrev matrixCStarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) := {}

/-- The shifted resolvent ratio preserves the Löwner order on positive semidefinite matrices.
Math Workspace anchor: h-e88f3be544457cd4 -/
theorem matrix_resolvent_ratio_monotone {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hAB : A ≤ B) {s : ℝ} (hs : 0 < s) :
    matrix_resolvent_ratio s A ≤ matrix_resolvent_ratio s B := by
  have hB : B.PosSemidef := (hA.nonneg.trans hAB).posSemidef
  let X := s • (1 : Matrix (Fin n) (Fin n) ℂ) + A
  let Y := s • (1 : Matrix (Fin n) (Fin n) ℂ) + B
  let P := (resolvent_shift_posDef hA hs).isUnit.unit
  let Q := (resolvent_shift_posDef hB hs).isUnit.unit
  have hP : (P : Matrix (Fin n) (Fin n) ℂ) = X := (resolvent_shift_posDef hA hs).isUnit.unit_spec
  have hQ : (Q : Matrix (Fin n) (Fin n) ℂ) = Y := (resolvent_shift_posDef hB hs).isUnit.unit_spec
  have hNonneg : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ P := by
    rw [hP]
    exact (resolvent_shift_posDef hA hs).posSemidef.nonneg
  have hOrder : (P : Matrix (Fin n) (Fin n) ℂ) ≤ Q := by
    rw [hP, hQ]
    exact add_le_add_right hAB _
  have hInv : Y⁻¹ ≤ X⁻¹ := by
    have hUnitsInv : (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℂ) ≤ ↑P⁻¹ :=
      @CStarAlgebra.inv_le_inv (Matrix (Fin n) (Fin n) ℂ) (matrixCStarAlgebra n)
        Matrix.instPartialOrder Matrix.instStarOrderedRing P Q hNonneg hOrder
    simpa only [Matrix.coe_units_inv, hP, hQ] using hUnitsInv
  rw [matrix_resolvent_ratio_eq_one_sub hA hs, matrix_resolvent_ratio_eq_one_sub hB hs]
  exact one_sub_smul_antitone hs.le hInv

end MathLibrary.LinearAlgebra
