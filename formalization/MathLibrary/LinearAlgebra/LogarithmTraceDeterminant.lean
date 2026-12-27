import MathLibrary.LinearAlgebra.HermitianDeterminant
import MathLibrary.LinearAlgebra.LogarithmOperatorConcavity

/-!
# The trace and determinant of the matrix logarithm

Unitary diagonalization identifies the trace of the logarithm with the
logarithm of the determinant. The resolvent integral gives an order proof
that passes through the positive trace map and scalar exponentiation.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

local instance traceLogMatrixRealNormedSpace (n : ℕ) :
    NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin n) (Fin n) ℂ)

local instance traceLogMatrixCStarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where

/-- The matrix logarithm has trace equal to the real sum of the logarithms of the eigenvalues.
Math Workspace anchor: h-2c2d9f0da519dbfe -/
theorem trace_matrix_log_eq_eigenvalue_log_sum {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) :
    trace (CFC.log A) = ((∑ i, Real.log (hA.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  have hCfc : CFC.log A = hA.isHermitian.cfc Real.log := hA.isHermitian.cfc_eq Real.log
  rw [hCfc, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    hU, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]
  rfl

/-- The trace of the actual matrix logarithm equals the logarithm of the positive determinant.
Math Workspace anchor: h-2c2d9f0da519dbfe -/
theorem trace_matrix_log_eq_log_det {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    trace (CFC.log A) = (hermitian_log_det A : ℂ) := by
  have hProduct : hermitian_log_det A = ∑ i, Real.log (hA.isHermitian.eigenvalues i) := by
    rw [hermitian_log_det, hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod,
      RCLike.ofReal_re, Real.log_prod]
    exact fun i _ => (hA.eigenvalues_pos i).ne'
  rw [trace_matrix_log_eq_eigenvalue_log_sum hA, hProduct]

private theorem matrix_log_kernel_order {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    matrix_log_kernel s A ≤ matrix_log_kernel s B := by
  let X := A + s • (1 : Matrix (Fin n) (Fin n) ℂ)
  let Y := B + s • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hsℂ : 0 ≤ algebraMap ℝ ℂ s := Complex.zero_le_real.mpr hs
  have hsI : (s • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
    simpa only [algebraMap_smul] using (Matrix.PosSemidef.one (R := ℂ) (n := Fin n)).smul hsℂ
  have hX : X.PosDef := hA.add_posSemidef hsI
  have hY : Y.PosDef := hB.add_posSemidef hsI
  let U := hX.isUnit.unit
  let V := hY.isUnit.unit
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) = X := hX.isUnit.unit_spec
  have hV : (V : Matrix (Fin n) (Fin n) ℂ) = Y := hY.isUnit.unit_spec
  have hNonneg : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ U := hU ▸ hX.posSemidef.nonneg
  have hOrder : (U : Matrix (Fin n) (Fin n) ℂ) ≤ V := by
    rw [hU, hV]
    exact add_le_add hAB le_rfl
  have hInv : Y⁻¹ ≤ X⁻¹ := by
    have hUnitInv : (↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ) ≤ ↑U⁻¹ :=
      @CStarAlgebra.inv_le_inv (Matrix (Fin n) (Fin n) ℂ) (traceLogMatrixCStarAlgebra n)
        Matrix.instPartialOrder Matrix.instStarOrderedRing U V hNonneg hOrder
    simpa only [Matrix.coe_units_inv, hU, hV] using hUnitInv
  unfold matrix_log_kernel
  exact sub_le_sub le_rfl hInv

/-- The resolvent integral proves operator logarithm order, and positive trace and exponentiation give determinant order.
Math Workspace anchor: h-e4bfa163a7c61082 -/
theorem matrix_log_trace_det_order_via_resolvent {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    CFC.log A ≤ CFC.log B ∧ trace (CFC.log A) ≤ trace (CFC.log B) ∧ A.det ≤ B.det := by
  obtain ⟨hIntA, hLogA⟩ := matrix_log_resolvent_integral hA
  obtain ⟨hIntB, hLogB⟩ := matrix_log_resolvent_integral hB
  have hLog : CFC.log A ≤ CFC.log B := by
    rw [hLogA, hLogB]
    refine integral_mono_ae hIntA hIntB ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact matrix_log_kernel_order hA hB hAB hs.le
  have hTrace : trace (CFC.log A) ≤ trace (CFC.log B) :=
    (Matrix.tracePositiveLinearMap (Fin n) ℝ ℂ).monotone hLog
  have hLogDet : hermitian_log_det A ≤ hermitian_log_det B := by
    rwa [trace_matrix_log_eq_log_det hA, trace_matrix_log_eq_log_det hB, Complex.real_le_real] at hTrace
  have hApos := Complex.pos_iff.mp hA.det_pos
  have hBpos := Complex.pos_iff.mp hB.det_pos
  have hDetRe := Real.exp_le_exp.mpr hLogDet
  change Real.exp (Real.log A.det.re) ≤ Real.exp (Real.log B.det.re) at hDetRe
  rw [Real.exp_log hApos.1, Real.exp_log hBpos.1] at hDetRe
  exact ⟨hLog, hTrace, Complex.le_def.mpr ⟨hDetRe, hApos.2.symm.trans hBpos.2⟩⟩

end

end MathLibrary.LinearAlgebra
