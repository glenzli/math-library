import MathLibrary.LinearAlgebra.HermitianDeterminant
import Mathlib.Analysis.MeanInequalities

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Unitary
open scoped BigOperators Matrix MatrixOrder ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Math Workspace anchor: h-9f39261da27e5c5c
The determinant root is bounded by the normalized trace, with equality precisely at the scalar identity. -/
theorem hermitian_det_root_le_mean_trace (hn : 0 < n) {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) :
    hermitian_det_root A ≤ RCLike.re A.trace / (n : ℝ) ∧
      (hermitian_det_root A = RCLike.re A.trace / (n : ℝ) ↔
        A = (RCLike.re A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) 𝕜)) := by
  let h := hA.isHermitian
  let z := h.eigenvalues
  let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  let mean := RCLike.re A.trace / (n : ℝ)
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw : ∀ i ∈ Finset.univ, 0 < w i := fun _ _ => inv_pos.mpr hnReal
  have hwSum : ∑ i, w i = 1 := by simp [w, hnReal.ne']
  have hz : ∀ i ∈ Finset.univ, 0 ≤ z i := fun i _ => hA.eigenvalues_nonneg i
  have hTrace : RCLike.re A.trace = ∑ i, z i := by
    rw [h.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  have hDet : RCLike.re A.det = ∏ i, z i := by
    rw [h.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  have hMean : ∑ i, w i * z i = mean := by
    unfold w mean
    rw [← Finset.mul_sum, hTrace, div_eq_mul_inv, mul_comm]
  have hGeom : ∏ i, z i ^ w i = hermitian_det_root A := by
    unfold w
    rw [Real.finset_prod_rpow _ _ hz, hermitian_det_root, hDet]
  have hLe := Real.geom_mean_le_arith_mean_weighted Finset.univ w z
    (fun i hi => (hw i hi).le) hwSum hz
  rw [hGeom, hMean] at hLe
  refine ⟨hLe, ?_⟩
  have hEqual := Real.geom_mean_eq_arith_mean_weighted_iff' Finset.univ w z hw hwSum hz
  rw [hGeom, hMean] at hEqual
  constructor
  · intro eq
    have hzMean (i : Fin n) := hEqual.mp eq i (Finset.mem_univ i)
    have hd : diagonal (RCLike.ofReal ∘ z) =
        algebraMap 𝕜 (Matrix (Fin n) (Fin n) 𝕜) (mean : 𝕜) := by
      rw [Matrix.algebraMap_eq_diagonal]
      congr 1
      funext i
      exact congrArg RCLike.ofReal (hzMean i)
    calc
      A = conjStarAlgAut 𝕜 _ h.eigenvectorUnitary (diagonal (RCLike.ofReal ∘ z)) :=
        h.spectral_theorem
      _ = algebraMap 𝕜 (Matrix (Fin n) (Fin n) 𝕜) (mean : 𝕜) := by
        rw [hd]
        exact (conjStarAlgAut 𝕜 _ h.eigenvectorUnitary).toAlgEquiv.commutes _
      _ = mean • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
        rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  · intro eq
    have hMeanNonneg : 0 ≤ mean := (hermitian_det_root_nonneg hA).trans hLe
    calc
      hermitian_det_root A = hermitian_det_root (mean • (1 : Matrix (Fin n) (Fin n) 𝕜)) :=
        congrArg hermitian_det_root eq
      _ = mean := by
        rw [hermitian_det_root_smul hn Matrix.PosSemidef.one hMeanNonneg]
        simp [hermitian_det_root]

private theorem re_det_eq_det_root_pow (hn : 0 < n) {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) : RCLike.re A.det = hermitian_det_root A ^ n := by
  have hDet : 0 ≤ RCLike.re A.det := (RCLike.nonneg_iff.mp hA.det_nonneg).1
  rw [hermitian_det_root, ← Real.rpow_natCast, ← Real.rpow_mul hDet,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- Math Workspace anchor: h-6f7db4f68ee3a492
The determinant is monotone in Loewner order on the positive semidefinite cone. -/
theorem hermitian_det_re_mono (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hAB : A ≤ B) : RCLike.re A.det ≤ RCLike.re B.det := by
  have hDiff : (B - A).PosSemidef := (sub_nonneg.mpr hAB).posSemidef
  have hMink := hermitian_det_root_minkowski hn hA hDiff
  rw [add_sub_cancel, add_comm] at hMink
  have hD : hermitian_det_root A ≤ hermitian_det_root B := by
    linarith only [hMink, hermitian_det_root_nonneg hDiff]
  have hB : B.PosSemidef := (hA.nonneg.trans hAB).posSemidef
  rw [re_det_eq_det_root_pow hn hA, re_det_eq_det_root_pow hn hB]
  exact pow_le_pow_left₀ (hermitian_det_root_nonneg hA) hD n

set_option maxHeartbeats 450000 in
/-- Math Workspace anchor: h-6f7db4f68ee3a492
The determinant increases strictly under a nonzero positive semidefinite increment of a positive definite matrix. -/
theorem hermitian_det_re_lt_of_le_of_ne (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hAB : A ≤ B) (hne : A ≠ B) : RCLike.re A.det < RCLike.re B.det := by
  have hDiff : (B - A).PosSemidef := (sub_nonneg.mpr hAB).posSemidef
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hDiff
  let t : ℝ := 1 / 2
  let M := t • A + t • B
  have ht : 0 < t := by norm_num [t]
  have htt : t + t = 1 := by norm_num [t]
  have hM : M.PosDef := (hA.smul ht).add (hB.smul ht)
  have hScaled : t • A ≤ t • B := by
    rw [← sub_nonneg, ← smul_sub]
    exact (hDiff.smul ht.le).nonneg
  have hMle : M ≤ B := calc
    M ≤ t • B + t • B := add_le_add hScaled le_rfl
    _ = B := by rw [← add_smul, htt, one_smul]
  have hLogLe : hermitian_log_det M ≤ hermitian_log_det B :=
    (Real.log_le_log_iff (RCLike.pos_iff.mp hM.det_pos).1 (RCLike.pos_iff.mp hB.det_pos).1).2
      (hermitian_det_re_mono hn hM.posSemidef hMle)
  have hLogStrict := (hermitian_log_det_strictConcave (𝕜 := 𝕜) (n := n)).2 hA hB hne ht ht htt
  change t * hermitian_log_det A + t * hermitian_log_det B < hermitian_log_det M at hLogStrict
  by_contra! hBLe
  have hEq := (hermitian_det_re_mono hn hA.posSemidef hAB).antisymm hBLe
  have hEqLog : hermitian_log_det A = hermitian_log_det B := congrArg Real.log hEq
  rw [hEqLog, ← add_mul, htt, one_mul] at hLogStrict
  exact (not_lt_of_ge hLogLe) hLogStrict


/-- Math Workspace anchor: h-9f39261da27e5c5c
The scalar identity uniquely maximizes the determinant at fixed nonnegative trace. -/
theorem hermitian_det_fixed_trace_maximum (hn : 0 < n) {τ : ℝ} (hτ : 0 ≤ τ) :
    let a := τ / (n : ℝ)
    let T := a • (1 : Matrix (Fin n) (Fin n) 𝕜)
    T.PosSemidef ∧ RCLike.re T.trace = τ ∧ RCLike.re T.det = a ^ n ∧
      ∀ A : Matrix (Fin n) (Fin n) 𝕜, A.PosSemidef → RCLike.re A.trace = τ →
        RCLike.re A.det ≤ a ^ n ∧ (RCLike.re A.det = a ^ n ↔ A = T) := by
  dsimp only
  let a := τ / (n : ℝ)
  let T := a • (1 : Matrix (Fin n) (Fin n) 𝕜)
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 ≤ a := div_nonneg hτ hnReal.le
  have hT : T.PosSemidef := Matrix.PosSemidef.one.smul ha
  have hTrace : RCLike.re T.trace = τ := by
    change RCLike.re (a • (1 : Matrix (Fin n) (Fin n) 𝕜)).trace = τ
    rw [Matrix.trace_smul, RCLike.smul_re, Matrix.trace_one, RCLike.natCast_re, Fintype.card_fin]
    exact div_mul_cancel₀ τ hnReal.ne'
  have hRootT : hermitian_det_root T = a := by
    change hermitian_det_root (a • (1 : Matrix (Fin n) (Fin n) 𝕜)) = a
    rw [hermitian_det_root_smul hn Matrix.PosSemidef.one ha]
    simp [hermitian_det_root]
  have hDet : RCLike.re T.det = a ^ n := by rw [re_det_eq_det_root_pow hn hT, hRootT]
  refine ⟨hT, hTrace, hDet, ?_⟩
  intro A hA hTraceA
  have hBound := hermitian_det_root_le_mean_trace hn hA
  rw [hTraceA] at hBound
  rw [re_det_eq_det_root_pow hn hA]
  exact ⟨pow_le_pow_left₀ (hermitian_det_root_nonneg hA) hBound.1 n,
    (pow_left_inj₀ (hermitian_det_root_nonneg hA) ha hn.ne').trans hBound.2⟩


/-- Math Workspace anchor: h-6f7db4f68ee3a492
Distinct Loewner-comparable singular positive semidefinite matrices can have equal determinants. -/
theorem hermitian_singular_det_monotonicity_equality :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A ≤ B ∧ A ≠ B ∧ A.det = 0 ∧ B.det = 0 := by
  let d : Fin 2 → ℂ := ![1, 0]
  let B := diagonal d
  have hB : B.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [d]
  refine ⟨0, B, Matrix.PosSemidef.zero, hB, hB.nonneg, ?_, det_zero ⟨0⟩, ?_⟩
  · intro h
    have bad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [B, d] at bad
  · simp [B, d, det_diagonal, Fin.prod_univ_two]

end MathLibrary.LinearAlgebra
