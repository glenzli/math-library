import MathLibrary.LinearAlgebra.MatrixSignSpectralProjection
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ
local notation "M₂" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

private theorem unit_shift_of_not_mem_spectrum (S : M) (z : ℂ) (hz : z ∉ spectrum ℂ S) :
    IsUnit (S - z • 1) := by
  simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using (spectrum.notMem_iff.mp hz).neg

private theorem shifted_half_plane_blocks (S : M) (z : ℂ) (k : ℕ) :
    (fromBlocks S 0 0 (-S) - z • (1 : M₂)) ^ k =
      fromBlocks ((S - z • 1) ^ k) 0 0 ((-S - z • 1) ^ k) := by
  have hShift : fromBlocks S 0 0 (-S) - z • (1 : M₂) =
      fromBlocks (S - z • 1) 0 0 (-S - z • 1) := by
    rw [← (Matrix.fromBlocks_one : fromBlocks (1 : M) 0 0 (1 : M) = (1 : M₂)),
      Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  rw [hShift, Matrix.fromBlocks_diagonal_pow]

/-- The actual spectral sign of the principal square-root block matrix. The displayed
change of basis is invertible and the spectrum of the block avoids the imaginary axis.
Math Workspace anchor: h-3d6061597dda3828 -/
theorem principal_square_root_block_sign (A S : M) (hSquare : S ^ 2 = A)
    (hS : ∀ z ∈ spectrum ℂ S, 0 < z.re) :
    let B : M₂ := fromBlocks 0 A 1 0
    let Q : M₂ := fromBlocks S (-S) 1 1
    let D : M₂ := fromBlocks S 0 0 (-S)
    let F : M₂ := fromBlocks 1 0 0 (-1)
    let C : M₂ := fromBlocks 0 S S⁻¹ 0
    IsUnit Q ∧ B * Q = Q * D ∧ C * Q = Q * F ∧
      (∀ z ∈ spectrum ℂ B, z.re ≠ 0) ∧
      ∃ hB : ∀ z, Module.End.HasEigenvalue B.mulVecLin z → z.re ≠ 0, matrix_sign B hB = C := by
  intro B Q D F C
  have hSUnit : IsUnit S := (spectrum.zero_notMem_iff ℂ).mp (fun h =>
    (lt_irrefl (0 : ℝ)) (by simpa only [Complex.zero_re] using hS 0 h))
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hSUnit
  have hSRight : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSLeft : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hHalf : (2 : ℂ)⁻¹ • ((1 : M) + 1) = 1 := by
    rw [← two_smul ℂ (1 : M), smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hRaw : Q * fromBlocks S⁻¹ (1 : M) (-S⁻¹) 1 = fromBlocks (1 + 1 : M) 0 0 (1 + 1) := by
    simp [Q, Matrix.fromBlocks_multiply, hSRight]
    exact neg_neg (1 : M)
  have hQR : Q * ((2 : ℂ)⁻¹ • fromBlocks S⁻¹ (1 : M) (-S⁻¹) 1) = 1 := by
    rw [Matrix.mul_smul, hRaw, Matrix.fromBlocks_smul, hHalf, smul_zero, Matrix.fromBlocks_one]
  have hQdet := Matrix.isUnit_det_of_right_inverse hQR
  have hQ : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQdet
  have hQRight : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hQLeft : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  have hSS : S * S = A := by simpa only [pow_two] using hSquare
  have hBQ : B * Q = Q * D := by
    simp [B, Q, D, Matrix.fromBlocks_multiply, hSS]
    exact (neg_neg A).symm
  have hCQ : C * Q = Q * F := by
    simp [C, Q, F, Matrix.fromBlocks_multiply, hSLeft]
    exact (neg_neg S).symm
  have hConj : B = Q * D * Q⁻¹ := by rw [← hBQ, mul_assoc, hQRight, mul_one]
  have hInter : Q⁻¹ * B = D * Q⁻¹ := by
    calc
      Q⁻¹ * B = (Q⁻¹ * Q) * D * Q⁻¹ := by simp only [hConj, mul_assoc]
      _ = D * Q⁻¹ := by rw [hQLeft, one_mul]
  have hSpectrum : spectrum ℂ B = spectrum ℂ D := by
    obtain ⟨u, hu⟩ := hQ
    have hInverse : Q⁻¹ = ↑u⁻¹ := Matrix.inv_eq_right_inv (by simp [← hu])
    rw [hConj, hInverse, ← hu]
    exact spectrum.units_conjugate
  have hNegative (z : ℂ) (hz : z ∈ spectrum ℂ (-S)) : z.re < 0 := by
    rw [← spectrum.neg_eq] at hz
    simpa only [Complex.neg_re, neg_pos] using hS (-z) (Set.mem_neg.mp hz)
  have hNoAxis (z : ℂ) (hz : z ∈ spectrum ℂ B) : z.re ≠ 0 := by
    rw [hSpectrum, Matrix.mem_spectrum_iff_isRoot_charpoly] at hz
    have hzSplit : z ∈ spectrum ℂ S ∨ z ∈ spectrum ℂ (-S) := by
      simpa only [D, Matrix.charpoly_fromBlocks_zero₁₂, Polynomial.IsRoot.def,
        Polynomial.eval_mul, mul_eq_zero, Matrix.mem_spectrum_iff_isRoot_charpoly] using hz
    exact hzSplit.elim (fun h => ne_of_gt (hS z h)) (fun h => ne_of_lt (hNegative z h))
  have hB (z : ℂ) (hz : Module.End.HasEigenvalue B.mulVecLin z) : z.re ≠ 0 := by
    apply hNoAxis z
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly B.mulVecLin z).mp hz
    change (B.toLin').charpoly.IsRoot z at hr
    simpa only [Matrix.charpoly_toLin'] using hr
  let k := Fintype.card (ι ⊕ ι)
  have hCoordinates (z : ℂ) (v : ι ⊕ ι → ℂ) (hv : v ∈ Module.End.maxGenEigenspace B.mulVecLin z) :
      let y := Q⁻¹ *ᵥ v
      ((S - z • 1) ^ k) *ᵥ (y ∘ Sum.inl) = 0 ∧ ((-S - z • 1) ^ k) *ᵥ (y ∘ Sum.inr) = 0 := by
    intro y
    have hSemiconj : SemiconjBy Q⁻¹ (B - z • 1) (D - z • 1) := by
      change Q⁻¹ * (B - z • 1) = (D - z • 1) * Q⁻¹
      rw [mul_sub, sub_mul, hInter, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    have hvPower : ((B - z • 1) ^ k) *ᵥ v = 0 := by
      rw [matrix_sign_maxGenEigenspace_eq_ker] at hv
      change Matrix.toLinAlgEquiv' ((B - z • 1) ^ k) v = 0
      simpa only [map_pow, map_sub, map_smul, map_one] using LinearMap.mem_ker.mp hv
    have hyPower : ((D - z • 1) ^ k) *ᵥ y = 0 := by
      change ((D - z • 1) ^ k) *ᵥ (Q⁻¹ *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, ← (hSemiconj.pow_right k).eq, ← Matrix.mulVec_mulVec,
        hvPower, Matrix.mulVec_zero]
    change ((fromBlocks S 0 0 (-S) - z • (1 : M₂)) ^ k) *ᵥ y = 0 at hyPower
    rw [shifted_half_plane_blocks, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hyPower
    exact ⟨funext fun i => congrFun hyPower (Sum.inl i), funext fun i => congrFun hyPower (Sum.inr i)⟩
  have hToBasis (v : ι ⊕ ι → ℂ) : Q *ᵥ (Q⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hQRight, Matrix.one_mulVec]
  have hAction (v : ι ⊕ ι → ℂ) : C *ᵥ v = Q *ᵥ (F *ᵥ (Q⁻¹ *ᵥ v)) := by
    calc
      C *ᵥ v = C *ᵥ (Q *ᵥ (Q⁻¹ *ᵥ v)) := congrArg _ (hToBasis v).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, hCQ, ← Matrix.mulVec_mulVec]
  have hOnPos (z : ℂ) (hz : 0 < z.re) (v : ι ⊕ ι → ℂ)
      (hv : v ∈ Module.End.maxGenEigenspace B.mulVecLin z) : C *ᵥ v = v := by
    let y := Q⁻¹ *ᵥ v
    have hInv := unit_shift_of_not_mem_spectrum (-S) z (fun h => lt_asymm hz (hNegative z h))
    have hZero : y ∘ Sum.inr = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr (hInv.pow k))
      (by rw [(hCoordinates z v hv).2, Matrix.mulVec_zero])
    have hFy : F *ᵥ y = y := by
      change fromBlocks (1 : M) 0 0 (-1) *ᵥ y = y
      rw [Matrix.fromBlocks_mulVec]
      funext i
      cases i with
      | inl j => simp [Function.comp_apply]
      | inr j =>
        have hj := congrFun hZero j
        change y (Sum.inr j) = 0 at hj
        simp [hZero, hj]
    have hRecover : Q *ᵥ y = v := hToBasis v
    calc
      C *ᵥ v = Q *ᵥ (F *ᵥ y) := hAction v
      _ = v := by rw [hFy, hRecover]
  have hOnNeg (z : ℂ) (hz : z.re < 0) (v : ι ⊕ ι → ℂ)
      (hv : v ∈ Module.End.maxGenEigenspace B.mulVecLin z) : C *ᵥ v = -v := by
    let y := Q⁻¹ *ᵥ v
    have hInv := unit_shift_of_not_mem_spectrum S z (fun h => lt_asymm hz (hS z h))
    have hZero : y ∘ Sum.inl = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr (hInv.pow k))
      (by rw [(hCoordinates z v hv).1, Matrix.mulVec_zero])
    have hFy : F *ᵥ y = -y := by
      change fromBlocks (1 : M) 0 0 (-1) *ᵥ y = -y
      rw [Matrix.fromBlocks_mulVec]
      funext i
      cases i with
      | inl j =>
        have hj := congrFun hZero j
        change y (Sum.inl j) = 0 at hj
        simp [hZero, hj]
      | inr j =>
        simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec, Matrix.one_mulVec]
        rfl
    have hRecover : Q *ᵥ y = v := hToBasis v
    calc
      C *ᵥ v = Q *ᵥ (F *ᵥ y) := hAction v
      _ = -v := by rw [hFy, Matrix.mulVec_neg, hRecover]
  have hPosSpace : matrix_sign_positive_space B ≤ LinearMap.ker (C.mulVecLin - 1) := by
    refine iSup_le fun z => iSup_le fun hz v hv => ?_
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hOnPos z hz v hv))
  have hNegSpace : matrix_sign_negative_space B ≤ LinearMap.ker (C.mulVecLin + 1) := by
    refine iSup_le fun z => iSup_le fun hz v hv => ?_
    exact LinearMap.mem_ker.mpr (eq_neg_iff_add_eq_zero.mp (hOnNeg z hz v hv))
  have hComplete : C.mulVecLin = matrix_sign_operator B hB := by
    apply matrix_sign_operator_unique B hB
    · intro v hv
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hPosSpace hv))
    · intro v hv
      exact eq_neg_iff_add_eq_zero.mpr (LinearMap.mem_ker.mp (hNegSpace hv))
  refine ⟨hQ, hBQ, hCQ, hNoAxis, hB, ?_⟩
  unfold matrix_sign
  rw [← hComplete]
  exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' C

end MathLibrary.LinearAlgebra
