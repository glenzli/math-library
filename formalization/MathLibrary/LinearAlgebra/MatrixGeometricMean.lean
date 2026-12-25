import MathLibrary.LinearAlgebra.PositiveMatrixOrder
import MathLibrary.LinearAlgebra.MatrixSquareRootPerturbation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Positive matrix geometric means

The real matrix midpoint is the positive Riccati solution and the greatest feasible
symmetric off-diagonal block. The weighted path is equivariant under congruence and
lies between the harmonic and arithmetic means in Löwner order.
-/

open Matrix Set Function RCLike
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
  MathLibrary.LinearAlgebra.MatrixSquareRootPerturbation

namespace MathLibrary.LinearAlgebra.MatrixGeometricMean

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev M := Matrix n n ℝ
private abbrev H (A : M (n := n)) := CFC.sqrt A

/-- The second argument after congruence by the inverse positive square root of the first. -/
def normalized (A B : Matrix n n ℝ) : Matrix n n ℝ := (H A)⁻¹ * B * (H A)⁻¹

/-- The positive geometric mean of two positive definite real matrices. -/
def geometric_mean (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  H A * CFC.sqrt (normalized A B) * H A

/-- The weighted positive geometric mean, computed by taking a power after congruence. -/
def weighted_geometric_mean (A B : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  H A * CFC.rpow (normalized A B) t * H A

private theorem root_pos {A : Matrix n n ℝ} (hA : A.PosDef) : (H A).PosDef :=
  hA.isStrictlyPositive.sqrt.posDef

private theorem inv_mul_cancel {A : Matrix n n ℝ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private theorem mul_inv_cancel {A : Matrix n n ℝ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private theorem cancel_sandwich (R X : Matrix n n ℝ) (hR : IsUnit R) :
    R * (R⁻¹ * X * R⁻¹) * R = X := by
  calc
    _ = (R * R⁻¹) * X * (R⁻¹ * R) := by noncomm_ring
    _ = X := by rw [mul_inv_cancel hR, inv_mul_cancel hR, one_mul, mul_one]

private theorem cancel_sandwich_inv (R X : Matrix n n ℝ) (hR : IsUnit R) :
    R⁻¹ * (R * X * R) * R⁻¹ = X := by
  calc
    _ = (R⁻¹ * R) * X * (R * R⁻¹) := by noncomm_ring
    _ = X := by rw [mul_inv_cancel hR, inv_mul_cancel hR, one_mul, mul_one]

private theorem sandwich_pos {R X : Matrix n n ℝ} (hR : R.IsHermitian) (hRu : IsUnit R)
    (hX : X.PosDef) : (R * X * R).PosDef := by
  simpa only [star_eq_conjTranspose, hR.eq] using hRu.posDef_star_right_conjugate_iff.mpr hX

omit [DecidableEq n] in
private theorem sandwich_nonneg {R X : Matrix n n ℝ} (hR : R.IsHermitian)
    (hX : X.PosSemidef) : (R * X * R).PosSemidef := by
  simpa only [hR.eq] using hX.mul_mul_conjTranspose_same R

omit [DecidableEq n] in
private theorem sandwich_le {R X Y : Matrix n n ℝ} (hR : R.IsHermitian)
    (h : X ≤ Y) : R * X * R ≤ R * Y * R := by
  apply Matrix.le_iff.mpr
  rw [← sub_mul, ← mul_sub]
  exact sandwich_nonneg hR (Matrix.le_iff.mp h)

private theorem normalized_pos {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (normalized A B).PosDef :=
  sandwich_pos (root_pos hA).inv.1 (root_pos hA).inv.isUnit hB

private theorem root_inverse_sq {A : Matrix n n ℝ} (hA : A.PosDef) :
    (H A)⁻¹ * (H A)⁻¹ = A⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

private theorem root_mul_inverse_mul_root {A : Matrix n n ℝ} (hA : A.PosDef) :
    H A * A⁻¹ * H A = 1 := by
  rw [← root_inverse_sq hA]
  calc
    _ = (H A * (H A)⁻¹) * ((H A)⁻¹ * H A) := by noncomm_ring
    _ = _ := by rw [mul_inv_cancel (root_pos hA).isUnit, inv_mul_cancel (root_pos hA).isUnit, mul_one]

/-- The geometric mean is positive definite. -/
theorem geometric_mean_posDef {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (geometric_mean A B).PosDef :=
  sandwich_pos (root_pos hA).1 (root_pos hA).isUnit (root_pos (normalized_pos hA hB))

/-- The positive geometric mean satisfies the Riccati equation. -/
theorem geometric_mean_riccati {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    geometric_mean A B * A⁻¹ * geometric_mean A B = B := by
  let R := H (normalized A B)
  change (H A * R * H A) * A⁻¹ * (H A * R * H A) = B
  calc
    _ = H A * R * (H A * A⁻¹ * H A) * R * H A := by noncomm_ring
    _ = H A * (R * R) * H A := by rw [root_mul_inverse_mul_root hA, mul_one, ← mul_assoc]
    _ = B := by
      rw [show R * R = normalized A B from CFC.sqrt_mul_sqrt_self _ (normalized_pos hA hB).posSemidef.nonneg]
      exact cancel_sandwich _ _ (root_pos hA).isUnit

/-- The Riccati equation has exactly one positive definite solution. -/
theorem geometric_mean_unique {A B X : Matrix n n ℝ} (hA : A.PosDef)
    (hX : X.PosDef) (hEq : X * A⁻¹ * X = B) : X = geometric_mean A B := by
  let R := H A
  let Y := R⁻¹ * X * R⁻¹
  have hY : Y.PosDef := sandwich_pos (root_pos hA).inv.1 (root_pos hA).inv.isUnit hX
  have hSquare : Y * Y = normalized A B := by
    change (R⁻¹ * X * R⁻¹) * (R⁻¹ * X * R⁻¹) = _
    calc
      _ = R⁻¹ * (X * (R⁻¹ * R⁻¹) * X) * R⁻¹ := by noncomm_ring
      _ = _ := by rw [root_inverse_sq hA, hEq]; rfl
  have hRoot : CFC.sqrt (normalized A B) = Y := CFC.sqrt_unique hSquare hY.posSemidef.nonneg
  rw [geometric_mean, hRoot]
  exact (cancel_sandwich R X (root_pos hA).isUnit).symm

private theorem block_criterion {A B X : Matrix n n ℝ} (hA : A.PosDef) (hX : X.IsHermitian) :
    (Matrix.fromBlocks A X X B).PosSemidef ↔ (B - X * A⁻¹ * X).PosSemidef := by
  letI := hA.isUnit.invertible
  simpa only [hX.eq] using Matrix.PosDef.fromBlocks₁₁ X B hA

private theorem self_le_sqrt_sq {Y : Matrix n n ℝ} (hY : Y.IsHermitian) :
    Y ≤ CFC.sqrt (Y * Y) := by
  have hAbs : CFC.abs Y = CFC.sqrt (Y * Y) := by
    rw [CFC.abs, hY.isSelfAdjoint.star_eq]
  rw [← hAbs, CFC.abs_eq_cfc_norm Y hY.isSelfAdjoint]
  conv_lhs => rw [← cfc_id ℝ Y hY.isSelfAdjoint]
  exact cfc_mono (fun x _ => Real.le_norm_self x)

private theorem normalized_square_le {A B X : Matrix n n ℝ}
    (hA : A.PosDef) (hSchur : (B - X * A⁻¹ * X).PosSemidef) :
    normalized A X * normalized A X ≤ normalized A B := by
  apply Matrix.le_iff.mpr
  let R := H A
  change (R⁻¹ * B * R⁻¹ - (R⁻¹ * X * R⁻¹) * (R⁻¹ * X * R⁻¹)).PosSemidef
  rw [← root_inverse_sq hA] at hSchur
  have h := sandwich_nonneg (root_pos hA).inv.1 hSchur
  change (R⁻¹ * (B - X * (R⁻¹ * R⁻¹) * X) * R⁻¹).PosSemidef at h
  convert h using 1
  noncomm_ring

/-- The geometric mean is the greatest Hermitian feasible off-diagonal block under Löwner order. -/
theorem geometric_mean_greatest_block {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    IsGreatest {X : Matrix n n ℝ | X.IsHermitian ∧ (Matrix.fromBlocks A X X B).PosSemidef}
      (geometric_mean A B) := by
  have hG := geometric_mean_posDef hA hB
  refine ⟨⟨hG.1, (block_criterion hA hG.1).mpr ?_⟩, ?_⟩
  · rw [geometric_mean_riccati hA hB, sub_self]
    exact Matrix.PosSemidef.zero
  · rintro X ⟨hX, hBlock⟩
    let Y := normalized A X
    have hY : Y.IsHermitian := by
      change ((H A)⁻¹ * X * (H A)⁻¹)ᴴ = (H A)⁻¹ * X * (H A)⁻¹
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (root_pos hA).inv.1.eq, hX.eq]
      exact (Matrix.mul_assoc _ _ _).symm
    have hsq : (Y * Y).PosSemidef := by
      simpa only [hY.eq] using Matrix.posSemidef_conjTranspose_mul_self Y
    have hYC := normalized_square_le hA ((block_criterion hA hX).mp hBlock)
    have h := (self_le_sqrt_sq hY).trans
      (MatrixSquareRootPerturbation.real_square_root_monotone hsq hYC)
    have h' := sandwich_le (root_pos hA).1 h
    change H A * ((H A)⁻¹ * X * (H A)⁻¹) * H A ≤ geometric_mean A B at h'
    rwa [cancel_sandwich _ _ (root_pos hA).isUnit] at h'


omit [Fintype n] [DecidableEq n] in
private theorem block_swap {A B X : Matrix n n ℝ} (h : (Matrix.fromBlocks A X X B).PosSemidef) :
    (Matrix.fromBlocks B X X A).PosSemidef := by
  simpa only [Equiv.sumComm_apply, Matrix.fromBlocks_submatrix_sum_swap_sum_swap] using
    (Matrix.posSemidef_submatrix_equiv (Equiv.sumComm n n)).mpr h

/-- Symmetry of the positive geometric mean. -/
theorem geometric_mean_comm {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    geometric_mean A B = geometric_mean B A := by
  have hAB := geometric_mean_greatest_block hA hB
  have hBA := geometric_mean_greatest_block hB hA
  exact le_antisymm (hBA.2 ⟨hAB.1.1, block_swap hAB.1.2⟩)
    (hAB.2 ⟨hBA.1.1, block_swap hBA.1.2⟩)

/-- Congruence equivariance for every invertible real change of coordinates. -/
theorem geometric_mean_congruence {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {S : Matrix n n ℝ} (hS : IsUnit S) :
    geometric_mean (Sᴴ*A*S) (Sᴴ*B*S) = Sᴴ * geometric_mean A B * S := by
  have hPos (Z : Matrix n n ℝ) (hZ : Z.PosDef) : (Sᴴ*Z*S).PosDef :=
    hS.posDef_star_left_conjugate_iff.mpr hZ
  symm
  apply geometric_mean_unique (hPos A hA) (hPos _ (geometric_mean_posDef hA hB))
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  let X := geometric_mean A B
  have hSC : IsUnit Sᴴ := hS.star
  change (Sᴴ * X * S) * (S⁻¹ * (A⁻¹ * Sᴴ⁻¹)) * (Sᴴ * X * S) = _
  calc
    _ = Sᴴ * (X * (S * S⁻¹) * A⁻¹ * (Sᴴ⁻¹ * Sᴴ) * X) * S := by noncomm_ring
    _ = Sᴴ * (X * A⁻¹ * X) * S := by rw [mul_inv_cancel hS, inv_mul_cancel hSC, mul_one, mul_one]
    _ = _ := by rw [show X * A⁻¹ * X = B from geometric_mean_riccati hA hB]

omit [DecidableEq n] in
private theorem block_diag_posSemidef {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change (Matrix.fromBlocks A 0 0 B)ᴴ = _
    rw [Matrix.fromBlocks_conjTranspose, hA.1.eq, hB.1.eq, Matrix.conjTranspose_zero]
  · intro x
    have hx : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
      funext i
      cases i <;> rfl
    rw [Matrix.fromBlocks_mulVec, hx, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

/-- The positive geometric mean is jointly monotone on the positive definite cone. -/
theorem geometric_mean_le_geometric_mean {A B C D : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (hD : D.PosDef) (hAC : A ≤ C) (hBD : B ≤ D) :
    geometric_mean A B ≤ geometric_mean C D := by
  have hOld := (geometric_mean_greatest_block hA hB).1
  apply (geometric_mean_greatest_block hC hD).2
  refine ⟨hOld.1, ?_⟩
  have hAdd := hOld.2.add (block_diag_posSemidef (Matrix.le_iff.mp hAC) (Matrix.le_iff.mp hBD))
  have hAC' : A + (C-A) = C := by abel
  have hBD' : B + (D-B) = D := by abel
  simpa only [Matrix.fromBlocks_add, hAC', hBD', add_zero] using hAdd

/-- The geometric mean of a positive definite matrix with itself is that matrix. -/
theorem geometric_mean_self {A : Matrix n n ℝ} (hA : A.PosDef) : geometric_mean A A = A := by
  symm
  apply geometric_mean_unique hA hA
  rw [mul_inv_cancel hA.isUnit, one_mul]


private theorem normalized_one_left {B : Matrix n n ℝ} : normalized 1 B = B := by
  simp [normalized, H]

private theorem normalized_self {A : Matrix n n ℝ} (hA : A.PosDef) : normalized A A = 1 := by
  have h := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  unfold normalized
  let R := H A
  change R⁻¹ * A * R⁻¹ = 1
  calc
    _ = R⁻¹ * (R * R) * R⁻¹ := congrArg (fun Z => R⁻¹ * Z * R⁻¹) h.symm
    _ = (R⁻¹ * R) * (R * R⁻¹) := by noncomm_ring
    _ = _ := by rw [mul_inv_cancel (root_pos hA).isUnit, inv_mul_cancel (root_pos hA).isUnit, one_mul]

private theorem normalized_one_right {A : Matrix n n ℝ} (hA : A.PosDef) : normalized A 1 = A⁻¹ := by
  unfold normalized
  rw [mul_one, root_inverse_sq hA]

private theorem pow_pos {A : Matrix n n ℝ} (hA : A.PosDef) (t : ℝ) : (CFC.rpow A t).PosDef :=
  (hA.isStrictlyPositive.rpow A t).posDef

private theorem pow_inverse {A : Matrix n n ℝ} (hA : A.PosDef) (t : ℝ) :
    CFC.rpow A⁻¹ t = CFC.rpow A (-t) := by
  obtain ⟨U, hU⟩ := hA.isUnit
  have hInv : (↑U⁻¹ : Matrix n n ℝ) = A⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hU, Ring.inverse_unit]
  have hUpos : (0 : Matrix n n ℝ) ≤ (U : Matrix n n ℝ) := hU ▸ hA.posSemidef.nonneg
  have h := CFC.rpow_neg U t hUpos
  rw [hInv, hU] at h
  exact h.symm

private theorem inverse_pow {A : Matrix n n ℝ} (hA : A.PosDef) (t : ℝ) :
    (CFC.rpow A t)⁻¹ = CFC.rpow A (-t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [CFC.rpow_zero A hA.posSemidef.nonneg]
  · rw [Matrix.nonsing_inv_eq_ringInverse]
    exact CFC.inverse_rpow A t ht hA.isStrictlyPositive

/-- Both endpoints and the half-weight midpoint agree with the unweighted definitions. -/
theorem weighted_geometric_mean_endpoints {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    weighted_geometric_mean A B 0 = A ∧ weighted_geometric_mean A B 1 = B ∧
      weighted_geometric_mean A B (1/2) = geometric_mean A B := by
  have hC := normalized_pos hA hB
  refine ⟨?_, ?_, ?_⟩
  · rw [weighted_geometric_mean, CFC.rpow_eq_pow, CFC.rpow_zero _ hC.posSemidef.nonneg, mul_one]
    exact CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  · rw [weighted_geometric_mean, CFC.rpow_eq_pow, CFC.rpow_one _ hC.posSemidef.nonneg]
    exact cancel_sandwich _ _ (root_pos hA).isUnit
  · rw [weighted_geometric_mean, geometric_mean, CFC.sqrt_eq_rpow]
    rfl

theorem weighted_geometric_mean_posDef {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (weighted_geometric_mean A B t).PosDef :=
  sandwich_pos (root_pos hA).1 (root_pos hA).isUnit (pow_pos (normalized_pos hA hB) t)

private theorem rpow_spectral {A : Matrix n n ℝ} (hA : A.PosDef) (t : ℝ) :
    CFC.rpow A t = (hA.1.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i => hA.1.eigenvalues i ^ t) *
        (↑(star hA.1.eigenvectorUnitary) : Matrix n n ℝ) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, hA.1.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private theorem continuousOn_scalar_rpow (t : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ t) (Ioi 0) := by
  intro x hx
  exact (Real.continuousAt_rpow_const x t (.inl hx.ne')).continuousWithinAt

private theorem spectrum_pos {A : Matrix n n ℝ} (hA : A.PosDef) : spectrum ℝ A ⊆ Ioi 0 :=
  fun _ hx => hA.isStrictlyPositive.spectrum_pos hx

private theorem rpow_unitary_congruence {A : Matrix n n ℝ} (hA : A.PosDef)
    (U : unitary (Matrix n n ℝ)) (t : ℝ) :
    CFC.rpow ((↑(star U) : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) t =
      (↑(star U) : Matrix n n ℝ) * CFC.rpow A t * (U : Matrix n n ℝ) := by
  let φ := (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star U))
  have hφ : Continuous φ := by
    change Continuous (fun X : Matrix n n ℝ => (↑(star U) : Matrix n n ℝ) * X * (U : Matrix n n ℝ))
    fun_prop
  have hU : IsUnit (U : Matrix n n ℝ) := Unitary.isUnit_coe
  have hφA : (φ A).PosDef := hU.posDef_star_left_conjugate_iff.mpr hA
  change CFC.rpow (φ A) t = φ (CFC.rpow A t)
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hφA.posSemidef.nonneg,
    CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA.posSemidef.nonneg]
  exact (StarAlgHomClass.map_cfc φ (fun x : ℝ => x ^ t) A
    ((continuousOn_scalar_rpow t).mono (spectrum_pos hA)) hφ hA.1.isSelfAdjoint hφA.1.isSelfAdjoint).symm

/-- The positive weighted geometric mean is equivariant under invertible real congruence. -/
theorem weighted_geometric_mean_congruence {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {S : Matrix n n ℝ} (hS : IsUnit S) (t : ℝ) :
    weighted_geometric_mean (Sᴴ*A*S) (Sᴴ*B*S) t = Sᴴ * weighted_geometric_mean A B t * S := by
  let A' := Sᴴ*A*S
  let B' := Sᴴ*B*S
  let R := H A
  let P := H A'
  let Q := R * S * P⁻¹
  have hA' : A'.PosDef := hS.posDef_star_left_conjugate_iff.mpr hA
  have hR := root_pos hA
  have hP := root_pos hA'
  have hQAdj : Qᴴ = P⁻¹ * Sᴴ * R := by
    change (R * S * P⁻¹)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.inv.1.eq, hR.1.eq, mul_assoc]
  have hQA : Qᴴ * Q = 1 := by
    rw [hQAdj]
    change (P⁻¹ * Sᴴ * R) * (R * S * P⁻¹) = 1
    calc
      _ = P⁻¹ * (Sᴴ * (R * R) * S) * P⁻¹ := by noncomm_ring
      _ = P⁻¹ * (P * P) * P⁻¹ := by
        rw [show R*R = A from CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg,
          show P*P = A' from CFC.sqrt_mul_sqrt_self _ hA'.posSemidef.nonneg]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by noncomm_ring
      _ = 1 := by rw [inv_mul_cancel hP.isUnit, mul_inv_cancel hP.isUnit, one_mul]
  let U : unitary (Matrix n n ℝ) :=
    ⟨Q, Matrix.mem_unitaryGroup_iff'.mpr hQA⟩
  have hNormalize : normalized A' B' = Qᴴ * normalized A B * Q := by
    rw [hQAdj]
    change P⁻¹ * (Sᴴ * B * S) * P⁻¹ = P⁻¹ * Sᴴ * R * (R⁻¹ * B * R⁻¹) * (R * S * P⁻¹)
    rw [show P⁻¹ * Sᴴ * R * (R⁻¹ * B * R⁻¹) * (R * S * P⁻¹) =
      P⁻¹ * Sᴴ * (R * R⁻¹) * B * (R⁻¹ * R) * S * P⁻¹ by noncomm_ring,
      mul_inv_cancel hR.isUnit, inv_mul_cancel hR.isUnit, mul_one, mul_one]
    noncomm_ring
  have hPower : CFC.rpow (normalized A' B') t = Qᴴ * CFC.rpow (normalized A B) t * Q := by
    rw [hNormalize]
    exact rpow_unitary_congruence (normalized_pos hA hB) U t
  change P * CFC.rpow (normalized A' B') t * P = Sᴴ * (R * CFC.rpow (normalized A B) t * R) * S
  rw [hPower, hQAdj]
  change P * (P⁻¹ * Sᴴ * R * CFC.rpow (normalized A B) t * (R * S * P⁻¹)) * P = _
  rw [show P * (P⁻¹ * Sᴴ * R * CFC.rpow (normalized A B) t * (R * S * P⁻¹)) * P =
    (P * P⁻¹) * Sᴴ * R * CFC.rpow (normalized A B) t * R * S * (P⁻¹ * P) by noncomm_ring,
    mul_inv_cancel hP.isUnit, inv_mul_cancel hP.isUnit, one_mul, mul_one]
  noncomm_ring


/-- The weighted mean is a continuous path in its scalar weight. -/
theorem weighted_geometric_mean_continuous {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Continuous (weighted_geometric_mean A B) := by
  let C := normalized A B
  have hC := normalized_pos hA hB
  let U := hC.1.eigenvectorUnitary
  have hFun : weighted_geometric_mean A B =
      fun t => H A * ((U : Matrix n n ℝ) *
        Matrix.diagonal (fun i => hC.1.eigenvalues i ^ t) * (↑(star U) : Matrix n n ℝ)) * H A := by
    funext t
    rw [weighted_geometric_mean, rpow_spectral hC]
  rw [hFun]
  have hD : Continuous (fun t : ℝ => Matrix.diagonal (fun i => hC.1.eigenvalues i ^ t)) :=
    (continuous_pi fun i => Real.continuous_const_rpow (hC.eigenvalues_pos i).ne').matrix_diagonal
  exact (continuous_const.mul ((continuous_const.mul hD).mul continuous_const)).mul continuous_const

private theorem power_power {A : Matrix n n ℝ} (hA : A.PosDef) (s t : ℝ) :
    CFC.rpow (CFC.rpow A s) t = CFC.rpow A (s*t) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [CFC.rpow_zero A hA.posSemidef.nonneg]
  · exact CFC.rpow_rpow A s t hs hA.isStrictlyPositive

private theorem sqrt_power {A : Matrix n n ℝ} (hA : A.PosDef) (s : ℝ) :
    H (CFC.rpow A s) = CFC.rpow A (s/2) := by
  rw [H, CFC.sqrt_eq_rpow, ← CFC.rpow_eq_pow]
  simpa only [div_eq_mul_inv, one_mul] using power_power hA s (1/2)

private theorem normalized_injective {A : Matrix n n ℝ} (hA : A.PosDef) :
    Injective (normalized A) := by
  intro X Y h
  have e := congrArg (fun Z => H A * Z * H A) h
  change H A * ((H A)⁻¹ * X * (H A)⁻¹) * H A = H A * ((H A)⁻¹ * Y * (H A)⁻¹) * H A at e
  rwa [cancel_sandwich _ _ (root_pos hA).isUnit, cancel_sandwich _ _ (root_pos hA).isUnit] at e

private theorem normalized_le_iff {A X Y : Matrix n n ℝ} (hA : A.PosDef) :
    normalized A X ≤ normalized A Y ↔ X ≤ Y := by
  constructor
  · intro h
    have e := sandwich_le (root_pos hA).1 h
    change H A * ((H A)⁻¹ * X * (H A)⁻¹) * H A ≤ H A * ((H A)⁻¹ * Y * (H A)⁻¹) * H A at e
    rwa [cancel_sandwich _ _ (root_pos hA).isUnit, cancel_sandwich _ _ (root_pos hA).isUnit] at e
  · exact sandwich_le (root_pos hA).inv.1

private theorem normalized_weighted {A X Y : Matrix n n ℝ}
    (hA : A.PosDef) (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ) :
    normalized A (weighted_geometric_mean X Y t) =
      weighted_geometric_mean (normalized A X) (normalized A Y) t := by
  have h := weighted_geometric_mean_congruence hX hY (root_pos hA).inv.isUnit t
  simpa only [(root_pos hA).inv.1.eq, normalized] using h.symm

private theorem normalized_weighted_base {A B : Matrix n n ℝ} (hA : A.PosDef) (s : ℝ) :
    normalized A (weighted_geometric_mean A B s) = CFC.rpow (normalized A B) s :=
  cancel_sandwich_inv _ _ (root_pos hA).isUnit

private theorem power_add {C : Matrix n n ℝ} (hC : C.PosDef) (s t : ℝ) :
    CFC.rpow C (s+t) = CFC.rpow C s * CFC.rpow C t := CFC.rpow_add hC.isUnit

/-- The weighted mean between two powers of one positive definite matrix is the
power at the interpolated exponent. -/
theorem weighted_geometric_mean_same_powers {C : Matrix n n ℝ} (hC : C.PosDef) (s u t : ℝ) :
    weighted_geometric_mean (CFC.rpow C s) (CFC.rpow C u) t = CFC.rpow C ((1-t)*s+t*u) := by
  rw [weighted_geometric_mean, normalized, sqrt_power hC]
  rw [inverse_pow hC, ← power_add hC, ← power_add hC, power_power hC,
    ← power_add hC, ← power_add hC]
  congr 1
  ring

/-- On a single weighted geometric-mean path, taking a weighted mean interpolates
the two parameters. -/
theorem weighted_geometric_mean_same_path {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (s u t : ℝ) :
    weighted_geometric_mean (weighted_geometric_mean A B s) (weighted_geometric_mean A B u) t =
      weighted_geometric_mean A B ((1-t)*s+t*u) := by
  apply normalized_injective hA
  rw [normalized_weighted hA (weighted_geometric_mean_posDef hA hB s)
    (weighted_geometric_mean_posDef hA hB u), normalized_weighted_base hA,
    normalized_weighted_base hA, normalized_weighted_base hA]
  exact weighted_geometric_mean_same_powers (normalized_pos hA hB) s u t

private theorem weighted_left_one (B : Matrix n n ℝ) (t : ℝ) :
    weighted_geometric_mean 1 B t = CFC.rpow B t := by
  simp only [weighted_geometric_mean, normalized_one_left, H, CFC.sqrt_one, one_mul, mul_one]

private theorem weighted_right_one {B : Matrix n n ℝ} (hB : B.PosDef) (t : ℝ) :
    weighted_geometric_mean B 1 t = CFC.rpow B (1-t) := by
  have h := weighted_geometric_mean_same_powers hB 1 0 t
  rw [CFC.rpow_eq_pow, CFC.rpow_one B hB.posSemidef.nonneg,
    CFC.rpow_eq_pow, CFC.rpow_zero B hB.posSemidef.nonneg, mul_one, mul_zero, add_zero] at h
  exact h

/-- Exchanging the inputs reverses the weight. -/
theorem weighted_geometric_mean_comm {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    weighted_geometric_mean A B t = weighted_geometric_mean B A (1-t) := by
  apply normalized_injective hA
  rw [normalized_weighted hA hA hB, normalized_weighted hA hB hA, normalized_self hA, weighted_left_one,
    weighted_right_one (normalized_pos hA hB)]
  congr 1
  ring

/-- Monotonicity in the second argument for weights in the closed unit interval. -/
theorem weighted_geometric_mean_mono_right {A B D : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hD : D.PosDef) (hBD : B ≤ D) {t : ℝ} (ht : t ∈ Icc 0 1) :
    weighted_geometric_mean A B t ≤ weighted_geometric_mean A D t := by
  rcases eq_or_lt_of_le ht.1 with h0 | ht0
  · subst t
    rw [(weighted_geometric_mean_endpoints hA hB).1, (weighted_geometric_mean_endpoints hA hD).1]
  · rcases eq_or_lt_of_le ht.2 with h1 | ht1
    · subst t
      rw [(weighted_geometric_mean_endpoints hA hB).2.1, (weighted_geometric_mean_endpoints hA hD).2.1]
      exact hBD
    · unfold weighted_geometric_mean
      apply sandwich_le (root_pos hA).1
      exact PositiveMatrixOrder.fractional_power_mono (normalized_pos hA hB).posSemidef
        (sandwich_le (root_pos hA).inv.1 hBD) ⟨ht0, ht1⟩

/-- Monotonicity in the first argument for weights in the closed unit interval. -/
theorem weighted_geometric_mean_mono_left {A B C : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (hAC : A ≤ C) {t : ℝ} (ht : t ∈ Icc 0 1) :
    weighted_geometric_mean A B t ≤ weighted_geometric_mean C B t := by
  rw [weighted_geometric_mean_comm hA hB, weighted_geometric_mean_comm hC hB]
  exact weighted_geometric_mean_mono_right hB hA hC hAC ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

/-- The inverse weighted mean is the weighted mean of the inverses. -/
theorem weighted_geometric_mean_inverse {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (weighted_geometric_mean A B t)⁻¹ = weighted_geometric_mean A⁻¹ B⁻¹ t := by
  have hH : H A⁻¹ = (H A)⁻¹ := (Matrix.PosSemidef.inv_sqrt hA.posSemidef).symm
  have hInv : ((H A)⁻¹)⁻¹ = H A := Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (root_pos hA).isUnit)
  have hC : normalized A⁻¹ B⁻¹ = (normalized A B)⁻¹ := by
    rw [normalized, hH, hInv, normalized, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hInv]
    exact Matrix.mul_assoc _ _ _
  rw [weighted_geometric_mean, Matrix.mul_inv_rev, Matrix.mul_inv_rev, weighted_geometric_mean, hH, hC,
    pow_inverse (normalized_pos hA hB), inverse_pow (normalized_pos hA hB)]
  exact (Matrix.mul_assoc ((H A)⁻¹) (CFC.rpow (normalized A B) (-t)) ((H A)⁻¹)).symm


/-- The weighted arithmetic mean of the original matrices. -/
def weighted_arithmetic (A B : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  (1-t) • A + t • B

/-- The weighted harmonic mean, using the actual matrix inverses. -/
def weighted_harmonic (A B : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  (weighted_arithmetic A⁻¹ B⁻¹ t)⁻¹

private theorem normalized_arithmetic (A X Y : Matrix n n ℝ) (t : ℝ) :
    normalized A (weighted_arithmetic X Y t) =
      weighted_arithmetic (normalized A X) (normalized A Y) t := by
  simp only [normalized, weighted_arithmetic, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

private theorem cfc_arithmetic_form {C : Matrix n n ℝ} (hC : C.PosDef) (t : ℝ) :
    cfc (fun x : ℝ => (1-t)+t*x) C = weighted_arithmetic 1 C t := by
  rw [cfc_const_add (1-t) (fun x : ℝ => t*x) C (by fun_prop) hC.1.isSelfAdjoint,
    cfc_const_mul_id t C hC.1.isSelfAdjoint, weighted_arithmetic, Algebra.algebraMap_eq_smul_one]

private theorem scalar_weighted_geometric_le (x : ℝ) (hx : 0 ≤ x) {t : ℝ} (ht : t ∈ Icc 0 1) :
    x ^ t ≤ (1-t)+t*x := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1-t) (w₂ := t) (p₁ := 1) (p₂ := x)
    (sub_nonneg.mpr ht.2) ht.1 zero_le_one hx (by ring)
  simpa only [Real.one_rpow, one_mul, mul_one] using h

private theorem scalar_weighted_geometric_eq {x : ℝ} (hx : 0 ≤ x) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hEq : x ^ t = (1-t)+t*x) : x = 1 := by
  by_contra hne
  let w : Fin 2 → ℝ := ![1-t,t]
  let z : Fin 2 → ℝ := ![1,x]
  have hw : ∀ i ∈ Finset.univ, 0 < w i := by
    intro i _
    fin_cases i
    · exact sub_pos.mpr ht.2
    · exact ht.1
  have hz : ∀ i ∈ Finset.univ, 0 ≤ z i := by
    intro i _
    fin_cases i
    · exact zero_le_one
    · exact hx
  have hSum : (∑ i, w i)=1 := by simp [w, Fin.sum_univ_two]
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w z hw hSum hz).mpr
    ⟨1, Finset.mem_univ _, 0, Finset.mem_univ _, hne⟩
  exact (ne_of_lt (by simpa [w, z, Fin.prod_univ_two, Fin.sum_univ_two] using h)) hEq

private theorem normalized_geometric_le_arithmetic {C : Matrix n n ℝ} (hC : C.PosDef)
    {t : ℝ} (ht : t ∈ Icc 0 1) : CFC.rpow C t ≤ weighted_arithmetic 1 C t := by
  rw [← cfc_arithmetic_form hC t, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hC.posSemidef.nonneg]
  exact cfc_mono (fun x hx => scalar_weighted_geometric_le x (spectrum_pos hC hx).le ht)
    ((continuousOn_scalar_rpow t).mono (spectrum_pos hC)) (by fun_prop)

private theorem normalized_arithmetic_equality {C : Matrix n n ℝ} (hC : C.PosDef)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (h : CFC.rpow C t = weighted_arithmetic 1 C t) : C = 1 := by
  rw [← cfc_arithmetic_form hC t, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hC.posSemidef.nonneg] at h
  have hEq := (cfc_eq_cfc_iff_eqOn (a := C)
    (ha := hC.1.isSelfAdjoint) (hf := (continuousOn_scalar_rpow t).mono (spectrum_pos hC))
    (hg := by fun_prop)).mp h
  nth_rw 1 [← cfc_id ℝ C hC.1.isSelfAdjoint]
  rw [← cfc_const_one ℝ C hC.1.isSelfAdjoint]
  exact cfc_congr (fun x hx => scalar_weighted_geometric_eq (spectrum_pos hC hx).le ht (hEq hx))

/-- The mean lies below the weighted arithmetic mean in Löwner order. -/
theorem weighted_geometric_mean_le_arithmetic {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc 0 1) :
    weighted_geometric_mean A B t ≤ weighted_arithmetic A B t := by
  apply (normalized_le_iff hA).mp
  rw [normalized_weighted_base hA, normalized_arithmetic, normalized_self hA]
  exact normalized_geometric_le_arithmetic (normalized_pos hA hB) ht

private theorem weighted_self {A : Matrix n n ℝ} (hA : A.PosDef) (t : ℝ) :
    weighted_geometric_mean A A t = A := by
  rw [weighted_geometric_mean, normalized_self hA, CFC.rpow_eq_pow, CFC.one_rpow, mul_one]
  exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg

/-- At an interior weight, equality of the whole geometric and arithmetic matrices
is equivalent to equality of the inputs. -/
theorem weighted_geometric_eq_arithmetic_iff {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    weighted_geometric_mean A B t = weighted_arithmetic A B t ↔ A = B := by
  constructor
  · intro h
    have e := congrArg (normalized A) h
    rw [normalized_weighted_base hA, normalized_arithmetic, normalized_self hA] at e
    apply normalized_injective hA
    rw [normalized_self hA, normalized_arithmetic_equality (normalized_pos hA hB) ht e]
  · rintro rfl
    rw [weighted_self hA, weighted_arithmetic, ← add_smul, sub_add_cancel, one_smul]

/-- The weighted harmonic mean lies below the geometric mean in Löwner order. -/
theorem weighted_harmonic_le_geometric_mean {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc 0 1) :
    weighted_harmonic A B t ≤ weighted_geometric_mean A B t := by
  have hg := weighted_geometric_mean_posDef hA.inv hB.inv t
  have hUp := weighted_geometric_mean_le_arithmetic hA.inv hB.inv ht
  have h := PositiveMatrixOrder.inverse_antitone hg hUp
  rw [← weighted_geometric_mean_inverse hA hB, Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (weighted_geometric_mean_posDef hA hB t).isUnit)] at h
  exact h

/-- At an interior weight, equality of the whole harmonic and geometric matrices
is equivalent to equality of the inputs. -/
theorem weighted_harmonic_eq_geometric_iff {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    weighted_harmonic A B t = weighted_geometric_mean A B t ↔ A = B := by
  constructor
  · intro h
    have hUp := weighted_geometric_mean_le_arithmetic hA.inv hB.inv
      (show t ∈ Icc 0 1 from ⟨ht.1.le, ht.2.le⟩)
    have hAr := (weighted_geometric_mean_posDef hA.inv hB.inv t).add_posSemidef (Matrix.le_iff.mp hUp)
    rw [add_sub_cancel] at hAr
    have e := congrArg Inv.inv h
    change (weighted_arithmetic A⁻¹ B⁻¹ t)⁻¹⁻¹ = (weighted_geometric_mean A B t)⁻¹ at e
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAr.isUnit),
      weighted_geometric_mean_inverse hA hB] at e
    have hab := (weighted_geometric_eq_arithmetic_iff hA.inv hB.inv ht).mp e.symm
    have hAB := congrArg Inv.inv hab
    rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)] at hAB
  · rintro rfl
    rw [weighted_self hA, weighted_harmonic, weighted_arithmetic, ← add_smul, sub_add_cancel, one_smul,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)]

private theorem det_power {C : Matrix n n ℝ} (hC : C.PosDef) (t : ℝ) :
    (CFC.rpow C t).det = C.det ^ t := by
  let U := hC.1.eigenvectorUnitary
  have hU : (U : Matrix n n ℝ).det * (↑(star U) : Matrix n n ℝ).det = 1 := by
    rw [← Matrix.det_mul, Unitary.coe_mul_star_self, Matrix.det_one]
  rw [rpow_spectral hC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,
    hU, one_mul, hC.1.det_eq_prod_eigenvalues]
  exact Real.finset_prod_rpow _ _ (fun i _ => (hC.eigenvalues_pos i).le) t

/-- The determinant of the weighted geometric mean is the corresponding scalar
weighted geometric mean of the determinants. -/
theorem det_weighted_geometric_mean {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (weighted_geometric_mean A B t).det = A.det ^ (1-t) * B.det ^ t := by
  let R := H A
  have hRpos : 0 < R.det := (root_pos hA).det_pos
  have hSq : R.det * R.det = A.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hDetC : (normalized A B).det = B.det / A.det := by
    change (R⁻¹ * B * R⁻¹).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← hSq]
    field_simp [hRpos.ne']
  rw [weighted_geometric_mean, Matrix.det_mul, Matrix.det_mul, det_power (normalized_pos hA hB),
    hDetC, mul_right_comm, hSq, Real.div_rpow hB.det_pos.le hA.det_pos.le, Real.rpow_sub hA.det_pos,
    Real.rpow_one]
  ring


/-- With unit diagonal blocks, feasibility is equivalent to the spectrum of the
symmetric off-diagonal block lying in the closed interval from `-1` to `1`. -/
theorem unit_block_iff_spectrum {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    (Matrix.fromBlocks (1 : Matrix n n ℝ) X X 1).PosSemidef ↔
      spectrum ℝ X ⊆ Icc (-1 : ℝ) 1 := by
  have hs : (Matrix.fromBlocks (1 : Matrix n n ℝ) X X 1).PosSemidef ↔ X * X ≤ 1 := by
    rw [block_criterion Matrix.PosDef.one hX, inv_one, mul_one, Matrix.le_iff]
  have hSq : X * X ≤ 1 ↔ ∀ x ∈ spectrum ℝ X, x^2 ≤ 1 := by
    rw [← sq, ← cfc_pow_id (R := ℝ) X 2 hX.isSelfAdjoint,
      ← cfc_const_one ℝ X hX.isSelfAdjoint]
    exact cfc_le_iff (fun x : ℝ => x^2) (fun _ : ℝ => 1) X
      (by fun_prop) (by fun_prop) hX.isSelfAdjoint
  rw [hs, hSq]
  constructor
  · intro h x hx
    exact abs_le.mp ((sq_le_one_iff_abs_le_one x).mp (h x hx))
  · intro h x hx
    exact (sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr (h hx))

/-- With unit diagonal blocks, the whole symmetric feasible set is the closed Löwner
interval from minus the identity to the identity. -/
theorem unit_block_iff_order_interval {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    (Matrix.fromBlocks (1 : Matrix n n ℝ) X X 1).PosSemidef ↔
      -(1 : Matrix n n ℝ) ≤ X ∧ X ≤ 1 := by
  have hLow : -(1 : Matrix n n ℝ) ≤ X ↔ ∀ x ∈ spectrum ℝ X, -1 ≤ x := by
    simpa only [map_neg, map_one] using (algebraMap_le_iff_le_spectrum (r := (-1 : ℝ)) hX.isSelfAdjoint)
  have hHigh : X ≤ 1 ↔ ∀ x ∈ spectrum ℝ X, x ≤ 1 := by
    simpa only [map_one] using (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) hX.isSelfAdjoint)
  rw [unit_block_iff_spectrum hX, hLow, hHigh]
  constructor
  · intro h
    exact ⟨fun _ hx => (h hx).1, fun _ hx => (h hx).2⟩
  · rintro ⟨hl, hh⟩ x hx
    exact ⟨hl x hx, hh x hx⟩

/-- A symmetric block with a negative eigenvalue can be feasible, and the zero block is
feasible even though its square is different from the identity. -/
theorem unit_block_examples :
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1,1]
    let v : Fin 2 → ℝ := ![1,0]
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) N N 1).PosSemidef ∧
      v ≠ 0 ∧ N *ᵥ v = (-1 : ℝ) • v ∧
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1).PosSemidef ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ)^2 ≠ 1 ∧
      IsGreatest {X : Matrix (Fin 2) (Fin 2) ℝ | X.IsHermitian ∧
        (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) X X 1).PosSemidef} 1 := by
  intro N v
  have hN : N.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by simp [IsSelfAdjoint])
  have hNSq : N * N = 1 := by
    change Matrix.diagonal ![-1,1] * Matrix.diagonal ![-1,1] = _
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  refine ⟨(block_criterion Matrix.PosDef.one hN).mpr ?_, ?_, ?_,
    block_diag_posSemidef Matrix.PosSemidef.one Matrix.PosSemidef.one, ?_, ?_⟩
  · rw [inv_one, mul_one, hNSq, sub_self]
    exact Matrix.PosSemidef.zero
  · intro hv
    have h := congrFun hv (0 : Fin 2)
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  · funext i
    rw [show N = Matrix.diagonal ![-1,1] from rfl, Matrix.mulVec_diagonal]
    fin_cases i <;> norm_num [v]
  · simp
  · simpa only [geometric_mean_self (A := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosDef.one] using
      geometric_mean_greatest_block (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (B := 1) Matrix.PosDef.one Matrix.PosDef.one

private theorem two_by_two_pos {a b c : ℝ} (ha : 0 < a) (hd : 0 < a*c-b^2) :
    ( !![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1,b/a;0,1]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a,c-b^2/a]
  have hD : D.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact ha
    · change 0 < c-b^2/a
      exact sub_pos.mpr ((div_lt_iff₀ ha).2 (by linarith [hd]))
  have hL : IsUnit L := by
    apply (Matrix.isUnit_iff_isUnit_det L).mpr
    rw [Matrix.det_fin_two]
    norm_num [L]
  have h : Lᴴ*D*L = !![a,b;b,c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct] <;>
      field_simp [ha.ne']
    ring
  rw [← h]
  exact hL.posDef_star_left_conjugate_iff.mpr hD

private def sample_a : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4,1]
private def sample_b : Matrix (Fin 2) (Fin 2) ℝ := !![13/4,11/4;11/4,17/4]
private def sample_g : Matrix (Fin 2) (Fin 2) ℝ := !![3,1;1,2]

private theorem sample_a_pos : sample_a.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

private theorem sample_b_pos : sample_b.PosDef :=
  two_by_two_pos (by norm_num) (by norm_num)

private theorem sample_g_pos : sample_g.PosDef :=
  two_by_two_pos (by norm_num) (by norm_num)

private theorem sample_a_inv : sample_a⁻¹ = Matrix.diagonal ![1/4,1] := by
  apply Matrix.inv_eq_right_inv
  rw [sample_a, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

private theorem sample_b_inv : sample_b⁻¹ =
    (1/25 : ℝ) • ( !![17,-11;-11,13] : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sample_b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct]

private theorem sample_riccati : sample_g * sample_a⁻¹ * sample_g = sample_b := by
  rw [sample_a_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sample_g, sample_b, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.vecMul, dotProduct]

private theorem sample_geometric : geometric_mean sample_a sample_b = sample_g :=
  (geometric_mean_unique sample_a_pos sample_g_pos sample_riccati).symm

/-- The noncommuting two-dimensional example has the stated geometric mean and a
strictly positive gap to the arithmetic mean. -/
theorem concrete_noncommuting_geometric_mean :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4,1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![13/4,11/4;11/4,17/4]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![3,1;1,2]
    A*B ≠ B*A ∧ X.PosDef ∧ X*A⁻¹*X = B ∧ geometric_mean A B = X ∧
      weighted_arithmetic A B (1/2) - X =
        (1/8 : ℝ) • ( !![5,3;3,5] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (weighted_arithmetic A B (1/2) - X).PosDef ∧
      X 0 1 ≠ Real.sqrt (A 0 1 * B 0 1) := by
  intro A B X
  have hDiff : weighted_arithmetic A B (1/2) - X =
      (1/8 : ℝ) • ( !![5,3;3,5] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, X, weighted_arithmetic, Matrix.diagonal_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply]
  refine ⟨?_, sample_g_pos, sample_riccati, sample_geometric, hDiff, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.vecMul, dotProduct] at h01
  · rw [hDiff]
    have h : ((1/8 : ℝ) • ( !![5,3;3,5] : Matrix (Fin 2) (Fin 2) ℝ)) =
        (!![5/8,3/8;3/8,5/8] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply]
    rw [h]
    exact two_by_two_pos (by norm_num) (by norm_num)
  · norm_num [A, B, X, Matrix.diagonal_apply]

/-- Multiplying the unnormalized half powers of the given positive matrices gives a
matrix that is not symmetric. -/
theorem concrete_power_product_not_symmetric :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4,1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![13/4,11/4;11/4,17/4]
    ¬(CFC.rpow A (1/2) * CFC.rpow B (1/2)).IsHermitian := by
  intro A B h
  change (CFC.rpow sample_a (1/2) * CFC.rpow sample_b (1/2)).IsHermitian at h
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow, ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow] at h
  have hComm : Commute (H sample_a) (H sample_b) := by
    have hAdj := h.eq
    rw [Matrix.conjTranspose_mul, (root_pos sample_a_pos).1.eq, (root_pos sample_b_pos).1.eq] at hAdj
    exact hAdj.symm
  have hSq := ((hComm.pow_left 2).pow_right 2).eq
  rw [pow_two, pow_two, CFC.sqrt_mul_sqrt_self _ sample_a_pos.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self _ sample_b_pos.posSemidef.nonneg] at hSq
  exact concrete_noncommuting_geometric_mean.1 hSq

private def sample_h : Matrix (Fin 2) (Fin 2) ℝ :=
  (1/61 : ℝ) • ( !![152,44;44,93] : Matrix (Fin 2) (Fin 2) ℝ)

private theorem sample_harmonic : weighted_harmonic sample_a sample_b (1/2) = sample_h := by
  unfold weighted_harmonic
  apply Matrix.inv_eq_right_inv
  rw [sample_a_inv, sample_b_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sample_h, weighted_arithmetic, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct]

/-- The numerical harmonic mean, its strict gap to the geometric mean, and the
determinant identity in the fixed noncommuting example. -/
theorem concrete_harmonic_geometric_gap :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4,1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![13/4,11/4;11/4,17/4]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![31,17;17,29]
    A⁻¹ = Matrix.diagonal ![1/4,1] ∧
      B⁻¹ = (1/25 : ℝ) • ( !![17,-11;-11,13] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      weighted_harmonic A B (1/2) =
      (1/61 : ℝ) • ( !![152,44;44,93] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      geometric_mean A B - weighted_harmonic A B (1/2) = (1/61 : ℝ) • D ∧
      D.det = 610 ∧ (geometric_mean A B - weighted_harmonic A B (1/2)).PosDef ∧
      A.det = 4 ∧ B.det = 25/4 ∧
      (geometric_mean A B).det = Real.sqrt (A.det * B.det) ∧ (geometric_mean A B).det = 5 := by
  intro A B D
  have hBi : B⁻¹ = (1/25 : ℝ) • ( !![17,-11;-11,13] : Matrix (Fin 2) (Fin 2) ℝ) := by
    change sample_b⁻¹ = _
    exact sample_b_inv
  have hDiff : sample_g - sample_h = (1/61 : ℝ) • D := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, sample_g, sample_h, Matrix.sub_apply, Matrix.smul_apply]
  refine ⟨sample_a_inv, hBi, sample_harmonic, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change geometric_mean sample_a sample_b - weighted_harmonic sample_a sample_b (1/2) = _
    rw [sample_geometric, sample_harmonic]
    exact hDiff
  · rw [Matrix.det_fin_two]
    norm_num [D]
  · change (geometric_mean sample_a sample_b - weighted_harmonic sample_a sample_b (1/2)).PosDef
    rw [sample_geometric, sample_harmonic, hDiff]
    have h : ((1/61 : ℝ) • D) =
        (!![31/61,17/61;17/61,29/61] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.smul_apply]
    rw [h]
    exact two_by_two_pos (by norm_num) (by norm_num)
  · rw [Matrix.det_fin_two]
    norm_num [A, Matrix.diagonal_apply]
  · rw [Matrix.det_fin_two]
    norm_num [B]
  · change (geometric_mean sample_a sample_b).det = Real.sqrt (sample_a.det * sample_b.det)
    rw [sample_geometric, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
    have h : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [sample_a, sample_b, sample_g, Matrix.diagonal_apply, h]
  · change (geometric_mean sample_a sample_b).det = 5
    rw [sample_geometric, Matrix.det_fin_two]
    norm_num [sample_g]


/-- At weight one half the harmonic mean equals twice the parallel sum on positive
definite inputs. -/
theorem weighted_harmonic_half_eq_twice_parallel_sum {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    weighted_harmonic A B (1/2) = (2 : ℝ) • PositiveMatrixOrder.parallel_sum A B := by
  rw [weighted_harmonic, weighted_arithmetic, PositiveMatrixOrder.parallel_sum_eq_inv_add_inv hA hB,
    show (1 - 1/2 : ℝ) = 1/2 by norm_num, ← smul_add]
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp (hA.inv.add hB.inv).isUnit
  letI : Invertible (1/2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [Matrix.inv_smul _ _ hU]
  norm_num [invOf_eq_inv]

private theorem diagonal_inverse {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (hd i)

/-- In a common coordinate basis the positive geometric mean acts by the scalar
geometric mean on each diagonal coordinate. -/
theorem geometric_mean_diagonal (a b : n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    geometric_mean (Matrix.diagonal a) (Matrix.diagonal b) =
      Matrix.diagonal (fun i => Real.sqrt (a i * b i)) := by
  have hA : (Matrix.diagonal a).PosDef := Matrix.posDef_diagonal_iff.mpr ha
  let x := fun i => Real.sqrt (a i * b i)
  have hX : (Matrix.diagonal x).PosDef := Matrix.posDef_diagonal_iff.mpr
    fun i => Real.sqrt_pos.2 (mul_pos (ha i) (hb i))
  symm
  apply geometric_mean_unique hA hX
  rw [diagonal_inverse (fun i => (ha i).ne'), Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change (Real.sqrt (a i*b i) * (a i)⁻¹) * Real.sqrt (a i*b i) = b i
  rw [mul_right_comm, ← sq, Real.sq_sqrt (mul_nonneg (ha i).le (hb i).le), mul_right_comm,
    mul_inv_cancel₀ (ha i).ne', one_mul]

/-- In any common diagonal coordinates, the midpoint acts by the scalar geometric
mean of the two eigenvalues in each coordinate. -/
theorem geometric_mean_common_diagonal {A B Q : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hQ : IsUnit Q) {a b : n → ℝ}
    (ha : Qᴴ * A * Q = Matrix.diagonal a) (hb : Qᴴ * B * Q = Matrix.diagonal b) :
    Qᴴ * geometric_mean A B * Q = Matrix.diagonal (fun i => Real.sqrt (a i * b i)) := by
  have ha_pos : ∀ i, 0 < a i := by
    apply Matrix.posDef_diagonal_iff.mp
    rw [← ha]
    exact hQ.posDef_star_left_conjugate_iff.mpr hA
  have hb_pos : ∀ i, 0 < b i := by
    apply Matrix.posDef_diagonal_iff.mp
    rw [← hb]
    exact hQ.posDef_star_left_conjugate_iff.mpr hB
  rw [← geometric_mean_congruence hA hB hQ, ha, hb]
  exact geometric_mean_diagonal a b ha_pos hb_pos

private theorem cfc_diagonal (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal d) = Matrix.diagonal (fun i => f (d i)) := by
  let nodes := (Finset.univ : Finset n).image d
  let p : Polynomial ℝ := Lagrange.interpolate nodes id f
  have hEval (i : n) : p.eval (d i) = f (d i) :=
    Lagrange.eval_interpolate_at_node f Function.injective_id.injOn
      (Finset.mem_image_of_mem d (Finset.mem_univ i))
  have hD : IsSelfAdjoint (Matrix.diagonal d) :=
    (Matrix.isHermitian_diagonal_of_self_adjoint d (by simp [IsSelfAdjoint])).isSelfAdjoint
  have hEq : (spectrum ℝ (Matrix.diagonal d)).EqOn f p.eval := by
    rw [spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    exact (hEval i).symm
  rw [cfc_congr hEq, cfc_polynomial p _ hD]
  change Polynomial.aeval ((Matrix.diagonalAlgHom ℝ) d) p = _
  rw [Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℝ), Polynomial.aeval_pi_apply]
  change Matrix.diagonal (fun i => Polynomial.aeval (d i) p) = _
  congr 1
  funext i
  exact hEval i

private theorem rpow_diagonal_nonneg (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    CFC.rpow (Matrix.diagonal d) t = Matrix.diagonal (fun i => d i ^ t) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (Matrix.posSemidef_diagonal_iff.mpr hd).nonneg]
  exact cfc_diagonal d (fun x : ℝ => x^t)

private def axis_a : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1,4]
private def axis_b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1,16]
private abbrev axis_h : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 32/5]
private abbrev axis_g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 8]
private abbrev axis_m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]

private theorem axis_a_pos : axis_a.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

private theorem axis_b_pos : axis_b.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

private theorem axis_geometric : weighted_geometric_mean axis_a axis_b (1/2) = axis_g := by
  rw [(weighted_geometric_mean_endpoints axis_a_pos axis_b_pos).2.2]
  apply (geometric_mean_unique axis_a_pos ?_ ?_).symm
  · apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  · have hA : axis_a⁻¹ = Matrix.diagonal ![1,1/4] := by
      rw [axis_a, diagonal_inverse]
      · congr 1
        funext i
        fin_cases i <;> norm_num
      · intro i
        fin_cases i <;> norm_num
    rw [hA, axis_b, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num

private theorem axis_harmonic : weighted_harmonic axis_a axis_b (1/2) = axis_h := by
  unfold weighted_harmonic
  apply Matrix.inv_eq_right_inv
  have hA : axis_a⁻¹ = Matrix.diagonal ![1,1/4] := by
    rw [axis_a, diagonal_inverse]
    · congr 1
      funext i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
  have hB : axis_b⁻¹ = Matrix.diagonal ![1,1/16] := by
    rw [axis_b, diagonal_inverse]
    · congr 1
      funext i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
  rw [hA, hB]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [weighted_arithmetic, Matrix.diagonal_apply, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Matrix.vecMul, dotProduct]

private theorem axis_arithmetic : weighted_arithmetic axis_a axis_b (1/2) = axis_m := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [weighted_arithmetic, axis_a, axis_b,
    Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Fin.ext_iff]

private theorem axes_quadratic (c : ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (Matrix.diagonal ![0,c] *ᵥ x) = c*(x 1)^2 := by
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  ring

/-- The three prescribed weighted means, their exact equality directions, and the
failure of strict positive definiteness of both differences. -/
theorem concrete_equality_directions :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1,4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1,16]
    let h := weighted_harmonic A B (1/2)
    let g := weighted_geometric_mean A B (1/2)
    let m := weighted_arithmetic A B (1/2)
    h = Matrix.diagonal ![1,32/5] ∧ g = Matrix.diagonal ![1,8] ∧ m = Matrix.diagonal ![1,10] ∧
      (∀ x : Fin 2 → ℝ, (star x ⬝ᵥ ((g-h) *ᵥ x) = 0 ↔ x 1 = 0) ∧
        (star x ⬝ᵥ ((m-g) *ᵥ x) = 0 ↔ x 1 = 0)) ∧
      ¬(g-h).PosDef ∧ ¬(m-g).PosDef ∧ h ≠ g ∧ g ≠ m ∧ h ≠ m := by
  intro A B h g m
  have hh : h = axis_h := axis_harmonic
  have hg : g = axis_g := axis_geometric
  have hm : m = axis_m := axis_arithmetic
  have hGH : g-h = Matrix.diagonal ![0,8/5] := by
    rw [hg, hh, Matrix.diagonal_sub]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have hMG : m-g = Matrix.diagonal ![0,2] := by
    rw [hm, hg, Matrix.diagonal_sub]
    congr 1
    funext i
    fin_cases i <;> norm_num
  refine ⟨hh, hg, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro x; rw [hGH, hMG, axes_quadratic, axes_quadratic]; norm_num)
    | (rw [hGH, Matrix.posDef_diagonal_iff]; intro h; exact (lt_irrefl (0 : ℝ)) (h 0))
    | (rw [hMG, Matrix.posDef_diagonal_iff]; intro h; exact (lt_irrefl (0 : ℝ)) (h 0))
    | (intro e; have p := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℝ => Z 1 1) e
       norm_num [hh, hg, hm, Matrix.diagonal_apply] at p)

/-- The explicit diagonal path has constant determinant and differs from its initial
matrix at every positive time. -/
theorem equal_determinants_nonconstant_path (t : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4,1/4]
    let X := weighted_geometric_mean A B t
    A.det = B.det ∧ X = Matrix.diagonal ![(4 : ℝ)^t,(4 : ℝ)^(-t)] ∧ X.det = 1 ∧ (0 < t → X ≠ A) := by
  intro A B X
  have hB : B.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  have hd : B.det = 1 := by
    rw [show B = Matrix.diagonal ![4,1/4] from rfl, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hX : X = Matrix.diagonal ![(4 : ℝ)^t,(4 : ℝ)^(-t)] := by
    change weighted_geometric_mean 1 B t = _
    rw [weighted_left_one, show B = Matrix.diagonal ![4,1/4] from rfl, rpow_diagonal_nonneg _ _ t]
    · congr 1
      funext i
      fin_cases i
      · rfl
      · change (1/4 : ℝ)^t = (4 : ℝ)^(-t)
        rw [Real.rpow_neg_eq_inv_rpow, one_div]
    · intro i
      fin_cases i <;> norm_num
  refine ⟨by simp only [A, Matrix.det_one, hd], hX, ?_, ?_⟩
  · change (weighted_geometric_mean 1 B t).det = 1
    rw [det_weighted_geometric_mean Matrix.PosDef.one hB, Matrix.det_one, hd,
      Real.one_rpow, Real.one_rpow, mul_one]
  · intro ht h
    have hDiag := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℝ => Z 0 0) (hX.symm.trans h)
    change (4 : ℝ)^t = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at hDiag
    rw [Matrix.one_apply_eq] at hDiag
    exact (Real.one_lt_rpow (by norm_num) ht).ne' hDiag

end
end MathLibrary.LinearAlgebra.MatrixGeometricMean
