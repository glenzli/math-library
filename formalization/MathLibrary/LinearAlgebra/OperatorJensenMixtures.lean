import MathLibrary.LinearAlgebra.InverseCompression
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Sqrt

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

private theorem posDef_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : n ≃ m) {M : Matrix m m ℂ} (hM : M.PosDef) : (M.submatrix e e).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hM.1.submatrix e) ?_
  intro x hx
  have hx' : x ∘ e.symm ≠ 0 := by
    intro h
    apply hx
    funext i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun h (e i)
  have hStar : star x = star (x ∘ e.symm) ∘ e := by
    funext i
    simp only [Pi.star_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rw [Matrix.submatrix_mulVec_equiv, hStar, comp_equiv_dotProduct_comp_equiv]
  exact hM.dotProduct_mulVec_pos hx'

section FiniteBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {k : ℕ}

private def stackedRows (V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    Matrix (Σ i, Fin (d i)) (Fin k) ℂ := fun a b => V a.1 a.2 b

private theorem blockDiagonal'_mul_stackedRows
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    Matrix.blockDiagonal' A * stackedRows V = stackedRows (fun i => A i * V i) := by
  ext ⟨i, r⟩ s
  change (∑ q : Σ i, Fin (d i), Matrix.blockDiagonal' A ⟨i, r⟩ q * V q.1 q.2 s) =
    (A i * V i) r s
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.mul_apply]
  · intro j hj
    exact Finset.sum_eq_zero fun u _ => by rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul]

omit [DecidableEq ι] in
private theorem stackedRows_conjTranspose_mul (V W : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    (stackedRows V)ᴴ * stackedRows W = ∑ i, (V i)ᴴ * W i := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma,
    stackedRows]

private theorem blockDiagonal'_mulVec_apply
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (x : (Σ i, Fin (d i)) → ℂ)
    (i : ι) (r : Fin (d i)) :
    (Matrix.blockDiagonal' A *ᵥ x) ⟨i, r⟩ = (A i *ᵥ fun s => x ⟨i, s⟩) r := by
  let V (j : ι) : Matrix (Fin (d j)) (Fin 1) ℂ := fun s _ => x ⟨j, s⟩
  exact congrArg (fun M : Matrix (Σ i, Fin (d i)) (Fin 1) ℂ => M ⟨i, r⟩ 0)
    (blockDiagonal'_mul_stackedRows A V)

omit [Fintype ι] in
private theorem blockDiagonal'_isHermitian
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (Matrix.blockDiagonal' A).IsHermitian := by
  change (Matrix.blockDiagonal' A)ᴴ = Matrix.blockDiagonal' A
  rw [Matrix.blockDiagonal'_conjTranspose]
  exact congrArg Matrix.blockDiagonal' (funext fun i => (hA i).eq)

private theorem blockDiagonal'_posDef
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).PosDef) :
    (Matrix.blockDiagonal' A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (blockDiagonal'_isHermitian fun i => (hA i).1) ?_
  intro x hx
  let y (i : ι) : Fin (d i) → ℂ := fun r => x ⟨i, r⟩
  have hex : ∃ i, y i ≠ 0 := by
    by_contra! h
    apply hx
    funext p
    exact congrFun (h p.1) p.2
  obtain ⟨i, hi⟩ := hex
  change 0 < ∑ p : Σ i, Fin (d i), star (x p) * (Matrix.blockDiagonal' A *ᵥ x) p
  rw [Fintype.sum_sigma]
  simp only [blockDiagonal'_mulVec_apply]
  exact Finset.sum_pos' (fun j _ => (hA j).posSemidef.dotProduct_mulVec_nonneg (y j))
    ⟨i, Finset.mem_univ i, (hA i).dotProduct_mulVec_pos hi⟩

private theorem blockDiagonal'_inv
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).PosDef) :
    (Matrix.blockDiagonal' A)⁻¹ = Matrix.blockDiagonal' (fun i => (A i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have hOne : (fun i => A i * (A i)⁻¹) = (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    funext fun i => Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA i).isUnit)
  rw [← Matrix.blockDiagonal'_mul, hOne, Matrix.blockDiagonal'_one]

omit [DecidableEq ι] in
private theorem reindex_stacked_isometry {N : ℕ} (e : Fin N ≃ Σ i, Fin (d i))
    {V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ} (hV : (∑ i, (V i)ᴴ * V i) = 1) :
    ((stackedRows V).submatrix e id)ᴴ * (stackedRows V).submatrix e id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    stackedRows_conjTranspose_mul, hV]

private theorem reindex_stacked_compression {N : ℕ} (e : Fin N ≃ Σ i, Fin (d i))
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    ((stackedRows V).submatrix e id)ᴴ * (Matrix.blockDiagonal' A).submatrix e e *
      (stackedRows V).submatrix e id = ∑ i, (V i)ᴴ * A i * V i := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, Matrix.mul_assoc, blockDiagonal'_mul_stackedRows,
    stackedRows_conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The square satisfies Jensen's inequality for a finite, possibly heterogeneous family of
Hermitian matrices and rectangular compression maps with identity total Gram matrix.
Math Workspace anchor: h-66a7d7a7c729ed58 -/
theorem square_heterogeneous_jensen {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hA : ∀ i, (A i).IsHermitian) {V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ}
    (hV : (∑ i, (V i)ᴴ * V i) = 1) :
    (∑ i, (V i)ᴴ * A i * V i) ^ 2 ≤ ∑ i, (V i)ᴴ * (A i) ^ 2 * V i := by
  let e := (Fintype.equivFin (Σ i, Fin (d i))).symm
  have h := (square_compression_le_and_eq_iff
    ((blockDiagonal'_isHermitian hA).submatrix e) (reindex_stacked_isometry e hV)).1
  rw [reindex_stacked_compression e A V] at h
  have hPow : ((Matrix.blockDiagonal' A).submatrix e e) ^ 2 =
      (Matrix.blockDiagonal' fun i => (A i) ^ 2).submatrix e e := by
    rw [pow_two, Matrix.submatrix_mul_equiv, ← pow_two (Matrix.blockDiagonal' A),
      ← Matrix.blockDiagonal'_pow]
    rfl
  rwa [hPow, reindex_stacked_compression] at h

omit [Fintype ι] [DecidableEq ι] in
private theorem reindex_stacked_mulVec_apply {N : ℕ} (e : Fin N ≃ Σ i, Fin (d i))
    (V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) (x : Fin k → ℂ) (r : Fin N) :
    ((stackedRows V).submatrix e id *ᵥ x) r = (V (e r).1 *ᵥ x) (e r).2 := rfl

private theorem inverse_jensen_and_invariance
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).PosDef)
    {V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ} (hV : (∑ i, (V i)ᴴ * V i) = 1) :
    (∑ i, (V i)ᴴ * A i * V i)⁻¹ ≤ ∑ i, (V i)ᴴ * (A i)⁻¹ * V i ∧
      ((∑ i, (V i)ᴴ * A i * V i)⁻¹ = ∑ i, (V i)ᴴ * (A i)⁻¹ * V i ↔
        ∀ x : Fin k → ℂ, ∃ y : Fin k → ℂ, ∀ i, A i *ᵥ (V i *ᵥ x) = V i *ᵥ y) := by
  let e := (Fintype.equivFin (Σ i, Fin (d i))).symm
  let D := (Matrix.blockDiagonal' A).submatrix e e
  let W := (stackedRows V).submatrix e id
  have hD : D.PosDef := posDef_submatrix_equiv e (blockDiagonal'_posDef hA)
  have hInv : D⁻¹ = (Matrix.blockDiagonal' fun i => (A i)⁻¹).submatrix e e := by
    change ((Matrix.blockDiagonal' A).submatrix e e)⁻¹ = _
    have h := Matrix.inv_reindex e.symm e.symm (Matrix.blockDiagonal' A)
    simpa only [Matrix.reindex_apply, Equiv.symm_symm, blockDiagonal'_inv hA] using h
  have h := inverse_compression_le_and_eq_iff hD (reindex_stacked_isometry e hV)
  change (Wᴴ * D * W)⁻¹ ≤ Wᴴ * D⁻¹ * W ∧ _ at h
  have hLeft : Wᴴ * D * W = ∑ i, (V i)ᴴ * A i * V i := reindex_stacked_compression e A V
  have hRight : Wᴴ * D⁻¹ * W = ∑ i, (V i)ᴴ * (A i)⁻¹ * V i := by
    rw [hInv]
    exact reindex_stacked_compression e (fun i => (A i)⁻¹) V
  rw [hLeft, hRight] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hProd : D * W = (stackedRows (fun i => A i * V i)).submatrix e id := by
    change (Matrix.blockDiagonal' A).submatrix e e * (stackedRows V).submatrix e id = _
    rw [Matrix.submatrix_mul_equiv, blockDiagonal'_mul_stackedRows]
  constructor
  · intro hRange x
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hRange (W *ᵥ x) ⟨x, rfl⟩)
    change W *ᵥ y = D *ᵥ (W *ᵥ x) at hy
    rw [Matrix.mulVec_mulVec, hProd] at hy
    refine ⟨y, fun i => ?_⟩
    funext a
    have hRow := congrFun hy (e.symm ⟨i, a⟩)
    change ((stackedRows V).submatrix e id *ᵥ y) (e.symm ⟨i,a⟩) = _ at hRow
    have hIndex : e (e.symm (⟨i, a⟩ : Σ i, Fin (d i))) = ⟨i, a⟩ := e.apply_symm_apply _
    simp only [reindex_stacked_mulVec_apply, ← Matrix.mulVec_mulVec] at hRow
    rw [hIndex] at hRow
    exact hRow.symm
  · intro hRange v hv
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hv
    obtain ⟨y, hy⟩ := hRange x
    refine LinearMap.mem_range.mpr ⟨y, ?_⟩
    change W *ᵥ y = D *ᵥ (W *ᵥ x)
    rw [Matrix.mulVec_mulVec, hProd]
    funext a
    change ((stackedRows V).submatrix e id *ᵥ y) a = _
    simpa only [reindex_stacked_mulVec_apply, ← Matrix.mulVec_mulVec]
      using (congrFun (hy (e a).1) (e a).2).symm

/-- The actual inverse satisfies Jensen's inequality for a finite, possibly heterogeneous
family of positive definite matrices and rectangular isometric compression maps in aggregate.
Math Workspace anchor: h-66a7d7a7c729ed58 -/
theorem inverse_heterogeneous_jensen
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).PosDef)
    {V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ} (hV : (∑ i, (V i)ᴴ * V i) = 1) :
    (∑ i, (V i)ᴴ * A i * V i)⁻¹ ≤ ∑ i, (V i)ᴴ * (A i)⁻¹ * V i :=
  (inverse_jensen_and_invariance hA hV).1

end FiniteBlocks

private noncomputable def twoPointRows {n : ℕ} (t : ℝ) (i : Fin 2) :
    Matrix (Fin n) (Fin n) ℂ :=
  algebraMap ℝ ℂ (Real.sqrt (if i = 0 then t else 1 - t)) • 1

private theorem twoPointRows_mulVec {n : ℕ} (t : ℝ) (i : Fin 2) (x : Fin n → ℂ) :
    twoPointRows t i *ᵥ x = algebraMap ℝ ℂ (Real.sqrt (if i = 0 then t else 1 - t)) • x := by
  simp only [twoPointRows, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem sqrt_scalar_compression {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {s : ℝ}
    (hs : 0 ≤ s) :
    let W : Matrix (Fin n) (Fin n) ℂ := algebraMap ℝ ℂ (Real.sqrt s) • 1
    Wᴴ * M * W = s • M := by
  dsimp only
  have hStar : star (algebraMap ℝ ℂ (Real.sqrt s)) = algebraMap ℝ ℂ (Real.sqrt s) :=
    Complex.conj_ofReal _
  have hSquare : algebraMap ℝ ℂ (Real.sqrt s) * algebraMap ℝ ℂ (Real.sqrt s) = algebraMap ℝ ℂ s := by
    rw [← map_mul, Real.mul_self_sqrt hs]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hStar, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, Matrix.mul_one, smul_smul, hSquare]
  ext i j
  simp [Matrix.smul_apply, Algebra.smul_def]

private theorem twoPointRows_compression {n : ℕ} (M : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑ i, (twoPointRows t i)ᴴ * M i * twoPointRows t i) = t • M 0 + (1 - t) • M 1 := by
  rw [Fin.sum_univ_two]
  have hFirst : twoPointRows (n := n) t 0 = algebraMap ℝ ℂ (Real.sqrt t) • 1 := by
    simp [twoPointRows]
  have hSecond : twoPointRows (n := n) t 1 = algebraMap ℝ ℂ (Real.sqrt (1 - t)) • 1 := by
    simp [twoPointRows]
  rw [hFirst, hSecond, sqrt_scalar_compression _ ht₀, sqrt_scalar_compression _ (sub_nonneg.mpr ht₁)]

/-- The actual inverse is operator convex on positive definite complex matrices. For a strictly
interior real weight, equality is equivalent to equality of the two matrices.
Math Workspace anchor: h-95e56a10c982c2c8 -/
theorem inverse_two_point_operator_convexity {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (t • A + (1 - t) • B)⁻¹ ≤ t • A⁻¹ + (1 - t) • B⁻¹ ∧
      (0 < t → t < 1 → ((t • A + (1 - t) • B)⁻¹ = t • A⁻¹ + (1 - t) • B⁻¹ ↔ A = B)) := by
  let blocks (i : Fin 2) := if i = 0 then A else B
  have hBlocks (i) : (blocks i).PosDef := by
    by_cases hi : i = 0
    · simpa only [blocks, if_pos hi] using hA
    · simpa only [blocks, if_neg hi] using hB
  have hWeight : t + (1 - t) = 1 := by ring
  have hI : (∑ i : Fin 2, (twoPointRows (n := n) t i)ᴴ * twoPointRows t i) = 1 := by
    calc
      _ = ∑ i : Fin 2, (twoPointRows t i)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * twoPointRows t i := by
        simp only [Matrix.mul_one]
      _ = t • (1 : Matrix (Fin n) (Fin n) ℂ) + (1 - t) • 1 :=
        twoPointRows_compression (fun _ => 1) ht₀ ht₁
      _ = (t + (1 - t)) • (1 : Matrix (Fin n) (Fin n) ℂ) := (add_smul _ _ _).symm
      _ = 1 := by
        rw [hWeight]
        ext i j
        simp only [Matrix.smul_apply, Algebra.smul_def, map_one, one_mul]
  have h := inverse_jensen_and_invariance (d := fun _ : Fin 2 => n) hBlocks hI
  have hLeft : (∑ i, (twoPointRows t i)ᴴ * blocks i * twoPointRows t i) = t • A + (1 - t) • B := by
    simpa only [blocks, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)] using
      twoPointRows_compression blocks ht₀ ht₁
  have hRight : (∑ i, (twoPointRows t i)ᴴ * (blocks i)⁻¹ * twoPointRows t i) =
      t • A⁻¹ + (1 - t) • B⁻¹ := by
    simpa only [blocks, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)] using
      twoPointRows_compression (fun i => (blocks i)⁻¹) ht₀ ht₁
  rw [hLeft, hRight] at h
  refine ⟨h.1, fun ht ht' => h.2.trans ?_⟩
  constructor
  · intro hRange
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y, hy⟩ := hRange x
    have hFirst := hy 0
    have hSecond := hy 1
    simp only [blocks, twoPointRows_mulVec, if_pos rfl, Matrix.mulVec_smul] at hFirst
    simp only [blocks, twoPointRows_mulVec, if_neg (by decide : (1 : Fin 2) ≠ 0), Matrix.mulVec_smul] at hSecond
    have hNeFirst : algebraMap ℝ ℂ (Real.sqrt t) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr ht))
    have hNeSecond : algebraMap ℝ ℂ (Real.sqrt (1 - t)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr ht')))
    funext j
    exact (mul_left_cancel₀ hNeFirst (congrFun hFirst j)).trans
      (mul_left_cancel₀ hNeSecond (congrFun hSecond j)).symm
  · intro hAB x
    subst B
    refine ⟨A *ᵥ x, fun i => ?_⟩
    simp only [blocks, ite_self, twoPointRows_mulVec, Matrix.mulVec_smul]

end MathLibrary.LinearAlgebra
