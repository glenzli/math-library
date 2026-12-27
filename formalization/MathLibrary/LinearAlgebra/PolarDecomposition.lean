import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Order

/-!
# Polar decomposition and the nearest orthogonal matrix

The positive factor acts on the domain of a rectangular real or complex
matrix. For square matrices, its spectral decomposition yields the
squared Frobenius minimum and characterizes every unitary minimizer.
For real square matrices, a reflection in a chosen singular direction
gives the determinant-one minimization formula.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.PolarDecomposition

open Matrix RCLike
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

section RectangularPolarDecomposition

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The positive part of a rectangular matrix, acting on its domain. -/
noncomputable def positivePart (A : Matrix m n 𝕜) : Matrix n n 𝕜 := CFC.sqrt (Aᴴ * A)

omit [DecidableEq m] in
theorem positivePart_posSemidef (A : Matrix m n 𝕜) : (positivePart A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

omit [DecidableEq m] in
theorem positivePart_mul_self (A : Matrix m n 𝕜) : positivePart A * positivePart A = Aᴴ * A :=
  CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg

omit [DecidableEq m] in
theorem positivePart_eq_of_posSemidef (A : Matrix m n 𝕜) (P : Matrix n n 𝕜)
    (hP : P.PosSemidef) (h : P * P = Aᴴ * A) : positivePart A = P :=
  CFC.sqrt_unique h hP.nonneg

/-- The positive factor preserves exactly the norms of the images under A. -/
theorem norm_positivePart (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖(positivePart A).toEuclideanLin x‖ = ‖A.toEuclideanLin x‖ := by
  let p := (positivePart A).toEuclideanLin
  let a := A.toEuclideanLin
  have hp : p.adjoint = p := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (positivePart_posSemidef A).isHermitian.eq]
  have hcomp : p.comp p = a.adjoint.comp a := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, positivePart_mul_self]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖p x‖ ^ 2 = re (inner 𝕜 x (p.adjoint (p x))) := by
      rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
    _ = re (inner 𝕜 x (a.adjoint (a x))) := by
      rw [hp]
      exact congrArg (fun t => re (inner 𝕜 x t)) (LinearMap.congr_fun hcomp x)
    _ = ‖a x‖ ^ 2 := by rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

theorem ker_positivePart (A : Matrix m n 𝕜) :
    (positivePart A).toEuclideanLin.ker = A.toEuclideanLin.ker := by
  ext x
  simp only [LinearMap.mem_ker]
  calc
    _ ↔ ‖(positivePart A).toEuclideanLin x‖ = 0 := norm_eq_zero.symm
    _ ↔ _ := by rw [norm_positivePart, norm_eq_zero]

theorem range_positivePart (A : Matrix m n 𝕜) :
    (positivePart A).toEuclideanLin.range = A.toEuclideanLin.kerᗮ := by
  rw [← ker_positivePart A, LinearMap.orthogonal_ker,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact congrArg (fun P : Matrix n n 𝕜 => P.toEuclideanLin.range)
    (positivePart_posSemidef A).isHermitian.eq.symm

/-- On the range of the positive factor, send the class represented by P x to A x. -/
noncomputable def polarRangeMap (A : Matrix m n 𝕜) :
    (positivePart A).toEuclideanLin.range →ₗᵢ[𝕜] EuclideanSpace 𝕜 m := by
  let p := (positivePart A).toEuclideanLin
  let a := A.toEuclideanLin
  let g := (p.ker.liftQ a (ker_positivePart A).le).comp p.quotKerEquivRange.symm.toLinearMap
  have hg (x : EuclideanSpace 𝕜 n) : g ⟨p x, LinearMap.mem_range_self p x⟩ = a x := by
    change p.ker.liftQ a (ker_positivePart A).le
      (p.quotKerEquivRange.symm ⟨p x, LinearMap.mem_range_self p x⟩) = a x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, hx⟩ := y.property
  have he : (⟨p x, LinearMap.mem_range_self p x⟩ : p.range) = y := Subtype.ext hx
  rw [← he, hg]
  exact (norm_positivePart A x).symm

@[simp]
theorem polarRangeMap_on_image (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    polarRangeMap A ⟨(positivePart A).toEuclideanLin x, LinearMap.mem_range_self _ x⟩ =
      A.toEuclideanLin x := by
  change (LinearMap.ker (positivePart A).toEuclideanLin).liftQ A.toEuclideanLin
      (ker_positivePart A).le ((positivePart A).toEuclideanLin.quotKerEquivRange.symm
        ⟨(positivePart A).toEuclideanLin x, LinearMap.mem_range_self _ x⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem range_polarRangeMap (A : Matrix m n 𝕜) :
    (polarRangeMap A).toLinearMap.range = A.toEuclideanLin.range := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := v.property
    have he : (⟨(positivePart A).toEuclideanLin x, LinearMap.mem_range_self _ x⟩ :
        (positivePart A).toEuclideanLin.range) = v := Subtype.ext hx
    rw [← he]
    exact ⟨x, (polarRangeMap_on_image A x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(positivePart A).toEuclideanLin x, LinearMap.mem_range_self _ x⟩,
      polarRangeMap_on_image A x⟩

/-- The partial factor equals the isometric range map on the range of P and
is zero on its orthogonal complement. -/
noncomputable def partialFactor (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Matrix.toEuclideanLin.symm
    ((polarRangeMap A).toLinearMap.comp (positivePart A).toEuclideanLin.range.orthogonalProjection.toLinearMap)

theorem partialFactor_on_range (A : Matrix m n 𝕜) (x : (positivePart A).toEuclideanLin.range) :
    (partialFactor A).toEuclideanLin x = polarRangeMap A x := by
  rw [partialFactor, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
  change polarRangeMap A ((positivePart A).toEuclideanLin.range.orthogonalProjection x) = _
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self]

theorem partialFactor_mul_positivePart (A : Matrix m n 𝕜) : partialFactor A * positivePart A = A := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same]
  apply LinearMap.ext
  intro x
  exact (partialFactor_on_range A
    ⟨(positivePart A).toEuclideanLin x, LinearMap.mem_range_self _ x⟩).trans
    (polarRangeMap_on_image A x)

theorem partialFactor_on_kernel (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (hx : x ∈ A.toEuclideanLin.ker) : (partialFactor A).toEuclideanLin x = 0 := by
  have hp : (positivePart A).toEuclideanLin.range.orthogonalProjection x = 0 := by
    apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    rw [range_positivePart, Submodule.orthogonal_orthogonal]
    exact hx
  rw [partialFactor, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
  change polarRangeMap A ((positivePart A).toEuclideanLin.range.orthogonalProjection x) = _
  rw [hp, map_zero]

/-- 「矩形矩阵的极分解」. The factor vanishing on the kernel is unique,
including for singular and rectangular matrices. -/
theorem exists_unique_partialFactor (A : Matrix m n 𝕜) :
    ∃! U : Matrix m n 𝕜, U * positivePart A = A ∧
      ∀ x ∈ A.toEuclideanLin.ker, U.toEuclideanLin x = 0 := by
  refine ⟨partialFactor A, ⟨partialFactor_mul_positivePart A, partialFactor_on_kernel A⟩, ?_⟩
  rintro U ⟨hu, hzero⟩
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  have htop : A.toEuclideanLin.ker ⊔ (positivePart A).toEuclideanLin.range = ⊤ := by
    rw [range_positivePart]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hx : x ∈ A.toEuclideanLin.ker ⊔ (positivePart A).toEuclideanLin.range := by simp [htop]
  obtain ⟨y, hy, z, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add, hzero y hy, partialFactor_on_kernel A y hy, zero_add, zero_add]
  have hcoord : (U * positivePart A).toEuclideanLin v = A.toEuclideanLin v :=
    congrArg (fun M : Matrix m n 𝕜 => M.toEuclideanLin v) hu
  rw [Matrix.toLpLin_mul_same] at hcoord
  exact hcoord.trans ((partialFactor_on_range A
    ⟨(positivePart A).toEuclideanLin v, LinearMap.mem_range_self _ v⟩).trans
      (polarRangeMap_on_image A v)).symm

/-- A square matrix has a unitary extension of its partial polar factor. -/
theorem exists_unitary_polar (A : Matrix n n 𝕜) :
    ∃ Q : Matrix n n 𝕜, Q ∈ unitary (Matrix n n 𝕜) ∧ Q * positivePart A = A ∧
      ∀ x ∈ A.toEuclideanLin.kerᗮ, Q.toEuclideanLin x = (partialFactor A).toEuclideanLin x := by
  let L := (polarRangeMap A).extend
  let Q := Matrix.toEuclideanLin.symm L.toLinearMap
  have hQ : Q.toEuclideanLin = L.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hU : Qᴴ * Q = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toLpLin_one, hQ]
    apply LinearMap.ext
    intro x
    apply ext_inner_left 𝕜
    intro y
    change inner 𝕜 y (L.toLinearMap.adjoint (L x)) = inner 𝕜 y x
    rw [LinearMap.adjoint_inner_right]
    exact L.inner_map_map y x
  refine ⟨Q, Matrix.mem_unitaryGroup_iff'.mpr hU, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, hQ]
    apply LinearMap.ext
    intro x
    change L ((positivePart A).toEuclideanLin x) = A.toEuclideanLin x
    exact ((polarRangeMap A).extend_apply
      ⟨(positivePart A).toEuclideanLin x, LinearMap.mem_range_self _ x⟩).trans
        (polarRangeMap_on_image A x)
  · intro x hx
    have hm : x ∈ (positivePart A).toEuclideanLin.range := range_positivePart A ▸ hx
    rw [hQ]
    exact ((polarRangeMap A).extend_apply ⟨x, hm⟩).trans (partialFactor_on_range A ⟨x, hm⟩).symm

/-- Agreement on the surviving domain directions characterizes all complements. -/
theorem mul_positivePart_eq_iff_agrees (A : Matrix m n 𝕜) (U : Matrix m n 𝕜) :
    U * positivePart A = A ↔
      ∀ x ∈ A.toEuclideanLin.kerᗮ, U.toEuclideanLin x = (partialFactor A).toEuclideanLin x := by
  constructor
  · intro h x hx
    rw [← range_positivePart A] at hx
    obtain ⟨y, rfl⟩ := hx
    have h' : (U * positivePart A).toEuclideanLin y = A.toEuclideanLin y :=
      congrArg (fun M : Matrix m n 𝕜 => M.toEuclideanLin y) h
    rw [Matrix.toLpLin_mul_same] at h'
    exact h'.trans ((partialFactor_on_range A
      ⟨(positivePart A).toEuclideanLin y, LinearMap.mem_range_self _ y⟩).trans
        (polarRangeMap_on_image A y)).symm
  · intro h
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same]
    apply LinearMap.ext
    intro y
    exact (h _ (range_positivePart A ▸ LinearMap.mem_range_self _ y)).trans
      ((partialFactor_on_range A
        ⟨(positivePart A).toEuclideanLin y, LinearMap.mem_range_self _ y⟩).trans
          (polarRangeMap_on_image A y))

/-- For an invertible square matrix the factor is exactly A P⁻¹. -/
theorem factor_eq_mul_inv (A Q : Matrix n n 𝕜) (hA : IsUnit A)
    (hQ : Q * positivePart A = A) : Q = A * (positivePart A)⁻¹ := by
  have hP : IsUnit (positivePart A).det := by
    apply isUnit_of_mul_isUnit_right (x := Q.det)
    rw [← Matrix.det_mul, hQ]
    exact (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc
    Q = (Q * positivePart A) * (positivePart A)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, mul_one]
    _ = _ := by rw [hQ]

/-- The square unitary polar factor is unique for invertible matrices. -/
theorem exists_unique_unitary_polar (A : Matrix n n 𝕜) (hA : IsUnit A) :
    ∃! Q : unitary (Matrix n n 𝕜), Q.val * positivePart A = A := by
  obtain ⟨Q, hQ, hpol, -⟩ := exists_unitary_polar A
  refine ⟨⟨Q, hQ⟩, hpol, fun W hW => Subtype.ext ?_⟩
  exact (factor_eq_mul_inv A W.val hA hW).trans (factor_eq_mul_inv A Q hA hpol).symm

end RectangularPolarDecomposition

section UnitaryDistance

section Frobenius

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The squared Frobenius norm, independently of the active matrix norm instance. -/
noncomputable def frobeniusSq (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frobeniusSq_eq_norm_sq (A : Matrix m n 𝕜) : frobeniusSq A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

theorem frobeniusSq_eq_re_trace (A : Matrix m n 𝕜) :
    frobeniusSq A = re (Matrix.trace (Aᴴ * A)) := by
  unfold frobeniusSq Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  rw [Finset.sum_comm]
  simp only [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

end Frobenius


variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private theorem unitary_adjoint_mul (B : unitary (Matrix n n 𝕜)) :
    B.valᴴ * B.val = 1 :=
  Unitary.coe_star_mul_self B

private theorem unitary_mul_adjoint (B : unitary (Matrix n n 𝕜)) :
    B.val * B.valᴴ = 1 :=
  Unitary.coe_mul_star_self B

private theorem column_norm_sq (B : unitary (Matrix n n 𝕜)) (j : n) :
    ∑ i, ‖B.val i j‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix n n 𝕜 => re (M j j)) (unitary_adjoint_mul B)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, RCLike.star_def,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, Matrix.one_apply_eq, RCLike.one_re] using h

private theorem entry_norm_le_one (B : unitary (Matrix n n 𝕜)) (i j : n) :
    ‖B.val i j‖ ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun k : n => ‖B.val k j‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [column_norm_sq B j] at h
  nlinarith [norm_nonneg (B.val i j)]

private theorem re_diagonal_le_one (B : unitary (Matrix n n 𝕜)) (j : n) :
    re (B.val j j) ≤ 1 :=
  (RCLike.re_le_norm _).trans (entry_norm_le_one B j j)

private theorem column_eq_of_re_diagonal_eq_one (B : unitary (Matrix n n 𝕜)) (j : n)
    (hj : re (B.val j j) = 1) :
    ∀ i, B.val i j = (1 : Matrix n n 𝕜) i j := by
  have hd : B.val j j = 1 := by
    have hle : ‖B.val j j‖ ≤ re (B.val j j) :=
      hj ▸ entry_norm_le_one B j j
    rw [← RCLike.re_eq_self_of_le hle, hj, RCLike.ofReal_one]
  intro i
  by_cases hij : i = j
  · subst i
    simp [hd]
  have hsum := column_norm_sq B j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hd, norm_one, one_pow] at hsum
  have hzero : ∑ x ∈ Finset.univ.erase j, ‖B.val x j‖ ^ 2 = 0 := by linarith
  have h := Finset.single_le_sum
    (f := fun k : n => ‖B.val k j‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  rw [hzero] at h
  rw [Matrix.one_apply_ne hij, ← norm_eq_zero]
  nlinarith [norm_nonneg (B.val i j)]

private theorem frobeniusSq_sub_unitary (A : Matrix n n 𝕜) (W : unitary (Matrix n n 𝕜)) :
    frobeniusSq (A - W.val) =
      frobeniusSq A + (Fintype.card n : ℝ) - 2 * re (Matrix.trace (W.valᴴ * A)) := by
  have hcross : Aᴴ * W.val = (W.valᴴ * A)ᴴ := by simp
  have hone : re (Matrix.trace (1 : Matrix n n 𝕜)) = (Fintype.card n : ℝ) := by simp
  rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace, Matrix.conjTranspose_sub, sub_mul,
    mul_sub, mul_sub, unitary_adjoint_mul, hcross, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_conjTranspose, map_sub, map_sub, map_sub, RCLike.star_def,
    RCLike.conj_re, hone]
  ring

/-- The singular values of a square matrix, indexed by an orthonormal eigenbasis
of its positive polar factor. -/
noncomputable def polarSingularValue (A : Matrix n n 𝕜) : n → ℝ :=
  (positivePart_posSemidef A).isHermitian.eigenvalues

theorem polarSingularValue_nonneg (A : Matrix n n 𝕜) (i : n) :
    0 ≤ polarSingularValue A i :=
  (positivePart_posSemidef A).eigenvalues_nonneg i

private theorem diagonal_real_norm_sq (s : n → ℝ) :
    frobeniusSq (Matrix.diagonal (fun i => (s i : 𝕜))) = ∑ i, (s i)^2 := by
  rw [frobeniusSq_eq_re_trace, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, map_sum]
  congr with i
  simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
    RCLike.ofReal_re, pow_two]

private theorem frobeniusSq_unitary_conj (A : Matrix n n 𝕜) (S : unitary (Matrix n n 𝕜))
    (s : n → ℝ)
    (hA : A = S.val * Matrix.diagonal (fun i => (s i : 𝕜)) * S.valᴴ) :
    frobeniusSq A = ∑ i, (s i)^2 := by
  rw [← diagonal_real_norm_sq (𝕜 := 𝕜) s, frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace, hA,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1
  let D : Matrix n n 𝕜 := Matrix.diagonal fun i => (s i : 𝕜)
  have h : (S.val * (Dᴴ * S.valᴴ)) * (S.val * D * S.valᴴ) =
      S.val * ((Dᴴ * D) * S.valᴴ) := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (S.val * Dᴴ), unitary_adjoint_mul, mul_one]
  change Matrix.trace ((S.val * (Dᴴ * S.valᴴ)) *
    (S.val * D * S.valᴴ)) = _
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc, unitary_adjoint_mul, mul_one]

/-- Distance expansion in a diagonalization of the positive factor. It keeps
the directional loss term used for the equality and orientation cases. -/
theorem frobeniusSq_sub_polar (A : Matrix n n 𝕜) (Q S W : unitary (Matrix n n 𝕜))
    (s : n → ℝ) (hQ : Q.val * positivePart A = A)
    (hS : positivePart A = S.val * Matrix.diagonal (fun i => (s i : 𝕜)) * S.valᴴ) :
    frobeniusSq (A - W.val) = (∑ i, (s i - 1)^2) +
      2 * ∑ i, s i * (1 - re ((star S * star W * Q * S).val i i)) := by
  let D : Matrix n n 𝕜 := Matrix.diagonal fun i => (s i : 𝕜)
  let B : unitary (Matrix n n 𝕜) := star S * star W * Q * S
  have hn : frobeniusSq A = ∑ i, (s i)^2 := by
    have hc : frobeniusSq A = frobeniusSq (positivePart A) := by
      simp only [frobeniusSq_eq_re_trace, (positivePart_posSemidef A).isHermitian.eq,
        positivePart_mul_self]
    exact hc.trans (frobeniusSq_unitary_conj _ S s hS)
  have ht : re (Matrix.trace (W.valᴴ * A)) = ∑ i, s i * re (B.val i i) := by
    rw [← hQ, hS]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    change re (Matrix.trace (B.val * D)) = _
    unfold Matrix.trace
    simp only [Matrix.diag_apply, D, Matrix.mul_diagonal, map_sum, RCLike.mul_re,
      RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, mul_comm]
  change frobeniusSq (A - W.val) = (∑ i, (s i - 1)^2) +
    2 * ∑ i, s i * (1 - re (B.val i i))
  have hc : (Fintype.card n : ℝ) = ∑ _ : n, (1 : ℝ) := by simp
  rw [frobeniusSq_sub_unitary, hn, ht, hc]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem polarCoordinates_mul_diagonal (A : Matrix n n 𝕜) (Q S W : unitary (Matrix n n 𝕜))
    (s : n → ℝ) (hQ : Q.val * positivePart A = A)
    (hS : positivePart A = S.val * Matrix.diagonal (fun i => (s i : 𝕜)) * S.valᴴ) :
    (star S * star W * Q * S).val * Matrix.diagonal (fun i => (s i : 𝕜)) =
      Matrix.diagonal (fun i => (s i : 𝕜)) ↔ W.val * positivePart A = A := by
  let D : Matrix n n 𝕜 := Matrix.diagonal fun i => (s i : 𝕜)
  have hL : (star S * star W * Q * S).val * D =
      (W.val * S.val)ᴴ * A * S.val := by
    rw [← hQ, hS, Matrix.conjTranspose_mul]
    change S.valᴴ * W.valᴴ * Q.val * S.val * D =
      S.valᴴ * W.valᴴ * (Q.val * (S.val * D * S.valᴴ)) * S.val
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (_ * D), unitary_adjoint_mul, mul_one]
  have hR : D = (W.val * S.val)ᴴ * (W.val * positivePart A) * S.val := by
    rw [hS, Matrix.conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc S.valᴴ, unitary_adjoint_mul, mul_one,
      unitary_adjoint_mul, one_mul, Matrix.mul_assoc D, unitary_adjoint_mul, mul_one]
  change (_ : Matrix n n 𝕜) * D = D ↔ _
  rw [hL, hR]
  constructor
  · intro h
    have h' := congrArg (fun T : Matrix n n 𝕜 =>
      (W.val * S.val) * T * S.valᴴ) h
    change _ * (_ * A * S.val) * _ = _ * (_ * (W.val * positivePart A) * S.val) * _ at h'
    have hWS := unitary_mul_adjoint (W * S)
    change (W.val * S.val) * (W.val * S.val)ᴴ = 1 at hWS
    simp only [← Matrix.mul_assoc, hWS, one_mul, Matrix.mul_assoc _ S.val,
      unitary_mul_adjoint, mul_one] at h'
    exact h'.symm
  · intro h
    rw [h]

private theorem diagonal_loss_eq_zero (B : unitary (Matrix n n 𝕜)) (s : n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ i, s i * (1 - re (B.val i i))) = 0 ↔
      B.val * Matrix.diagonal (fun i => (s i : 𝕜)) =
      Matrix.diagonal (fun i => (s i : 𝕜)) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hs i)
    (sub_nonneg.mpr (re_diagonal_le_one B i)))]
  constructor
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, ← Matrix.one_mul (Matrix.diagonal (fun i => (s i : 𝕜))),
      Matrix.mul_diagonal]
    rcases mul_eq_zero.mp (h j (Finset.mem_univ j)) with hj | hj
    · simp [hj]
    · rw [column_eq_of_re_diagonal_eq_one B j (sub_eq_zero.mp hj).symm i]
  · intro h i _
    by_cases hi : s i = 0
    · simp [hi]
    have hii := congrArg (fun M : Matrix n n 𝕜 => M i i) h
    change (B.val * Matrix.diagonal (fun j => (s j : 𝕜))) i i =
      Matrix.diagonal (fun j => (s j : 𝕜)) i i at hii
    rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at hii
    have hRe : re (B.val i i) = 1 := by
      have he : B.val i i = 1 := mul_right_cancel₀ (RCLike.ofReal_ne_zero.mpr hi) (by simpa only [one_mul] using hii)
      simp [he]
    simp [hRe]

/-- A polar complement is a minimizer, with its exact distance. This version
permits any orthonormal diagonalization of the positive factor. -/
theorem nearest_unitary_of_diagonalization (A : Matrix n n 𝕜) (Q S : unitary (Matrix n n 𝕜))
    (s : n → ℝ) (hs : ∀ i, 0 ≤ s i) (hQ : Q.val * positivePart A = A)
    (hS : positivePart A = S.val * Matrix.diagonal (fun i => (s i : 𝕜)) * S.valᴴ) :
    (∀ W : unitary (Matrix n n 𝕜), (∑ i, (s i - 1)^2) ≤ frobeniusSq (A - W.val)) ∧
      (∀ W : unitary (Matrix n n 𝕜), frobeniusSq (A - W.val) = (∑ i, (s i - 1)^2) ↔
        W.val * positivePart A = A) := by
  constructor
  · intro W
    rw [frobeniusSq_sub_polar A Q S W s hQ hS]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hs i)
        (sub_nonneg.mpr (re_diagonal_le_one _ i))))
  · intro W
    rw [frobeniusSq_sub_polar A Q S W s hQ hS, add_eq_left,
      mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), diagonal_loss_eq_zero _ s hs,
      polarCoordinates_mul_diagonal A Q S W s hQ hS]

/-- 「最近酉矩阵」. The complete set of minimizers consists of the unitary
extensions of the partial polar factor, also over the reals. -/
theorem nearest_unitary (A : Matrix n n 𝕜) :
    IsLeast (Set.range fun W : unitary (Matrix n n 𝕜) => frobeniusSq (A - W.val))
      (∑ i, (polarSingularValue A i - 1)^2) ∧
    (∀ W : unitary (Matrix n n 𝕜), frobeniusSq (A - W.val) =
      (∑ i, (polarSingularValue A i - 1)^2) ↔ W.val * positivePart A = A) := by
  obtain ⟨Q, hQ, hpol, -⟩ := exists_unitary_polar A
  let H := (positivePart_posSemidef A).isHermitian
  have hS : positivePart A = H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (polarSingularValue A i : 𝕜)) *
        H.eigenvectorUnitary.valᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply] using H.spectral_theorem
  obtain ⟨hge, heq⟩ := nearest_unitary_of_diagonalization A ⟨Q, hQ⟩ H.eigenvectorUnitary
    (polarSingularValue A) (polarSingularValue_nonneg A) hpol hS
  exact ⟨⟨⟨⟨Q, hQ⟩, (heq ⟨Q, hQ⟩).mpr hpol⟩, by rintro _ ⟨W, rfl⟩; exact hge W⟩, heq⟩

end UnitaryDistance

section Orientation

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem det_unitary_real_sq (B : unitary (Matrix n n ℝ)) : B.val.det * B.val.det = 1 := by
  have h := (Matrix.det_of_mem_unitary B.property).1
  simpa only [star_trivial] using h

private theorem det_unitary_real_eq_sign (B : unitary (Matrix n n ℝ)) :
    B.val.det = 1 ∨ B.val.det = -1 := by
  have hs := det_unitary_real_sq B
  have h : (B.val.det - 1) * (B.val.det + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

omit [DecidableEq n] in
private theorem sum_mulVec_sq_le (M : Matrix n n ℝ) (x : n → ℝ) :
    (∑ i, ((M *ᵥ x) i)^2) ≤ frobeniusSq M * ∑ j, (x j)^2 := by
  unfold frobeniusSq
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (M i) x

private theorem trace_le_of_det_neg (B : unitary (Matrix n n ℝ)) (hB : B.val.det = -1) :
    B.val.trace ≤ (Fintype.card n : ℝ) - 2 := by
  have hid : B.valᵀ * B.val = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using unitary_adjoint_mul B
  have hdet : (1 + B.val).det = 0 := by
    have hmul : B.valᵀ * (1 + B.val) = (1 + B.val)ᵀ := by
      rw [mul_add, mul_one, hid, Matrix.transpose_add, Matrix.transpose_one, add_comm]
    have h := congrArg Matrix.det hmul
    change (B.valᵀ * (1 + B.val)).det = ((1 + B.val)ᵀ).det at h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hB] at h
    linarith
  obtain ⟨x, hx, hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg'] at hBx
  have hle := sum_mulVec_sq_le (B.val - 1) x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBx] at hle
  have hsum : (∑ i, ((-x - x) i)^2) = 4 * ∑ i, (x i)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by change (-x i - x i)^2 = _; ring
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hp : 0 < ∑ i, (x i)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hfour : 4 ≤ frobeniusSq (B.val - 1) :=
    (mul_le_mul_iff_of_pos_right hp).mp (hsum ▸ hle)
  have hb : frobeniusSq (B.val - 1) = 2 * ((Fintype.card n : ℝ) - B.val.trace) := by
    have hn : frobeniusSq B.val = (Fintype.card n : ℝ) := by
      rw [frobeniusSq_eq_re_trace, unitary_adjoint_mul]
      simp
    have h := frobeniusSq_sub_unitary B.val (1 : unitary (Matrix n n ℝ))
    change frobeniusSq (B.val - 1) =
      frobeniusSq B.val + (Fintype.card n : ℝ) - 2 * re (Matrix.trace ((1 : Matrix n n ℝ)ᴴ * B.val)) at h
    rw [hn, Matrix.conjTranspose_one, one_mul, RCLike.re_to_real] at h
    linarith
  linarith

/-- The real orthogonal reflection reversing just one coordinate direction. -/
private noncomputable def coordinateReflection (k : n) : unitary (Matrix n n ℝ) := by
  let r : n → ℝ := fun i => if i = k then -1 else 1
  refine ⟨Matrix.diagonal r, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (Matrix.diagonal r)ᴴ * Matrix.diagonal r = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = k <;> simp [r, hi]

private theorem coordinateReflection_apply (k i : n) :
    (coordinateReflection k).val i i = if i = k then -1 else 1 :=
  Matrix.diagonal_apply_eq _ i

private theorem coordinateReflection_det (k : n) : (coordinateReflection k).val.det = -1 := by
  show (Matrix.diagonal (fun i : n => if i = k then (-1 : ℝ) else 1)).det = -1
  rw [Matrix.det_diagonal, Finset.prod_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact (h (Finset.mem_univ k)).elim

private theorem coordinateReflection_star (k : n) : star (coordinateReflection k) = coordinateReflection k := by
  apply Subtype.ext
  let r : n → ℝ := fun i => if i = k then -1 else 1
  change (Matrix.diagonal r)ᴴ = Matrix.diagonal r
  simp

private theorem det_polarCoordinates (Q S W : unitary (Matrix n n ℝ)) :
    (star S * star W * Q * S).val.det = W.val.det * Q.val.det := by
  change (S.valᴴ * W.valᴴ * Q.val * S.val).det = _
  simp only [Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
  calc
    S.val.det * W.val.det * Q.val.det * S.val.det =
      (S.val.det * S.val.det) * (W.val.det * Q.val.det) := by ring
    _ = _ := by rw [det_unitary_real_sq, one_mul]

private theorem reflectedFactor_det (Q S : unitary (Matrix n n ℝ)) (k : n) :
    (Q * S * coordinateReflection k * star S).val.det = -Q.val.det := by
  change (Q.val * S.val * (coordinateReflection k).val * S.valᴴ).det = _
  simp only [Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose,
    coordinateReflection_det]
  have hs := det_unitary_real_sq S
  calc
    Q.val.det * S.val.det * (-1) * S.val.det = -Q.val.det * (S.val.det * S.val.det) := by ring
    _ = _ := by rw [hs, mul_one]

private theorem reflectedFactor_coordinates (Q S : unitary (Matrix n n ℝ)) (k : n) :
    star S * star (Q * S * coordinateReflection k * star S) * Q * S = coordinateReflection k := by
  calc
    _ = star (coordinateReflection k) := by
      simp only [Unitary.star_eq_inv]
      group
    _ = _ := coordinateReflection_star k

private theorem det_positivePart_eq_prod (A : Matrix n n ℝ) (S : unitary (Matrix n n ℝ)) (s : n → ℝ)
    (hS : positivePart A = S.val * Matrix.diagonal s * S.valᴴ) :
    (positivePart A).det = ∏ i, s i := by
  rw [hS, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
  calc
    S.val.det * (∏ i, s i) * S.val.det = (S.val.det * S.val.det) * (∏ i, s i) := by ring
    _ = _ := by rw [det_unitary_real_sq, one_mul]

private theorem det_eq_one_of_specialOrthogonal (W : Matrix.specialOrthogonalGroup n ℝ) : W.val.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp W.property).2

private def orientationForget (W : Matrix.specialOrthogonalGroup n ℝ) : unitary (Matrix n n ℝ) :=
  ⟨W.val, (Matrix.mem_specialOrthogonalGroup_iff.mp W.property).1⟩

private def orientationRestrict (W : unitary (Matrix n n ℝ)) (h : W.val.det = 1) :
    Matrix.specialOrthogonalGroup n ℝ :=
  ⟨W.val, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨W.property, h⟩⟩

private theorem reflectedFactor_distance (A : Matrix n n ℝ) (Q S : unitary (Matrix n n ℝ))
    (s : n → ℝ) (hQ : Q.val * positivePart A = A)
    (hS : positivePart A = S.val * Matrix.diagonal s * S.valᴴ) (k : n) :
    frobeniusSq (A - (Q * S * coordinateReflection k * star S).val) =
      (∑ i, (s i - 1)^2) + 4 * s k := by
  rw [frobeniusSq_sub_polar A Q S (Q * S * coordinateReflection k * star S) s hQ hS,
    reflectedFactor_coordinates]
  have he : (∑ i, s i * (1 - re ((coordinateReflection k).val i i))) = 2 * s k := by
    simp only [coordinateReflection_apply, RCLike.re_to_real]
    rw [Finset.sum_eq_single k]
    · simp
      ring
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_univ k)).elim
  rw [he]
  ring

/-- For a chosen spectral diagonalization, the orthogonal minimum is attained
inside the special orthogonal group whenever the input determinant is nonnegative. -/
theorem nearest_specialOrthogonal_nonneg_of_diagonalization (A : Matrix n n ℝ)
    (Q S : unitary (Matrix n n ℝ)) (s : n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hQ : Q.val * positivePart A = A)
    (hS : positivePart A = S.val * Matrix.diagonal s * S.valᴴ) (ha : 0 ≤ A.det) :
    IsLeast (Set.range fun W : Matrix.specialOrthogonalGroup n ℝ => frobeniusSq (A - W.val))
      (∑ i, (s i - 1)^2) := by
  obtain ⟨hle, heq⟩ := nearest_unitary_of_diagonalization A Q S s hs hQ hS
  refine ⟨?_, ?_⟩
  · rcases det_unitary_real_eq_sign Q with hpos | hneg
    · exact ⟨orientationRestrict Q hpos, (heq Q).mpr hQ⟩
    have hp := (positivePart_posSemidef A).det_nonneg
    rw [← hQ, Matrix.det_mul, hneg] at ha
    have hpd : (positivePart A).det = 0 := by linarith
    rw [det_positivePart_eq_prod A S s hS, Finset.prod_eq_zero_iff] at hpd
    obtain ⟨k, -, hk⟩ := hpd
    have hd := reflectedFactor_det Q S k
    rw [hneg, neg_neg] at hd
    refine ⟨orientationRestrict _ hd, ?_⟩
    change frobeniusSq (A - (Q * S * coordinateReflection k * star S).val) = _
    rw [reflectedFactor_distance A Q S s hQ hS, hk, mul_zero, add_zero]
  · rintro _ ⟨W, rfl⟩
    exact hle (orientationForget W)

/-- The negative-determinant case, using any index of a smallest singular value.
The witness is obtained by reflecting that coordinate of a polar complement. -/
theorem nearest_specialOrthogonal_neg_of_diagonalization (A : Matrix n n ℝ)
    (Q S : unitary (Matrix n n ℝ)) (s : n → ℝ)
    (hQ : Q.val * positivePart A = A)
    (hS : positivePart A = S.val * Matrix.diagonal s * S.valᴴ) (ha : A.det < 0)
    (k : n) (hkn : 0 ≤ s k) (hk : ∀ i, s k ≤ s i) :
    IsLeast (Set.range fun W : Matrix.specialOrthogonalGroup n ℝ => frobeniusSq (A - W.val))
      ((∑ i, (s i - 1)^2) + 4 * s k) := by
  have hq : Q.val.det = -1 := by
    rcases det_unitary_real_eq_sign Q with h | h
    · have hpn := (positivePart_posSemidef A).det_nonneg
      rw [← hQ, Matrix.det_mul, h, one_mul] at ha
      linarith
    · exact h
  refine ⟨?_, ?_⟩
  · have hd := reflectedFactor_det Q S k
    rw [hq, neg_neg] at hd
    exact ⟨orientationRestrict _ hd, reflectedFactor_distance A Q S s hQ hS k⟩
  · rintro _ ⟨W, rfl⟩
    let B := star S * star (orientationForget W) * Q * S
    have hb : B.val.det = -1 := by
      change (star S * star (orientationForget W) * Q * S).val.det = -1
      rw [det_polarCoordinates, show (orientationForget W).val.det = 1 from
        det_eq_one_of_specialOrthogonal W, hq, one_mul]
    have ht := trace_le_of_det_neg B hb
    have hsum : 2 ≤ ∑ i, (1 - B.val i i) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact le_sub_comm.mp ht
    have hl : 2 * s k ≤ ∑ i, s i * (1 - B.val i i) := by
      calc
        2 * s k ≤ (∑ i, (1 - B.val i i)) * s k := mul_le_mul_of_nonneg_right hsum hkn
        _ = ∑ i, s k * (1 - B.val i i) := by rw [mul_comm, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hk i) (sub_nonneg.mpr (re_diagonal_le_one B i))
    change _ ≤ frobeniusSq (A - (orientationForget W).val)
    rw [frobeniusSq_sub_polar A Q S (orientationForget W) s hQ hS]
    change _ ≤ (∑ i, (s i - 1)^2) + 2 * ∑ i, s i * (1 - B.val i i)
    linarith

private theorem polar_real_diagonalization (A : Matrix n n ℝ) :
    ∃ S : unitary (Matrix n n ℝ),
      positivePart A = S.val * Matrix.diagonal (polarSingularValue A) * S.valᴴ := by
  let H := (positivePart_posSemidef A).isHermitian
  exact ⟨H.eigenvectorUnitary, by simpa only [Unitary.conjStarAlgAut_apply] using H.spectral_theorem⟩

/-- Math Workspace anchor: h-94a5578e64a5592e
「最近的保取向正交矩阵」, including singular inputs and dimension zero. -/
theorem nearest_specialOrthogonal_nonneg (A : Matrix n n ℝ) (ha : 0 ≤ A.det) :
    IsLeast (Set.range fun W : Matrix.specialOrthogonalGroup n ℝ => frobeniusSq (A - W.val))
      (∑ i, (polarSingularValue A i - 1)^2) := by
  obtain ⟨Q, hQ, hpol, -⟩ := exists_unitary_polar A
  obtain ⟨S, hS⟩ := polar_real_diagonalization A
  exact nearest_specialOrthogonal_nonneg_of_diagonalization A ⟨Q, hQ⟩ S _
    (polarSingularValue_nonneg A) hpol hS ha

/-- 「最近的保取向正交矩阵」. With negative determinant, the increment
over the orthogonal minimum is exactly four times the least singular value. -/
theorem nearest_specialOrthogonal_neg (A : Matrix n n ℝ) (ha : A.det < 0) :
    ∃ k : n, (∀ i, polarSingularValue A k ≤ polarSingularValue A i) ∧
      IsLeast (Set.range fun W : Matrix.specialOrthogonalGroup n ℝ => frobeniusSq (A - W.val))
        ((∑ i, (polarSingularValue A i - 1)^2) + 4 * polarSingularValue A k) := by
  obtain ⟨Q, hQ, hpol, -⟩ := exists_unitary_polar A
  obtain ⟨S, hS⟩ := polar_real_diagonalization A
  have hnonempty : (Finset.univ : Finset n).Nonempty := by
    by_contra! h
    haveI : IsEmpty n := ⟨fun i => by
      have hi : i ∈ (Finset.univ : Finset n) := Finset.mem_univ i
      simp [h] at hi⟩
    have hdet : A.det = 1 := Matrix.det_isEmpty
    linarith
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (polarSingularValue A) hnonempty
  have hki i := hk i (Finset.mem_univ i)
  exact ⟨k, hki, nearest_specialOrthogonal_neg_of_diagonalization A ⟨Q, hQ⟩ S _ hpol hS ha
    k (polarSingularValue_nonneg A k) hki⟩

end Orientation

section ConcreteSquareExamples

private theorem positivePart_of_polar {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (Q : unitary (Matrix n n 𝕜)) (P : Matrix n n 𝕜)
    (hP : P.PosSemidef) (hA : Q.val * P = A) : positivePart A = P := by
  apply positivePart_eq_of_posSemidef A P hP
  rw [← hA, Matrix.conjTranspose_mul, hP.isHermitian.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc P, unitary_adjoint_mul, mul_one]

private theorem real_diagonal_psd {n : Type*} [DecidableEq n] (s : n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (Matrix.diagonal s).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr hs

private def swapTwo : unitary (Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨!![0, 1; 1, 0], Matrix.mem_unitaryGroup_iff'.mpr (by
    change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * !![0, 1; 1, 0] = 1
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, star_trivial]
    fin_cases i <;> fin_cases j <;> norm_num)⟩

private def quarterTurn : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, 1; -1, 0], Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mpr (by norm_num)⟩

/-- 「练习 16.2」 and its answer. The swap is the unique nearest orthogonal
matrix, and the specified quarter-turn is a nearest orientation-preserving one. -/
theorem exercise02 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    positivePart A = Matrix.diagonal ![1, 2] ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ R : Matrix.orthogonalGroup (Fin 2) ℝ,
        1 ≤ frobeniusSq (A - R.val) ∧ (frobeniusSq (A - R.val) = 1 ↔ R.val = Q)) ∧
      W = Q * Matrix.diagonal ![-1, 1] ∧
      W ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧ frobeniusSq (A - W) = 5 ∧
      IsLeast (Set.range fun R : Matrix.specialOrthogonalGroup (Fin 2) ℝ =>
        frobeniusSq (A - R.val)) 5 := by
  intro A Q W
  let s : Fin 2 → ℝ := ![1, 2]
  have hs (i : Fin 2) : 0 ≤ s i := by fin_cases i <;> norm_num [s]
  have hk (i : Fin 2) : s 0 ≤ s i := by fin_cases i <;> norm_num [s]
  have hprod : swapTwo.val * Matrix.diagonal s = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [swapTwo, s, A, Matrix.mul_diagonal]
  have hp := positivePart_of_polar A swapTwo (Matrix.diagonal s) (real_diagonal_psd s hs) hprod
  have hQ : swapTwo.val * positivePart A = A := by rw [hp, hprod]
  have hS : positivePart A = (1 : unitary (Matrix (Fin 2) (Fin 2) ℝ)).val *
      Matrix.diagonal s * (1 : unitary (Matrix (Fin 2) (Fin 2) ℝ)).valᴴ := by
    change _ = 1 * Matrix.diagonal s * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ
    simp [hp]
  have hd : A.det = -2 := by norm_num [A, Matrix.det_fin_two]
  have hneg : A.det < 0 := by rw [hd]; norm_num
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hd]; norm_num)
  have hone : (∑ i, (s i - 1)^2) = 1 := by norm_num [Fin.sum_univ_two, s]
  obtain ⟨hle, heq⟩ := nearest_unitary_of_diagonalization A swapTwo 1 s hs hQ hS
  rw [hone] at hle heq
  have hmin := nearest_specialOrthogonal_neg_of_diagonalization A swapTwo 1 s hQ hS hneg 0 (hs 0) hk
  rw [hone, show s 0 = 1 from rfl] at hmin
  norm_num at hmin
  have hreflect : W = Q * Matrix.diagonal ![-1, 1] := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [Q, W]
  refine ⟨hp, swapTwo.property, ?_, hreflect, quarterTurn.property, ?_, hmin⟩
  · intro R
    refine ⟨hle R, (heq R).trans ?_⟩
    constructor
    · intro h
      exact (factor_eq_mul_inv A R.val hA h).trans (factor_eq_mul_inv A Q hA hQ).symm
    · intro h
      rw [h]
      exact hQ
  · norm_num [frobeniusSq, Fin.sum_univ_two, A, W, Real.norm_eq_abs, sq_abs]

private noncomputable def symmetricEigenbasis₂ : unitary (Matrix (Fin 2) (Fin 2) ℝ) := by
  let t := √(2 : ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have ht₂ : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨t⁻¹ • !![1, 1; 1, -1], Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (t⁻¹ • !![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * (t⁻¹ • !![1, 1; 1, -1]) = 1
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, star_trivial]
  fin_cases i <;> fin_cases j <;> norm_num <;> field_simp [ht.ne'] <;> nlinarith

/-- 「练习 16.4」 and its answer. The same explicit orthonormal basis gives
the three indicated diagonalizations and the positive polar product. -/
theorem exercise04 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let T : Matrix (Fin 2) (Fin 2) ℝ := (√(2 : ℝ))⁻¹ • !![1, 1; 1, -1]
    T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A * T = T * Matrix.diagonal ![3, -1] ∧
      P * T = T * Matrix.diagonal ![3, 1] ∧
      Q * T = T * Matrix.diagonal ![1, -1] ∧
      positivePart A = P ∧ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Q * P = A := by
  intro A P Q T
  have ha : A * T = T * Matrix.diagonal ![3, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_fin_two, Matrix.mul_diagonal, Matrix.smul_apply, A, T] <;> ring
  have hp : P * T = T * Matrix.diagonal ![3, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_fin_two, Matrix.mul_diagonal, Matrix.smul_apply, P, T] <;> ring
  have hq : Q * T = T * Matrix.diagonal ![1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_fin_two, Matrix.mul_diagonal, Matrix.smul_apply, Q, T]
  have hprod : Q * P = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, P, A, Matrix.mul_fin_two]
  have hpsd : P.PosSemidef := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M * Tᴴ) hp
    change P * T * Tᴴ = T * Matrix.diagonal ![3, 1] * Tᴴ at h
    have ht : T * Tᴴ = 1 := unitary_mul_adjoint symmetricEigenbasis₂
    rw [Matrix.mul_assoc P, ht, mul_one] at h
    rw [h]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    exact real_diagonal_psd _ (fun i => by fin_cases i <;> norm_num)
  exact ⟨symmetricEigenbasis₂.property, ha, hp, hq, positivePart_of_polar A swapTwo P hpsd hprod,
    swapTwo.property, hprod⟩

private def lastNegative₃ : unitary (Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨Matrix.diagonal ![1, 1, -1], Matrix.mem_unitaryGroup_iff'.mpr (by
    change (Matrix.diagonal ![1, 1, -1] : Matrix (Fin 3) (Fin 3) ℝ)ᴴ * Matrix.diagonal ![1, 1, -1] = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num)⟩

/-- 「练习 16.5」 and its answer. Identity attains the special orthogonal
minimum 49/4, with an increase of two over the unrestricted minimum. -/
theorem exercise05 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 2, -1/2]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    positivePart A = Matrix.diagonal ![4, 2, 1/2] ∧
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      frobeniusSq (A - Q) = 41/4 ∧
      IsLeast (Set.range fun R : Matrix.orthogonalGroup (Fin 3) ℝ =>
        frobeniusSq (A - R.val)) (41/4) ∧
      Q * Matrix.diagonal ![1, 1, -1] = 1 ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      frobeniusSq (A - 1) = 49/4 ∧
      IsLeast (Set.range fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        frobeniusSq (A - R.val)) (49/4) ∧
      frobeniusSq (A - 1) - frobeniusSq (A - Q) = 2 := by
  intro A Q
  let s : Fin 3 → ℝ := ![4, 2, 1/2]
  have hs (i : Fin 3) : 0 ≤ s i := by fin_cases i <;> norm_num [s]
  have hk (i : Fin 3) : s 2 ≤ s i := by
    change (1/2 : ℝ) ≤ s i
    fin_cases i <;> norm_num [s]
  have hprod : lastNegative₃.val * Matrix.diagonal s = A := by
    change Matrix.diagonal ![1, 1, -1] * Matrix.diagonal s = Matrix.diagonal ![4, 2, -1/2]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num [s]
  have hp := positivePart_of_polar A lastNegative₃ (Matrix.diagonal s) (real_diagonal_psd s hs) hprod
  have hQ : lastNegative₃.val * positivePart A = A := by rw [hp, hprod]
  have hS : positivePart A = (1 : unitary (Matrix (Fin 3) (Fin 3) ℝ)).val *
      Matrix.diagonal s * (1 : unitary (Matrix (Fin 3) (Fin 3) ℝ)).valᴴ := by
    change _ = 1 * Matrix.diagonal s * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᴴ
    simp [hp]
  have hneg : A.det < 0 := by norm_num [A, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hbase : (∑ i, (s i - 1)^2) = 41/4 := by norm_num [Fin.sum_univ_succ, s]
  obtain ⟨hle, heq⟩ := nearest_unitary_of_diagonalization A lastNegative₃ 1 s hs hQ hS
  rw [hbase] at hle heq
  have hmin := nearest_specialOrthogonal_neg_of_diagonalization A lastNegative₃ 1 s hQ hS hneg 2 (hs 2) hk
  rw [hbase, show s 2 = 1/2 from rfl] at hmin
  norm_num at hmin
  have hqo : frobeniusSq (A - Q) = 41/4 := (heq lastNegative₃).mpr hQ
  have hi : frobeniusSq (A - 1) = 49/4 := by
    have h : A - 1 = Matrix.diagonal ![3, 1, -3/2] := by
      change Matrix.diagonal ![4, 2, -1/2] - 1 = _
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1
      funext i
      fin_cases i <;> norm_num
    rw [h]
    calc
      _ = ∑ i : Fin 3, (![3, 1, -3/2] i : ℝ)^2 := diagonal_real_norm_sq (𝕜 := ℝ) _
      _ = _ := by norm_num [Fin.sum_univ_succ]
  have hself : lastNegative₃.valᴴ = Q := by
    change (Matrix.diagonal ![1, 1, -1] : Matrix (Fin 3) (Fin 3) ℝ)ᴴ = Matrix.diagonal ![1, 1, -1]
    simp
  have hreflect : Q * Matrix.diagonal ![1, 1, -1] = 1 := by
    have h := unitary_adjoint_mul lastNegative₃
    rw [hself] at h
    exact h
  refine ⟨hp, lastNegative₃.property, hqo, ⟨⟨lastNegative₃, hqo⟩, ?_⟩, hreflect,
    one_mem _, hi, hmin, ?_⟩
  · rintro _ ⟨R, rfl⟩
    exact hle R
  · rw [hi, hqo]
    norm_num

end ConcreteSquareExamples

section RectangularExample

private theorem norm_map_of_adjoint_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (E : Matrix m n 𝕜)
    (hE : Eᴴ * E = 1) (x : EuclideanSpace 𝕜 n) : ‖E.toEuclideanLin x‖ = ‖x‖ := by
  have hc := congrArg Matrix.toEuclideanLin hE
  change (Eᴴ * E).toEuclideanLin = (1 : Matrix n n 𝕜).toEuclideanLin at hc
  rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toLpLin_one] at hc
  have hcx : E.toEuclideanLin.adjoint (E.toEuclideanLin x) = x := LinearMap.congr_fun hc x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← LinearMap.adjoint_inner_right, hcx, inner_self_eq_norm_sq]

/-- 「练习 16.1」 and its answer. The rank-one estimates give the two polar
factors, and the extension is an explicit real linear isometry. -/
theorem exercise01 :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 2, 2; 0, 0]
    let w : Fin 2 → ℝ := ![1 / √2, 1 / √2]
    let v : Fin 3 → ℝ := ![1 / √5, 2 / √5, 0]
    let wPerp : Fin 2 → ℝ := ![1 / √2, -1 / √2]
    let e₃ : Fin 3 → ℝ := ![0, 0, 1]
    let E := Matrix.vecMulVec v w + Matrix.vecMulVec e₃ wPerp
    A = (√(10 : ℝ)) • Matrix.vecMulVec v w ∧
      positivePart A = (√(10 : ℝ)) • Matrix.vecMulVec w w ∧
      partialFactor A = Matrix.vecMulVec v w ∧
      (partialFactor A) *ᵥ w = v ∧ E *ᵥ wPerp = e₃ ∧
      ∃ J : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        J.toLinearMap = E.toEuclideanLin ∧
          ∀ x ∈ A.toEuclideanLin.kerᗮ, J x = (partialFactor A).toEuclideanLin x := by
  intro A w v wPerp e₃ E
  let t := √(2 : ℝ)
  let q := √(5 : ℝ)
  let r := √(10 : ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have ht₂ : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr₂ : r^2 = 10 := Real.sq_sqrt (by norm_num)
  have hqt : q * t = r := by
    dsimp [q, t, r]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  let P : Matrix (Fin 2) (Fin 2) ℝ := (r / 2) • Matrix.vecMulVec ![1, 1] ![1, 1]
  let U : Matrix (Fin 3) (Fin 2) ℝ := r⁻¹ • A
  have hPform : P = r • Matrix.vecMulVec w w := by
    ext i j
    simp only [P, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hw (i : Fin 2) : w i = t⁻¹ := by fin_cases i <;> simp [w, t]
    rw [hw, hw]
    have htinv : t⁻¹ * t⁻¹ = (2 : ℝ)⁻¹ := by rw [← pow_two, inv_pow, ht₂]
    rw [htinv]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring
  have hUform : Matrix.vecMulVec v w = U := by
    ext i j
    simp only [Matrix.vecMulVec_apply, U, Matrix.smul_apply, smul_eq_mul, ← hqt]
    have hw (i : Fin 2) : w i = t⁻¹ := by fin_cases i <;> simp [w, t]
    have hv (i : Fin 3) : v i = ![(1 : ℝ), 2, 0] i * q⁻¹ := by
      fin_cases i <;> simp [v, q, div_eq_mul_inv]
    rw [hw, hv, _root_.mul_inv_rev]
    fin_cases i <;> fin_cases j <;> norm_num [A] <;> ring
  have hpsd : P.PosSemidef := by
    have h : (Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)
    exact h.smul (by positivity : 0 ≤ r/2)
  have hp : positivePart A = P := by
    apply positivePart_eq_of_posSemidef A P hpsd
    ext i j
    simp only [P, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, star_trivial]
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;>
      nlinarith
  have hup : U * P = A := by
    ext i j
    simp only [U, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> norm_num [A] <;> field_simp [hr.ne'] <;> ring
  have huz (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ A.toEuclideanLin.ker) :
      U.toEuclideanLin x = 0 := by
    change A.toEuclideanLin x = 0 at hx
    change (r⁻¹ • A).toEuclideanLin x = 0
    rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hu : partialFactor A = U := (exists_unique_partialFactor A).unique
    ⟨partialFactor_mul_positivePart A, partialFactor_on_kernel A⟩
    ⟨by rw [hp, hup], huz⟩
  have hEform : E = !![r⁻¹, r⁻¹; 2 * r⁻¹, 2 * r⁻¹; t⁻¹, -t⁻¹] := by
    ext i j
    change (Matrix.vecMulVec v w + Matrix.vecMulVec e₃ wPerp) i j = _
    rw [hUform]
    simp only [U, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> norm_num [A, e₃, wPerp, t] <;> ring
  have hgram : Eᴴ * E = 1 := by
    have hrInv : (r⁻¹)^2 = (1/10 : ℝ) := by rw [inv_pow, hr₂]; norm_num
    have htInv : (t⁻¹)^2 = (1/2 : ℝ) := by rw [inv_pow, ht₂]; norm_num
    rw [hEform]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.conjTranspose_apply, star_trivial]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> nlinarith
  have hEP : E * positivePart A = A := by
    rw [hp, hEform]
    ext i j
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> norm_num [A] <;> field_simp [hr.ne', ht.ne'] <;> ring
  have hw (i : Fin 2) : w i = t⁻¹ := by fin_cases i <;> simp [w, t]
  have hp0 : wPerp 0 = t⁻¹ := by simp [wPerp, t]
  have hp1 : wPerp 1 = -t⁻¹ := by simp [wPerp, t, neg_div]
  have htInv : (t⁻¹)^2 = (1/2 : ℝ) := by rw [inv_pow, ht₂]; norm_num
  have hww : w ⬝ᵥ w = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, hw]
    nlinarith
  have hwp : w ⬝ᵥ wPerp = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, hw, hp0, hp1]
    ring
  have hpp : wPerp ⬝ᵥ wPerp = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, hp0, hp1]
    nlinarith
  have huW : (partialFactor A) *ᵥ w = v := by
    rw [hu.trans hUform.symm, Matrix.vecMulVec_mulVec, hww, MulOpposite.op_one, one_smul]
  have heW : E *ᵥ wPerp = e₃ := by
    change (Matrix.vecMulVec v w + Matrix.vecMulVec e₃ wPerp) *ᵥ wPerp = e₃
    rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
      hwp, hpp, MulOpposite.op_zero, MulOpposite.op_one, zero_smul, one_smul, zero_add]
  refine ⟨?_, hp.trans hPform, hu.trans hUform.symm, huW, heW, ?_⟩
  · rw [hUform]
    change A = r • (r⁻¹ • A)
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · exact ⟨⟨E.toEuclideanLin, norm_map_of_adjoint_mul_self E hgram⟩, rfl,
      (mul_positivePart_eq_iff_agrees A E).mp hEP⟩

end RectangularExample

section SingularExamples

private theorem rankOneComplement_iff {𝕜 : Type*} [RCLike 𝕜]
    (W : unitary (Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜)) :
    let A := Matrix.diagonal (Sum.elim (fun _ : Fin 1 => (3 : 𝕜)) (fun _ : Fin 2 => 0))
    W.val * A = A ↔
      ∃ Z : unitary (Matrix (Fin 2) (Fin 2) 𝕜), W.val = Matrix.fromBlocks 1 0 0 Z.val := by
  intro A
  have hd : A = Matrix.diagonal (Sum.elim (fun _ : Fin 1 => (3 : 𝕜)) (fun _ : Fin 2 => 0)) := rfl
  have h3 i : A i (Sum.inl 0) = (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜) i (Sum.inl 0) * 3 := by
    by_cases hi : i = Sum.inl 0
    · subst i
      simp [A]
    · simp [A, Matrix.diagonal_apply_ne _ hi, Matrix.one_apply_ne hi]
  constructor
  · intro hW
    have hc i : W.val i (Sum.inl 0) = (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜) i (Sum.inl 0) := by
      have h := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜 => M i (Sum.inl 0)) hW
      change (W.val * A) i (.inl 0) = A i (.inl 0) at h
      rw [hd, Matrix.mul_diagonal] at h
      exact mul_right_cancel₀ (by norm_num : (3 : 𝕜) ≠ 0) (h.trans (h3 i))
    have h11 : W.val.toBlocks₁₁ = 1 := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.one_apply] using hc (Sum.inl i)
    have h21 : W.val.toBlocks₂₁ = 0 := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.one_apply] using hc (Sum.inr i)
    have hblock : W.val = Matrix.fromBlocks 1 W.val.toBlocks₁₂ 0 W.val.toBlocks₂₂ := by
      calc
        _ = _ := (Matrix.fromBlocks_toBlocks W.val).symm
        _ = _ := by rw [h11, h21]
    have hg : (Matrix.fromBlocks 1 W.val.toBlocks₁₂ 0 W.val.toBlocks₂₂)ᴴ *
        Matrix.fromBlocks 1 W.val.toBlocks₁₂ 0 W.val.toBlocks₂₂ =
          Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 1 := by
      rw [← hblock, Matrix.fromBlocks_one, unitary_adjoint_mul]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hg
    have h12 : W.val.toBlocks₁₂ = 0 := by simpa using hg.2.1
    have h22 : W.val.toBlocks₂₂ᴴ * W.val.toBlocks₂₂ = 1 := by simpa [h12] using hg.2.2
    exact ⟨⟨W.val.toBlocks₂₂, Matrix.mem_unitaryGroup_iff'.mpr h22⟩, by
      simpa only [h12] using hblock⟩
  · rintro ⟨Z, hZ⟩
    ext i j
    rw [hd, Matrix.mul_diagonal, hZ]
    rcases j with j | j
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change _ = A i (Sum.inl 0)
      rw [h3]
      cases i <;> simp [Matrix.one_apply]
    · cases i <;> simp [Matrix.diagonal, Matrix.of_apply]

/-- 「练习 16.3」 and its answer over the complex or real field.
The first coordinate is indexed by Fin 1, and the free block by Fin 2. -/
theorem exercise03 {𝕜 : Type*} [RCLike 𝕜] :
    let s : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim (fun _ => 3) (fun _ => 0)
    let A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜 := Matrix.diagonal (fun i => (s i : 𝕜))
    let U : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜 :=
      Matrix.diagonal (Sum.elim (fun _ : Fin 1 => 1) (fun _ : Fin 2 => 0))
    positivePart A = A ∧ partialFactor A = U ∧
      IsLeast (Set.range fun W : unitary (Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜) =>
        frobeniusSq (A - W.val)) 6 ∧
      (∀ W : unitary (Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜), frobeniusSq (A - W.val) = 6 ↔
        ∃ Z : unitary (Matrix (Fin 2) (Fin 2) 𝕜), W.val = Matrix.fromBlocks 1 0 0 Z.val) := by
  intro s A U
  have hs (i : Fin 1 ⊕ Fin 2) : 0 ≤ s i := by cases i <;> norm_num [s]
  have hpsd : A.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr
    (fun i => RCLike.ofReal_nonneg.mpr (hs i))
  have hp : positivePart A = A := positivePart_of_polar A 1 A hpsd (one_mul A)
  have h21 : U * A = A := by
    change Matrix.diagonal (Sum.elim (fun _ : Fin 1 => (1 : 𝕜)) (fun _ : Fin 2 => 0)) *
      Matrix.diagonal (fun i => (s i : 𝕜)) = A
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases i <;> simp [s]
  have hU : U = (3 : 𝕜)⁻¹ • A := by
    ext i j
    by_cases hij : i = j
    · subst j
      cases i <;> norm_num [U, A, s, Matrix.smul_apply, smul_eq_mul, RCLike.ofReal_ofNat]
    · simp [U, A, Matrix.diagonal_apply_ne _ hij]
  have huz (x : EuclideanSpace 𝕜 (Fin 1 ⊕ Fin 2)) (hx : x ∈ A.toEuclideanLin.ker) :
      U.toEuclideanLin x = 0 := by
    change A.toEuclideanLin x = 0 at hx
    rw [hU, map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hu := (exists_unique_partialFactor A).unique ⟨partialFactor_mul_positivePart A,
    partialFactor_on_kernel A⟩ ⟨by rw [hp, h21], huz⟩
  obtain ⟨hle, heq⟩ := nearest_unitary_of_diagonalization A 1 1 s hs
    (by simp [hp]) (by simpa [hp] using (show A = Matrix.diagonal (fun i => (s i : 𝕜)) from rfl))
  have hbase : (∑ i, (s i - 1)^2) = 6 := by
    rw [Fintype.sum_sum_type]
    norm_num [s, Fin.sum_univ_two]
  rw [hbase] at hle heq
  refine ⟨hp, hu, ⟨⟨1, (heq 1).mpr (by simp [hp])⟩, ?_⟩, ?_⟩
  · rintro _ ⟨W, rfl⟩
    exact hle W
  · intro W
    have hAd : A = Matrix.diagonal (Sum.elim (fun _ : Fin 1 => (3 : 𝕜)) (fun _ : Fin 2 => 0)) := by
      unfold A
      congr 1
      funext i
      cases i <;> simp [s, RCLike.ofReal_ofNat]
    rw [heq, hp, hAd]
    exact rankOneComplement_iff W

/-- For the real special orthogonal version of 「练习 16.3」 the free
two-coordinate block is any planar rotation. -/
theorem exercise03Real :
    let A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ : Fin 1 => 3) (fun _ : Fin 2 => 0))
    IsLeast (Set.range fun W : Matrix.specialOrthogonalGroup (Fin 1 ⊕ Fin 2) ℝ =>
      frobeniusSq (A - W.val)) 6 ∧
      (∀ W : Matrix.specialOrthogonalGroup (Fin 1 ⊕ Fin 2) ℝ, frobeniusSq (A - W.val) = 6 ↔
        ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ W.val = Matrix.fromBlocks 1 0 0 !![c, s; -s, c]) := by
  intro A
  obtain ⟨-, -, hleast, heq⟩ := exercise03 (𝕜 := ℝ)
  have heq' (W : Matrix.specialOrthogonalGroup (Fin 1 ⊕ Fin 2) ℝ) :
      frobeniusSq (A - W.val) = 6 ↔
        ∃ Z : Matrix.specialOrthogonalGroup (Fin 2) ℝ, W.val = Matrix.fromBlocks 1 0 0 Z.val := by
    have hbase := heq (orientationForget W)
    change frobeniusSq (A - W.val) = 6 ↔ _ at hbase
    rw [hbase]
    constructor
    · rintro ⟨Z, hZ⟩
      have hd : (orientationForget W).val.det = 1 := det_eq_one_of_specialOrthogonal W
      rw [hZ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hd
      exact ⟨orientationRestrict Z hd, hZ⟩
    · rintro ⟨Z, hZ⟩
      exact ⟨orientationForget Z, hZ⟩
  refine ⟨⟨⟨1, (heq' 1).mpr ⟨1, Matrix.fromBlocks_one.symm⟩⟩, ?_⟩, ?_⟩
  · rintro _ ⟨W, rfl⟩
    exact hleast.2 ⟨orientationForget W, rfl⟩
  · intro W
    rw [heq']
    constructor
    · rintro ⟨Z, hZ⟩
      obtain ⟨hd, hc, hor⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp Z.property
      refine ⟨Z.val 0 0, Z.val 0 1, hor, ?_⟩
      have hz : Z.val = !![Z.val 0 0, Z.val 0 1; -Z.val 0 1, Z.val 0 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num <;> linarith
      exact hZ.trans (congrArg (Matrix.fromBlocks 1 0 0) hz)
    · rintro ⟨c, s, hs, hW⟩
      refine ⟨⟨!![c, s; -s, c], Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mpr ?_⟩, hW⟩
      simp [hs]

end SingularExamples

end MathLibrary.LinearAlgebra.PolarDecomposition
