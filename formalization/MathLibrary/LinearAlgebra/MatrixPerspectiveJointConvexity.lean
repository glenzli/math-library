import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance perspectiveRealNormedSpace (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : NormedSpace ℝ (Matrix m n ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix m n ℂ)

local instance perspectiveCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

private theorem perspective_realCast_smul {m n : Type*} (t : ℝ) (M : Matrix m n ℂ) :
    (t : ℂ) • M = t • M := by
  ext i j
  simp [Matrix.smul_apply, Algebra.smul_def]

private def perspectiveBlocks {n : Type*} [Fintype n] [DecidableEq n] :
    (Matrix n n ℂ × Matrix n n ℂ) →⋆ₐ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun P := Matrix.fromBlocks P.1 0 0 P.2
  map_zero' := Matrix.fromBlocks_zero
  map_one' := Matrix.fromBlocks_one
  map_add' P Q := by
    change Matrix.fromBlocks (P.1 + Q.1) (0 : Matrix n n ℂ) 0 (P.2 + Q.2) = _
    rw [Matrix.fromBlocks_add, add_zero]
  map_mul' P Q := by
    change Matrix.fromBlocks (P.1 * Q.1) (0 : Matrix n n ℂ) 0 (P.2 * Q.2) = _
    simp [Matrix.fromBlocks_multiply]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change Matrix.fromBlocks (r • (1 : Matrix n n ℂ)) 0 0 (r • (1 : Matrix n n ℂ)) = _
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Algebra.smul_def]
  map_star' P := by
    change Matrix.fromBlocks (star P.1) 0 0 (star P.2) = star (Matrix.fromBlocks P.1 0 0 P.2)
    simp only [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

private theorem perspectiveBlocks_continuous {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (@perspectiveBlocks n _ _) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  rcases i with i | i <;> rcases j with j | j
  · change Continuous fun P : Matrix n n ℂ × Matrix n n ℂ => P.1 i j
    fun_prop
  · change Continuous fun _ : Matrix n n ℂ × Matrix n n ℂ => (0 : ℂ)
    exact continuous_const
  · change Continuous fun _ : Matrix n n ℂ × Matrix n n ℂ => (0 : ℂ)
    exact continuous_const
  · change Continuous fun P : Matrix n n ℂ × Matrix n n ℂ => P.2 i j
    fun_prop

private theorem perspective_finite_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ} (hT : T.IsHermitian) : (spectrum ℝ T).Finite := by
  rw [hT.spectrum_real_eq_range_eigenvalues]
  exact Set.finite_range _

private theorem cfc_perspectiveBlocks {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) {C₁ C₂ : Matrix n n ℂ} (h₁ : C₁.IsHermitian) (h₂ : C₂.IsHermitian) :
    cfc f (Matrix.fromBlocks C₁ 0 0 C₂) = Matrix.fromBlocks (cfc f C₁) 0 0 (cfc f C₂) := by
  let φ := @perspectiveBlocks n _ _
  letI : ContinuousFunctionalCalculus ℂ (Matrix n n ℂ × Matrix n n ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ (Matrix n n ℂ × Matrix n n ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have hPair : IsSelfAdjoint (C₁, C₂) := Prod.ext h₁.isSelfAdjoint h₂.isSelfAdjoint
  have hf : ContinuousOn f (spectrum ℝ C₁ ∪ spectrum ℝ C₂) :=
    ((perspective_finite_spectrum h₁).union (perspective_finite_spectrum h₂)).continuousOn f
  have hMap := φ.map_cfc f (C₁, C₂) (by rwa [Prod.spectrum_eq]) perspectiveBlocks_continuous
    hPair (hPair.map φ)
  change cfc f (φ (C₁, C₂)) = φ (cfc f C₁, cfc f C₂)
  rw [← hMap, cfc_map_prod (S := ℝ) f C₁ C₂ hf hPair h₁.isSelfAdjoint h₂.isSelfAdjoint]

private theorem spectrum_perspectiveBlocks {n : Type*} [Fintype n] [DecidableEq n]
    (C₁ C₂ : Matrix n n ℂ) :
    spectrum ℝ (Matrix.fromBlocks C₁ 0 0 C₂) ⊆ spectrum ℝ C₁ ∪ spectrum ℝ C₂ := by
  simpa only [Prod.spectrum_eq] using
    AlgHom.spectrum_apply_subset (@perspectiveBlocks n _ _) (C₁, C₂)

private theorem perspective_compression_mono {m n : Type*} [Fintype m] [Fintype n]
    (V : Matrix m n ℂ) {A B : Matrix m m ℂ} (h : A ≤ B) : Vᴴ * A * V ≤ Vᴴ * B * V := by
  apply Matrix.le_iff.mpr
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same V

private theorem compressed_scalar_matrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (x : ℝ) :
    Vᴴ * algebraMap ℝ (Matrix m m ℂ) x * V = algebraMap ℝ (Matrix n n ℂ) x := by
  calc
    _ = Vᴴ * ((x : ℂ) • (1 : Matrix m m ℂ)) * V := by
      rw [perspective_realCast_smul, Algebra.algebraMap_eq_smul_one]
    _ = (x : ℂ) • (1 : Matrix n n ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
    _ = _ := by rw [perspective_realCast_smul, Algebra.algebraMap_eq_smul_one]

private theorem perspective_compressed_spectrum {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {I : Set ℝ} (hI : Convex ℝ I) {T : Matrix m m ℂ}
    (hT : T.IsHermitian) (hn : (spectrum ℝ T).Nonempty) (hTI : spectrum ℝ T ⊆ I)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) : spectrum ℝ (Vᴴ * T * V) ⊆ I := by
  have hCompact := (perspective_finite_spectrum hT).isCompact
  obtain ⟨a, ha⟩ := hCompact.exists_isLeast hn
  obtain ⟨b, hb⟩ := hCompact.exists_isGreatest hn
  have hA : algebraMap ℝ (Matrix m m ℂ) a ≤ T :=
    (algebraMap_le_iff_le_spectrum hT.isSelfAdjoint).2 ha.2
  have hB : T ≤ algebraMap ℝ (Matrix m m ℂ) b :=
    (le_algebraMap_iff_spectrum_le hT.isSelfAdjoint).2 hb.2
  have hLo := perspective_compression_mono V hA
  have hHi := perspective_compression_mono V hB
  rw [compressed_scalar_matrix hV] at hLo hHi
  have hComp := (Matrix.isHermitian_conjTranspose_mul_mul V hT).isSelfAdjoint
  intro y hy
  exact hI.ordConnected.out (hTI ha.1) (hTI hb.1)
    ⟨(algebraMap_le_iff_le_spectrum hComp).mp hLo y hy,
      (le_algebraMap_iff_spectrum_le hComp).mp hHi y hy⟩
/-- A positive scale is removed on both sides by the actual inverse of its positive square root. -/
noncomputable def matrixPerspectiveNormalized {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

/-- The matrix perspective obtained by evaluating real CFC in the normalized coordinates. -/
noncomputable def matrixPerspectiveCfc {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt B * cfc f (matrixPerspectiveNormalized A B) * CFC.sqrt B

private noncomputable def perspectiveFrame {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (B₁ B : Matrix n n ℂ) : Matrix n n ℂ :=
  ((Real.sqrt t : ℝ) : ℂ) • (CFC.sqrt B₁ * (CFC.sqrt B)⁻¹)

private theorem perspective_positive_mixture {n : Type*} [Fintype n] [DecidableEq n]
    {B₁ B₂ : Matrix n n ℂ} (h₁ : B₁.PosDef) (h₂ : B₂.PosDef)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : (t • B₁ + (1 - t) • B₂).PosDef := by
  let u : ℂ := t
  let v : ℂ := (1 - t : ℝ)
  have h : (u • B₁ + v • B₂).PosDef := by
    rcases eq_or_lt_of_le ht₀ with hZero | hPos
    · have hu : u = 0 := by simp [u, ← hZero]
      have hv : v = 1 := by simp [v, ← hZero]
      rwa [hu, hv, zero_smul, one_smul, zero_add]
    · exact (h₁.smul (Complex.zero_lt_real.mpr hPos)).add_posSemidef
        (h₂.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht₁)))
  simpa only [u, v, perspective_realCast_smul] using h

private theorem perspective_normalized_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.PosDef) :
    (matrixPerspectiveNormalized A B).IsHermitian := by
  have hIn : ((CFC.sqrt B)⁻¹).IsHermitian := hB.isStrictlyPositive.sqrt.posDef.inv.isHermitian
  simpa only [matrixPerspectiveNormalized, hIn.eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt B)⁻¹ hA

private theorem perspective_denormalize {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : IsUnit R) (X : Matrix n n ℂ) :
    R * (R⁻¹ * X * R⁻¹) * R = X := by
  have h := (Matrix.isUnit_iff_isUnit_det R).mp hR
  calc
    _ = (R * R⁻¹) * X * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ h, Matrix.nonsing_inv_mul _ h, Matrix.one_mul, Matrix.mul_one]

private theorem perspective_frame_congruence {n : Type*} [Fintype n] [DecidableEq n]
    {B₁ B : Matrix n n ℂ} (h₁ : B₁.PosDef) (hB : B.PosDef) (M : Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    (perspectiveFrame t B₁ B)ᴴ * M * perspectiveFrame t B₁ B =
      (CFC.sqrt B)⁻¹ * (t • (CFC.sqrt B₁ * M * CFC.sqrt B₁)) * (CFC.sqrt B)⁻¹ := by
  let a : ℂ := Real.sqrt t
  have hStar : star a = a := Complex.conj_ofReal _
  have hWeight : a * a = (t : ℂ) := by rw [show a = (Real.sqrt t : ℝ) from rfl,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  have hRoot₁ : (CFC.sqrt B₁).PosDef := h₁.isStrictlyPositive.sqrt.posDef
  have hRoot : (CFC.sqrt B).PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hSelf : (CFC.sqrt B₁)ᴴ = CFC.sqrt B₁ := hRoot₁.isHermitian.eq
  have hInverseSelf : ((CFC.sqrt B)⁻¹)ᴴ = (CFC.sqrt B)⁻¹ := hRoot.inv.isHermitian.eq
  change (a • (CFC.sqrt B₁ * (CFC.sqrt B)⁻¹))ᴴ * M * (a • (CFC.sqrt B₁ * (CFC.sqrt B)⁻¹)) = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hStar, hInverseSelf, hSelf,
    ← perspective_realCast_smul t]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hWeight, Matrix.mul_assoc]

private theorem perspective_rows_compress_blocks {n : Type*} [Fintype n]
    (V₁ V₂ M₁ M₂ : Matrix n n ℂ) :
    (Matrix.fromRows V₁ V₂)ᴴ * Matrix.fromBlocks M₁ 0 0 M₂ * Matrix.fromRows V₁ V₂ =
      V₁ᴴ * M₁ * V₁ + V₂ᴴ * M₂ * V₂ := by
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]

private theorem perspective_frames_compression {n : Type*} [Fintype n] [DecidableEq n]
    {B₁ B₂ B : Matrix n n ℂ} (h₁ : B₁.PosDef) (h₂ : B₂.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (M₁ M₂ : Matrix n n ℂ) :
    let V := Matrix.fromRows (perspectiveFrame t B₁ B) (perspectiveFrame (1 - t) B₂ B)
    Vᴴ * Matrix.fromBlocks M₁ 0 0 M₂ * V =
      (CFC.sqrt B)⁻¹ * (t • (CFC.sqrt B₁ * M₁ * CFC.sqrt B₁) +
        (1 - t) • (CFC.sqrt B₂ * M₂ * CFC.sqrt B₂)) * (CFC.sqrt B)⁻¹ := by
  dsimp only
  rw [perspective_rows_compress_blocks, perspective_frame_congruence h₁ hB _ ht₀,
    perspective_frame_congruence h₂ hB _ (sub_nonneg.mpr ht₁), Matrix.mul_add, Matrix.add_mul]
/-- The compression Jensen premise for an arbitrary Hermitian matrix and an actual rectangular
isometry, over a fixed real spectral domain. -/
def MatrixCompressionConvexOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (T : Matrix m m ℂ) (V : Matrix m n ℂ),
    T.IsHermitian → spectrum ℝ T ⊆ I → Vᴴ * V = 1 →
    cfc f (Vᴴ * T * V) ≤ Vᴴ * cfc f T * V

/-- The reverse compression Jensen premise, with the same Hermitian and isometry domains. -/
def MatrixCompressionConcaveOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (T : Matrix m m ℂ) (V : Matrix m n ℂ),
    T.IsHermitian → spectrum ℝ T ⊆ I → Vᴴ * V = 1 →
    Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V)

/-- The actual Hermitian matrix perspective has a convex spectral domain. Compression Jensen
for the scalar functional calculus gives joint convexity, and reverse Jensen gives joint concavity.
Math Workspace anchor: h-3babb4a6641c4d05 -/
theorem matrix_perspective_joint_convexity {n : Type} [Fintype n] [DecidableEq n]
    {I : Set ℝ} (hI : Convex ℝ I) (f : ℝ → ℝ)
    {A₁ A₂ B₁ B₂ : Matrix n n ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    (hI₁ : spectrum ℝ (matrixPerspectiveNormalized A₁ B₁) ⊆ I)
    (hI₂ : spectrum ℝ (matrixPerspectiveNormalized A₂ B₂) ⊆ I)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let A := t • A₁ + (1 - t) • A₂
    let B := t • B₁ + (1 - t) • B₂
    let L := matrixPerspectiveCfc f A B
    let U := t • matrixPerspectiveCfc f A₁ B₁ + (1 - t) • matrixPerspectiveCfc f A₂ B₂
    A.IsHermitian ∧ B.PosDef ∧ spectrum ℝ (matrixPerspectiveNormalized A B) ⊆ I ∧
      (MatrixCompressionConvexOn f I → L ≤ U) ∧
      (MatrixCompressionConcaveOn f I → U ≤ L) := by
  intro A B L U
  have hA : A.IsHermitian := by
    change (t • A₁ + (1 - t) • A₂)ᴴ = t • A₁ + (1 - t) • A₂
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hA₁.eq, hA₂.eq]
  have hB : B.PosDef := perspective_positive_mixture hB₁ hB₂ ht₀ ht₁
  let R := CFC.sqrt B
  let C₁ := matrixPerspectiveNormalized A₁ B₁
  let C₂ := matrixPerspectiveNormalized A₂ B₂
  let V := Matrix.fromRows (perspectiveFrame t B₁ B) (perspectiveFrame (1 - t) B₂ B)
  let D := Matrix.fromBlocks C₁ 0 0 C₂
  have hR : R.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hR₁ : (CFC.sqrt B₁).PosDef := hB₁.isStrictlyPositive.sqrt.posDef
  have hR₂ : (CFC.sqrt B₂).PosDef := hB₂.isStrictlyPositive.sqrt.posDef
  have hC₁ : C₁.IsHermitian := perspective_normalized_hermitian hA₁ hB₁
  have hC₂ : C₂.IsHermitian := perspective_normalized_hermitian hA₂ hB₂
  have hD : D.IsHermitian := by
    change (Matrix.fromBlocks C₁ 0 0 C₂)ᴴ = Matrix.fromBlocks C₁ 0 0 C₂
    simp only [Matrix.fromBlocks_conjTranspose, hC₁.eq, hC₂.eq, Matrix.conjTranspose_zero]
  have hDSpectrum : spectrum ℝ D ⊆ I :=
    (spectrum_perspectiveBlocks C₁ C₂).trans (Set.union_subset hI₁ hI₂)
  have hSq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSq₁ : CFC.sqrt B₁ * CFC.sqrt B₁ = B₁ :=
    CFC.sqrt_mul_sqrt_self B₁ hB₁.posSemidef.nonneg
  have hSq₂ : CFC.sqrt B₂ * CFC.sqrt B₂ = B₂ :=
    CFC.sqrt_mul_sqrt_self B₂ hB₂.posSemidef.nonneg
  have hRUnit := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hGram : Vᴴ * V = R⁻¹ * B * R⁻¹ := by
    simpa only [V, R, B, Matrix.fromBlocks_one, Matrix.mul_one, hSq₁, hSq₂] using
      perspective_frames_compression hB₁ hB₂ hB ht₀ ht₁ (1 : Matrix n n ℂ) 1
  have hV : Vᴴ * V = 1 := by
    calc
      _ = R⁻¹ * B * R⁻¹ := hGram
      _ = (R⁻¹ * R) * (R * R⁻¹) := by rw [← hSq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul R hRUnit, Matrix.mul_nonsing_inv R hRUnit, Matrix.mul_one]
  have hUndo₁ : CFC.sqrt B₁ * C₁ * CFC.sqrt B₁ = A₁ := perspective_denormalize hR₁.isUnit A₁
  have hUndo₂ : CFC.sqrt B₂ * C₂ * CFC.sqrt B₂ = A₂ := perspective_denormalize hR₂.isUnit A₂
  have hNormalized : Vᴴ * D * V = matrixPerspectiveNormalized A B := by
    simpa only [V, D, A, matrixPerspectiveNormalized, hUndo₁, hUndo₂] using
      perspective_frames_compression hB₁ hB₂ hB ht₀ ht₁ C₁ C₂
  have hDomain : spectrum ℝ (matrixPerspectiveNormalized A B) ⊆ I := by
    rw [← hNormalized]
    intro x hx
    have hxRange := hx
    rw [(Matrix.isHermitian_conjTranspose_mul_mul V hD).spectrum_real_eq_range_eigenvalues] at hxRange
    obtain ⟨j, _⟩ := hxRange
    have hNonempty : (spectrum ℝ D).Nonempty := ⟨_, hD.eigenvalues_mem_spectrum_real (Sum.inl j)⟩
    exact perspective_compressed_spectrum hI hD hNonempty hDSpectrum hV hx
  have hDCfc : cfc f D = Matrix.fromBlocks (cfc f C₁) 0 0 (cfc f C₂) := cfc_perspectiveBlocks f hC₁ hC₂
  have hWeighted : Vᴴ * cfc f D * V = R⁻¹ * U * R⁻¹ := by
    rw [hDCfc]
    exact perspective_frames_compression hB₁ hB₂ hB ht₀ ht₁ (cfc f C₁) (cfc f C₂)
  have hLeft : R * cfc f (matrixPerspectiveNormalized A B) * R = L := rfl
  refine ⟨hA, hB, hDomain, ?_, ?_⟩
  · intro hJ
    have h := perspective_compression_mono R (hJ D V hD hDSpectrum hV)
    rwa [hR.isHermitian.eq, hNormalized, hWeighted, hLeft, perspective_denormalize hR.isUnit] at h
  · intro hJ
    have h := perspective_compression_mono R (hJ D V hD hDSpectrum hV)
    rwa [hR.isHermitian.eq, hNormalized, hWeighted, hLeft, perspective_denormalize hR.isUnit] at h

end

end MathLibrary.LinearAlgebra
