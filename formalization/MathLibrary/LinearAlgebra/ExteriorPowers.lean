import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exterior powers, minors, and volume

The wedge basis of pinned Mathlib gives compound matrices and their relation to
linear composition and Gram determinants.
-/

namespace MathLibrary.LinearAlgebra.ExteriorPowers

open Module Matrix Set
open scoped BigOperators Matrix InnerProductSpace

variable {R : Type*} [CommRing R]
variable {ι κ τ : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]

/-- The compound matrix reads each minor using increasing row and column indices. -/
noncomputable def compoundMatrix (k : ℕ) (A : Matrix ι κ R) :
    Matrix (Set.powersetCard ι k) (Set.powersetCard κ k) R :=
  fun J I ↦ (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J)
    (Set.powersetCard.ofFinEmbEquiv.symm I)).det

theorem compoundMatrix_conjTranspose [StarRing R] (k : ℕ) (A : Matrix ι κ R) :
    compoundMatrix k Aᴴ = (compoundMatrix k A)ᴴ := by
  ext J I
  change ((A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm I)
      (Set.powersetCard.ofFinEmbEquiv.symm J))ᴴ).det = _
  rw [Matrix.det_conjTranspose]
  rfl

theorem compoundMatrix_diagonal (k : ℕ) (d : ι → R) :
    compoundMatrix k (Matrix.diagonal d) =
      Matrix.diagonal (fun J ↦ ∏ i : Fin k, d (Set.powersetCard.ofFinEmbEquiv.symm J i)) := by
  ext J I
  by_cases hJI : J = I
  · subst I
    rw [Matrix.diagonal_apply_eq, compoundMatrix, Matrix.submatrix_diagonal _ _
      (Set.powersetCard.ofFinEmbEquiv.symm J).injective, Matrix.det_diagonal]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hJI, compoundMatrix]
    obtain ⟨i, hiI, hiJ⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp (Ne.symm hJI)
    obtain ⟨j, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i).mpr hiI
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro r
    apply Matrix.diagonal_apply_ne
    intro h
    apply hiJ
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨r, h⟩

section LinearMaps

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

private theorem exteriorPower_repr_minor (k : ℕ) (b : Basis ι R M)
    (v : Fin k → M) (J : Set.powersetCard ι k) :
    (b.exteriorPower k).repr (exteriorPower.ιMulti R k v) J =
      (Matrix.of (fun i j ↦ b.repr (v j) (Set.powersetCard.ofFinEmbEquiv.symm J i))).det := by
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  rfl

/-- The actual induced exterior map has the minors of the original map as its matrix. -/
theorem toMatrix_exteriorPower_map [Fintype ι] [Fintype κ] (k : ℕ)
    (b : Basis ι R M) (c : Basis κ R N) (T : M →ₗ[R] N) :
    LinearMap.toMatrix (b.exteriorPower k) (c.exteriorPower k) (exteriorPower.map k T) =
      compoundMatrix k (LinearMap.toMatrix b c T) := by
  ext J I
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family]
  change (c.exteriorPower k).repr (exteriorPower.ιMulti R k
      ((T ∘ b) ∘ Set.powersetCard.ofFinEmbEquiv.symm I)) J = _
  rw [exteriorPower_repr_minor]
  congr 1
  ext i j
  exact (LinearMap.toMatrix_apply b c T _ _).symm

end LinearMaps

/-- Cauchy–Binet in matrix form. Composition multiplies the two actual compound matrices. -/
theorem compoundMatrix_mul [Fintype ι] [Fintype κ] [Fintype τ]
    (k : ℕ) (A : Matrix ι κ R) (B : Matrix κ τ R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  let b := Pi.basisFun R τ
  let c := Pi.basisFun R κ
  let d := Pi.basisFun R ι
  let a := A.toLin'
  let f := B.toLin'
  have hA : LinearMap.toMatrix c d a = A := by
    exact LinearMap.toMatrix'_toLin' _
  have hB : LinearMap.toMatrix b c f = B := by
    exact LinearMap.toMatrix'_toLin' _
  calc
    compoundMatrix k (A * B) =
        LinearMap.toMatrix (b.exteriorPower k) (d.exteriorPower k) (exteriorPower.map k (a.comp f)) := by
      rw [toMatrix_exteriorPower_map, LinearMap.toMatrix_comp b c d, hA, hB]
    _ = compoundMatrix k A * compoundMatrix k B := by
      rw [exteriorPower.map_comp, LinearMap.toMatrix_comp _ (c.exteriorPower k) _,
        toMatrix_exteriorPower_map, toMatrix_exteriorPower_map, hA, hB]

/-- Cauchy–Binet for any specified pair of increasing row and column sets. -/
theorem cauchy_binet_submatrix [Fintype κ] (k : ℕ) (A : Matrix ι κ R) (B : Matrix κ τ R)
    (J : Set.powersetCard ι k) (I : Set.powersetCard τ k) :
    ((A * B).submatrix (Set.powersetCard.ofFinEmbEquiv.symm J)
      (Set.powersetCard.ofFinEmbEquiv.symm I)).det =
      ∑ K : Set.powersetCard κ k,
        (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J) (Set.powersetCard.ofFinEmbEquiv.symm K)).det *
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm K) (Set.powersetCard.ofFinEmbEquiv.symm I)).det := by
  classical
  let a : Matrix (Fin k) κ R := A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J) id
  let b : Matrix κ (Fin k) R := B.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm I)
  let full : Set.powersetCard (Fin k) k :=
    Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin k)).toOrderEmbedding
  have hfull : ⇑(Set.powersetCard.ofFinEmbEquiv.symm full) = id := by simp [full]
  have h := congrFun (congrFun (compoundMatrix_mul k a b) full) full
  simp only [compoundMatrix, Matrix.mul_apply, hfull] at h
  exact h

section Rank

variable {K M N : Type*} [Field K] [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]

/-- Taking an exterior power sends rank r to `Nat.choose r k`, including degree zero. -/
theorem exteriorPower_map_finrank_range [FiniteDimensional K M] (k : ℕ) (T : M →ₗ[K] N) :
    finrank K (exteriorPower.map k T).range = Nat.choose (finrank K T.range) k := by
  let a := exteriorPower.map k T.rangeRestrict
  let b := exteriorPower.map k T.range.subtype
  have ha : Function.Surjective a :=
    exteriorPower.map_surjective (n := k) T.surjective_rangeRestrict
  have hb : Function.Injective b :=
    exteriorPower.map_injective_field (n := k) T.range.subtype_injective
  have hc : exteriorPower.map k T = b.comp a :=
    exteriorPower.map_comp (n := k) T.rangeRestrict T.range.subtype
  rw [hc, LinearMap.range_comp_of_range_eq_top b (LinearMap.range_eq_top.mpr ha),
    LinearMap.finrank_range_of_inj hb, exteriorPower.finrank_eq]

end Rank

section Gram

variable {K : Type*} [RCLike K]

/-- Cauchy–Binet for a cross Gram product, with the real or complex conjugation explicit. -/
theorem det_cross_gram_eq_sum_minors [Fintype ι] (k : ℕ) (X Y : Matrix ι (Fin k) K) :
    (Xᴴ * Y).det =
      ∑ J : Set.powersetCard ι k,
        star ((X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J) id).det) *
          (Y.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J) id).det := by
  let full : Set.powersetCard (Fin k) k :=
    Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin k)).toOrderEmbedding
  have hfull : ⇑(Set.powersetCard.ofFinEmbEquiv.symm full) = id := by simp [full]
  have h := cauchy_binet_submatrix k Xᴴ Y full full
  simp only [hfull, Matrix.submatrix_id_id] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Matrix.det_conjTranspose]
  rfl

end Gram

section WedgeCoordinates

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
variable [Fintype ι]

/-- Euclidean coordinates in the exterior basis induced by an orthonormal basis. -/
noncomputable def wedgeCoordinates (k : ℕ) (b : OrthonormalBasis ι K E) :
    (⋀[K]^k E) ≃ₗ[K] EuclideanSpace K (Set.powersetCard ι k) :=
  (b.toBasis.exteriorPower k).equivFun.trans
    (EuclideanSpace.equiv (Set.powersetCard ι k) K).toLinearEquiv.symm

theorem wedgeCoordinates_apply (k : ℕ) (b : OrthonormalBasis ι K E)
    (x : ⋀[K]^k E) (J : Set.powersetCard ι k) :
    (wedgeCoordinates k b x).ofLp J = (b.toBasis.exteriorPower k).repr x J :=
  congrFun (Module.Basis.equivFun_apply _ _) J

/-- The coordinate inner product of two simple wedges is their cross Gram determinant. -/
theorem exteriorPower_inner_eq_det_cross_gram (k : ℕ) (b : OrthonormalBasis ι K E)
    (v w : Fin k → E) :
    ⟪wedgeCoordinates k b (exteriorPower.ιMulti K k v),
      wedgeCoordinates k b (exteriorPower.ιMulti K k w)⟫_K =
      (Matrix.of fun i j ↦ ⟪v i, w j⟫_K).det := by
  let X : Matrix ι (Fin k) K := Matrix.of fun i j ↦ b.repr (v j) i
  let Y : Matrix ι (Fin k) K := Matrix.of fun i j ↦ b.repr (w j) i
  have hGram : Matrix.of (fun i j ↦ ⟪v i, w j⟫_K) = Xᴴ * Y := by
    ext i j
    simp only [X, Y, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      b.repr_apply_apply]
    simp_rw [← starRingEnd_apply, inner_conj_symm]
    exact (b.sum_inner_mul_inner (v i) (w j)).symm
  rw [hGram, det_cross_gram_eq_sum_minors, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro J _
  rw [RCLike.inner_apply', wedgeCoordinates_apply, exteriorPower_repr_minor,
    wedgeCoordinates_apply, exteriorPower_repr_minor]
  rfl

/-- The Euclidean exterior coordinates give the same inner product for any initial
orthonormal basis, on all exterior vectors. -/
theorem wedgeCoordinates_inner_independent [Fintype κ] (k : ℕ)
    (b : OrthonormalBasis ι K E) (c : OrthonormalBasis κ K E) (x y : ⋀[K]^k E) :
    ⟪wedgeCoordinates k b x, wedgeCoordinates k b y⟫_K =
      ⟪wedgeCoordinates k c x, wedgeCoordinates k c y⟫_K := by
  have hs : ∀ z : ⋀[K]^k E, z ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K k)) :=
    fun z ↦ by rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
  have hzero_b : wedgeCoordinates k b (0 : ⋀[K]^k E) = 0 := (wedgeCoordinates k b).map_zero
  have hzero_c : wedgeCoordinates k c (0 : ⋀[K]^k E) = 0 := (wedgeCoordinates k c).map_zero
  have hsimple (v : Fin k → E) (y : ⋀[K]^k E) :
      ⟪wedgeCoordinates k b (exteriorPower.ιMulti K k v), wedgeCoordinates k b y⟫_K =
        ⟪wedgeCoordinates k c (exteriorPower.ιMulti K k v), wedgeCoordinates k c y⟫_K := by
    refine Submodule.span_induction (p := fun y _ ↦
      ⟪wedgeCoordinates k b (exteriorPower.ιMulti K k v), wedgeCoordinates k b y⟫_K =
        ⟪wedgeCoordinates k c (exteriorPower.ιMulti K k v), wedgeCoordinates k c y⟫_K)
      ?_ ?_ ?_ ?_ (hs y)
    · rintro _ ⟨w, rfl⟩
      rw [exteriorPower_inner_eq_det_cross_gram, exteriorPower_inner_eq_det_cross_gram]
    · simp only [hzero_b, hzero_c, inner_zero_right]
    · intro y₁ y₂ _ _ hy₁ hy₂
      simp only [map_add, inner_add_right, hy₁, hy₂]
    · intro a y _ hy
      simp only [map_smul, inner_smul_right, hy]
  refine Submodule.span_induction (p := fun x _ ↦
    ⟪wedgeCoordinates k b x, wedgeCoordinates k b y⟫_K =
      ⟪wedgeCoordinates k c x, wedgeCoordinates k c y⟫_K) ?_ ?_ ?_ ?_ (hs x)
  · rintro _ ⟨v, rfl⟩
    exact hsimple v y
  · simp only [hzero_b, hzero_c, inner_zero_left]
  · intro x₁ x₂ _ _ hx₁ hx₂
    simp only [map_add, inner_add_left, hx₁, hx₂]
  · intro a x _ hx
    simp only [map_smul, inner_smul_left, hx]

theorem wedgeCoordinates_norm_independent [Fintype κ] (k : ℕ)
    (b : OrthonormalBasis ι K E) (c : OrthonormalBasis κ K E) (x : ⋀[K]^k E) :
    ‖wedgeCoordinates k b x‖ = ‖wedgeCoordinates k c x‖ := by
  have h := congrArg RCLike.re (wedgeCoordinates_inner_independent k b c x x)
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The squared length of a simple wedge is the (real) determinant of its Gram matrix. -/
theorem exteriorPower_wedge_norm_sq_eq_gram (k : ℕ) (b : OrthonormalBasis ι K E)
    (v : Fin k → E) :
    ((‖wedgeCoordinates k b (exteriorPower.ιMulti K k v)‖ ^ 2 : ℝ) : K) =
      (Matrix.gram K v).det := by
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, exteriorPower_inner_eq_det_cross_gram]
  rfl

end WedgeCoordinates

section VolumeCoordinates

variable {K E F : Type*} [RCLike K]
  [NormedAddCommGroup E] [InnerProductSpace K E]
  [NormedAddCommGroup F] [InnerProductSpace K F]
variable [Fintype ι] [Fintype κ]

theorem compoundMatrix_toEuclideanLin_apply_wedgeCoordinates (k : ℕ)
    (b : OrthonormalBasis ι K E) (c : OrthonormalBasis κ K F) (T : E →ₗ[K] F)
    (x : ⋀[K]^k E) :
    (compoundMatrix k (LinearMap.toMatrix b.toBasis c.toBasis T)).toEuclideanLin
        (wedgeCoordinates k b x) = wedgeCoordinates k c (exteriorPower.map k T x) := by
  rw [← toMatrix_exteriorPower_map]
  apply WithLp.ofLp_injective
  have h₁ : (wedgeCoordinates k b x).ofLp = ⇑((b.toBasis.exteriorPower k).repr x) :=
    funext (wedgeCoordinates_apply k b x)
  have h₂ : (wedgeCoordinates k c (exteriorPower.map k T x)).ofLp =
      ⇑((c.toBasis.exteriorPower k).repr (exteriorPower.map k T x)) :=
    funext (wedgeCoordinates_apply k c _)
  change _ *ᵥ (wedgeCoordinates k b x).ofLp = _
  rw [h₁, h₂]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ x

set_option maxHeartbeats 700000 in
open scoped Matrix.Norms.L2Operator in
private theorem compoundMatrix_opNorm_basis_le {ι' κ' : Type*}
    [LinearOrder ι'] [LinearOrder κ'] [Fintype ι'] [Fintype κ']
    (k : ℕ) (T : E →ₗ[K] F) (b : OrthonormalBasis ι K E) (c : OrthonormalBasis κ K F)
    (b' : OrthonormalBasis ι' K E) (c' : OrthonormalBasis κ' K F) :
    ‖compoundMatrix k (LinearMap.toMatrix b.toBasis c.toBasis T)‖ ≤
      ‖compoundMatrix k (LinearMap.toMatrix b'.toBasis c'.toBasis T)‖ := by
  let L : EuclideanSpace K (Set.powersetCard ι k) →L[K] EuclideanSpace K (Set.powersetCard κ k) :=
    (compoundMatrix k (LinearMap.toMatrix b.toBasis c.toBasis T)).toEuclideanLin.toContinuousLinearMap
  let L' : EuclideanSpace K (Set.powersetCard ι' k) →L[K] EuclideanSpace K (Set.powersetCard κ' k) :=
    (compoundMatrix k (LinearMap.toMatrix b'.toBasis c'.toBasis T)).toEuclideanLin.toContinuousLinearMap
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  change ‖L‖ ≤ ‖L'‖
  refine L.opNorm_le_bound (norm_nonneg L') fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (wedgeCoordinates k b).surjective x
  change ‖(compoundMatrix k (LinearMap.toMatrix b.toBasis c.toBasis T)).toEuclideanLin
    (wedgeCoordinates k b z)‖ ≤ ‖L'‖ * ‖wedgeCoordinates k b z‖
  rw [compoundMatrix_toEuclideanLin_apply_wedgeCoordinates,
    wedgeCoordinates_norm_independent k c c', wedgeCoordinates_norm_independent k b b',
    ← compoundMatrix_toEuclideanLin_apply_wedgeCoordinates k b' c' T]
  exact L'.le_opNorm _

open scoped Matrix.Norms.L2Operator in
theorem compoundMatrix_opNorm_basis_independent {ι' κ' : Type*}
    [LinearOrder ι'] [LinearOrder κ'] [Fintype ι'] [Fintype κ']
    (k : ℕ) (T : E →ₗ[K] F) (b : OrthonormalBasis ι K E) (c : OrthonormalBasis κ K F)
    (b' : OrthonormalBasis ι' K E) (c' : OrthonormalBasis κ' K F) :
    ‖compoundMatrix k (LinearMap.toMatrix b.toBasis c.toBasis T)‖ =
      ‖compoundMatrix k (LinearMap.toMatrix b'.toBasis c'.toBasis T)‖ :=
  le_antisymm (compoundMatrix_opNorm_basis_le k T b c b' c')
    (compoundMatrix_opNorm_basis_le k T b' c' b c)

end VolumeCoordinates

section MaximumVolume

open scoped Matrix.Norms.L2Operator

variable {K E F : Type*} [RCLike K]
  [NormedAddCommGroup E] [InnerProductSpace K E] [FiniteDimensional K E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [FiniteDimensional K F]
variable [Fintype ι] [Fintype κ]

private theorem index_le_of_orderEmbedding {k n : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    i.val ≤ (e i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h : (e i.castSucc).val < (e i.succ).val := e.strictMono i.castSucc_lt_succ
      change i.val + 1 ≤ (e i.succ).val
      exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt h)

omit [LinearOrder κ] [FiniteDimensional K E] [FiniteDimensional K F] in
private theorem matrix_gram_of_orthonormal_bases (T : E →ₗ[K] F)
    (b : OrthonormalBasis ι K E) (c : OrthonormalBasis κ K F) :
    let A := LinearMap.toMatrix b.toBasis c.toBasis T
    Aᴴ * A = Matrix.gram K (T ∘ b) := by
  dsimp only
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
    Matrix.gram_apply, Function.comp_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, c.repr_apply_apply]
  simp_rw [← starRingEnd_apply, inner_conj_symm]
  exact c.sum_inner_mul_inner _ _

private theorem compoundMatrix_norm_of_gram_diagonal {k n : ℕ} (hk : k ≤ n)
    (A : Matrix κ (Fin n) K) (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (hm : Antitone s)
    (hA : Aᴴ * A = Matrix.diagonal (fun i : Fin n ↦ ((s i ^ 2 : ℝ) : K))) :
    ‖compoundMatrix k A‖ = ∏ i : Fin k, s i := by
  let d (J : Set.powersetCard (Fin n) k) := ∏ i : Fin k, s (Set.powersetCard.ofFinEmbEquiv.symm J i)
  let topJ := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)
  let dmax := ∏ i : Fin k, s i
  have hmax : d topJ = dmax := by simp [d, dmax, topJ]
  have hnonneg : 0 ≤ dmax := Finset.prod_nonneg fun i _ ↦ hs i
  have hle (J : Set.powersetCard (Fin n) k) : d J ≤ dmax :=
    Finset.prod_le_prod (fun i _ ↦ hs _) fun i _ ↦
      hm (index_le_of_orderEmbedding (Set.powersetCard.ofFinEmbEquiv.symm J) i)
  have hpos (J : Set.powersetCard (Fin n) k) : 0 ≤ d J :=
    Finset.prod_nonneg fun i _ ↦ hs _
  have hD : (compoundMatrix k A)ᴴ * compoundMatrix k A =
      Matrix.diagonal (fun J ↦ ((d J ^ 2 : ℝ) : K)) := by
    rw [← compoundMatrix_conjTranspose, ← compoundMatrix_mul, hA, compoundMatrix_diagonal]
    congr 1
    funext J
    simp [d, RCLike.ofReal_pow, Finset.prod_pow]
  have hcoord (J : Set.powersetCard (Fin n) k) : ‖((d J ^ 2 : ℝ) : K)‖ = d J ^ 2 := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
  have hsup : ‖fun J ↦ ((d J ^ 2 : ℝ) : K)‖ = dmax ^ 2 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (sq_nonneg dmax)).2 fun J ↦ ?_
      exact (hcoord J).trans_le (pow_le_pow_left₀ (hpos J) (hle J) _)
    · have h := norm_le_pi_norm (fun J ↦ ((d J ^ 2 : ℝ) : K)) topJ
      exact ((congrArg (· ^ 2) hmax).symm.trans (hcoord topJ).symm).trans_le h
  apply (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hD, Matrix.l2_opNorm_diagonal, hsup]

/-- The operator norm of the actual exterior map is the product of the largest k singular
values. Its bound is attained by the wedge of the first k orthonormal right singular vectors. -/
theorem exteriorPower_maximum_volume_gain (T : E →ₗ[K] F)
    (b : OrthonormalBasis ι K E) (c : OrthonormalBasis κ K F)
    {k : ℕ} (hk : k ≤ finrank K E) :
    let dmax := ∏ i : Fin k, T.singularValues i
    ‖compoundMatrix k (LinearMap.toMatrix b.toBasis c.toBasis T)‖ = dmax ∧
      ∃ v : Fin k → E, Orthonormal K v ∧
        ‖wedgeCoordinates k b (exteriorPower.ιMulti K k v)‖ = 1 ∧
        ‖wedgeCoordinates k c (exteriorPower.ιMulti K k (T ∘ v))‖ = dmax := by
  let n := finrank K E
  let a := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank K E = n)
  let A := LinearMap.toMatrix a.toBasis c.toBasis T
  let s := T.singularValues
  let dmax := ∏ i : Fin k, s i
  have eigen (j : Fin n) : (T.adjoint ∘ₗ T) (a j) = ((s j ^ 2 : ℝ) : K) • a j := by
    rw [T.sq_singularValues_fin (rfl : finrank K E = n) j]
    simp [a]
  have hG := matrix_gram_of_orthonormal_bases T a c
  have hdiag : Matrix.gram K (T ∘ a) = Matrix.diagonal (fun i : Fin n ↦ ((s i ^ 2 : ℝ) : K)) := by
    ext i j
    rw [Matrix.gram_apply]
    change ⟪T (a i), T (a j)⟫_K = _
    rw [← T.adjoint_inner_right, ← LinearMap.comp_apply, eigen, inner_smul_right,
      orthonormal_iff_ite.mp a.orthonormal, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  refine ⟨(compoundMatrix_opNorm_basis_independent k T b c a c).trans
    (compoundMatrix_norm_of_gram_diagonal hk A s T.singularValues_nonneg
      T.singularValues_antitone (hG.trans hdiag)), ?_⟩
  let e := Fin.castLEOrderEmb hk
  let v := a ∘ e
  have hv : Orthonormal K v := a.orthonormal.comp _ e.injective
  refine ⟨v, hv, ?_, ?_⟩
  · have h : Matrix.gram K v = 1 := by
      ext i j
      rw [Matrix.gram_apply, orthonormal_iff_ite.mp hv, Matrix.one_apply]
    have hnorm := exteriorPower_wedge_norm_sq_eq_gram k b v
    rw [h, Matrix.det_one, ← RCLike.ofReal_one (K := K)] at hnorm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using RCLike.ofReal_injective hnorm)
  · have hsmall : Matrix.gram K (T ∘ v) = (Matrix.gram K (T ∘ a)).submatrix e e := rfl
    have hnorm := exteriorPower_wedge_norm_sq_eq_gram k c (T ∘ v)
    rw [hsmall, hdiag, Matrix.submatrix_diagonal _ _ e.injective, Matrix.det_diagonal] at hnorm
    have hp : 0 ≤ dmax := Finset.prod_nonneg fun (i : Fin k) _ ↦ T.singularValues_nonneg i
    change ‖wedgeCoordinates k c (exteriorPower.ιMulti K k (T ∘ v))‖ = dmax
    apply (sq_eq_sq₀ (norm_nonneg _) hp).mp
    apply RCLike.ofReal_injective (K := K)
    simpa [dmax, Function.comp_apply, e, RCLike.ofReal_pow, RCLike.ofReal_prod, Finset.prod_pow] using hnorm

end MaximumVolume

section NumericalExercises

attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

private def orderedPair (i j : Fin 3) (h : i < j) : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)

private def threePairs : Fin 3 → (Fin 2 ↪o Fin 3) :=
  ![orderedPair 0 1 (by decide), orderedPair 0 2 (by decide), orderedPair 1 2 (by decide)]

private theorem standard_wedge_coordinate (k : ℕ) (X : Matrix (Fin 3) (Fin k) ℝ)
    (J : Set.powersetCard (Fin 3) k) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let v : Fin k → EuclideanSpace ℝ (Fin 3) := fun j ↦ WithLp.toLp 2 (fun i ↦ X i j)
    (wedgeCoordinates k b (exteriorPower.ιMulti ℝ k v)).ofLp J =
      (X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J) id).det := by
  dsimp only
  rw [wedgeCoordinates_apply, exteriorPower_repr_minor]
  rfl

/-- Exercise 18.1. The three wedge coordinates and the Gram determinant give the same area. -/
theorem parallelogram_wedge_coordinates_and_area :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 2; 1, -1]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j ↦ WithLp.toLp 2 (fun i ↦ X i j)
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let w := wedgeCoordinates 2 b (exteriorPower.ιMulti ℝ 2 v)
    (fun i ↦ w.ofLp (Set.powersetCard.ofFinEmbEquiv (threePairs i))) = ![2, -1, -2] ∧
      Matrix.gram ℝ v = !![2, -1; -1, 5] ∧
      (Matrix.gram ℝ v).det = 9 ∧ ‖w‖ = 3 := by
  intro X v b w
  have hGram : Matrix.gram ℝ v = !![2, -1; -1, 5] := by
    have h := Matrix.gram_eq_conjTranspose_mul b v
    refine h.trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, b, v, X, EuclideanSpace.basisFun_repr]
  have hdet : (Matrix.gram ℝ v).det = 9 := by
    rw [hGram, Matrix.det_fin_two]
    norm_num
  refine ⟨?_, hGram, hdet, ?_⟩
  · funext i
    rw [show w.ofLp (Set.powersetCard.ofFinEmbEquiv (threePairs i)) = _ from
      standard_wedge_coordinate 2 X (Set.powersetCard.ofFinEmbEquiv (threePairs i))]
    rw [Set.powersetCard.ofFinEmbEquiv.symm_apply_apply, Matrix.det_fin_two]
    fin_cases i <;> norm_num [X, threePairs, orderedPair, Matrix.submatrix_apply]
  · have hnorm : ‖w‖ ^ 2 = (Matrix.gram ℝ v).det :=
      exteriorPower_wedge_norm_sq_eq_gram 2 b v
    have h : ‖w‖ ^ 2 = (3 : ℝ) ^ 2 := by rw [hnorm, hdet]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg w) (by norm_num : (0 : ℝ) ≤ 3)).mp h

/-- Exercise 18.2. The three nonzero Cauchy–Binet summands cancel for the stated product. -/
theorem cauchy_binet_cancellation_example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1]
    let B : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, -2]
    let a := fun i : Fin 3 ↦ (A.submatrix id (threePairs i)).det
    let b := fun i : Fin 3 ↦ (B.submatrix (threePairs i) id).det
    A * B = !![2, -2; 1, -1] ∧ (A * B).det = 0 ∧
      a = ![1, 1, -1] ∧ b = ![1, -2, -1] ∧
      (fun i ↦ a i * b i) = ![1, -2, 1] ∧ (∑ i, a i * b i) = 0 := by
  intro A B a b
  have hAB : A * B = !![2, -2; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have ha : a = ![1, 1, -1] := by
    funext i
    fin_cases i <;> norm_num [a, A, threePairs, orderedPair, Matrix.det_fin_two, Matrix.submatrix_apply]
  have hb : b = ![1, -2, -1] := by
    funext i
    fin_cases i <;> norm_num [b, B, threePairs, orderedPair, Matrix.det_fin_two, Matrix.submatrix_apply]
  have hterms : (fun i ↦ a i * b i) = ![1, -2, 1] := by
    funext i
    rw [ha, hb]
    fin_cases i <;> norm_num
  refine ⟨hAB, ?_, ha, hb, hterms, ?_⟩
  · rw [hAB, Matrix.det_fin_two]
    norm_num
  · change ∑ i, (fun i ↦ a i * b i) i = 0
    rw [hterms]
    norm_num [Fin.sum_univ_three]

end NumericalExercises

section TraceCoefficient

open Polynomial

variable [Fintype ι]

private theorem det_piecewise_rows_identity (A : Matrix ι ι R) (s : Finset ι) :
    (Matrix.of (s.piecewise A (1 : Matrix ι ι R))).det =
      (A.submatrix ((↑) : s → ι) ((↑) : s → ι)).det := by
  classical
  let e : (s : Set ι) ⊕ ((s : Set ι)ᶜ : Set ι) ≃ ι := Equiv.sumCompl (s : Set ι)
  let top : Matrix s s R := A.submatrix ((↑) : s → ι) ((↑) : s → ι)
  let right : Matrix s ((s : Set ι)ᶜ : Set ι) R := A.submatrix ((↑) : s → ι) Subtype.val
  have eL (i : s) : e (Sum.inl i) = (i : ι) := rfl
  have eR (i : ((s : Set ι)ᶜ : Set ι)) : e (Sum.inr i) = (i : ι) := rfl
  have h : (Matrix.of (s.piecewise A (1 : Matrix ι ι R))).submatrix e e =
      Matrix.fromBlocks top right 0 1 := by
    ext (i | i) (j | j)
    · simp [eL, top, Finset.piecewise]
    · simp [eL, eR, right, Finset.piecewise]
    · have hi : (i : ι) ∉ s := i.property
      have hne : (i : ι) ≠ (j : ι) := fun h ↦ hi (h.symm ▸ j.property)
      simp [eL, eR, Finset.piecewise, hi, hne]
    · have hi : (i : ι) ∉ s := i.property
      simp [eR, Finset.piecewise, hi, Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, h, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

private theorem det_one_add_X_smul_expansion (A : Matrix ι ι R) :
    ((1 : Matrix ι ι R[X]) + (Polynomial.X : R[X]) • A.map Polynomial.C).det =
      ∑ s : Finset ι, Polynomial.X ^ s.card *
        Polynomial.C (A.submatrix ((↑) : s → ι) ((↑) : s → ι)).det := by
  rw [add_comm]
  let D := (Matrix.detRowAlternating : (ι → R[X]) [⋀^ι]→ₗ[R[X]] R[X]).toMultilinearMap
  change D ((Polynomial.X : R[X]) • A.map Polynomial.C + (1 : Matrix ι ι R[X])) = _
  refine (D.map_add_univ ((Polynomial.X : R[X]) • A.map Polynomial.C) (1 : Matrix ι ι R[X])).trans ?_
  apply Finset.sum_congr rfl
  intro s _
  change (Matrix.of (s.piecewise ((Polynomial.X : R[X]) • A.map Polynomial.C) (1 : Matrix ι ι R[X]))).det = _
  rw [det_piecewise_rows_identity]
  change ((Polynomial.X : R[X]) • (A.submatrix ((↑) : s → ι) ((↑) : s → ι)).map Polynomial.C).det = _
  rw [Matrix.det_smul, Fintype.card_coe, RingHom.map_det]
  rfl

/-- Exercise 18.4. The coefficient of t^k in det(I+tA) is the trace of the actual
induced endomorphism on the kth exterior power. -/
theorem coeff_det_one_add_X_smul_eq_exterior_trace (A : Matrix ι ι R) (k : ℕ) :
    (((1 : Matrix ι ι R[X]) + (Polynomial.X : R[X]) • A.map Polynomial.C).det).coeff k =
      LinearMap.trace R _ (exteriorPower.map k A.toLin') := by
  classical
  let b := Pi.basisFun R ι
  rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower k), toMatrix_exteriorPower_map]
  have hm : LinearMap.toMatrix b b A.toLin' = A := LinearMap.toMatrix'_toLin' A
  rw [hm, det_one_add_X_smul_expansion, finset_sum_coeff]
  calc
    _ = ∑ s : Finset ι, if s.card = k then (A.submatrix ((↑) : s → ι) ((↑) : s → ι)).det else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    _ = ∑ s : Set.powersetCard ι k, (A.submatrix (Subtype.val : s.val → ι) Subtype.val).det := by
      rw [← Finset.sum_filter]
      have hu : (Finset.univ : Finset (Set.powersetCard ι k)) =
          (Finset.univ : Finset (Finset ι)).subtype (fun s ↦ s.card = k) := by
        ext s
        exact ⟨fun _ ↦ Finset.mem_subtype.mpr (Finset.mem_univ _), fun _ ↦ Finset.mem_univ _⟩
      rw [hu]
      exact (Finset.sum_subtype_eq_sum_filter
        (s := (Finset.univ : Finset (Finset ι)))
        (p := fun s ↦ s.card = k) (fun s : Finset ι ↦
          (A.submatrix (Subtype.val : s → ι) Subtype.val).det)).symm
    _ = _ := by
      unfold Matrix.trace Matrix.diag
      apply Finset.sum_congr rfl
      intro s _
      let e := s.val.orderIsoOfFin s.property
      exact (Matrix.det_submatrix_equiv_self e.toEquiv
        (A.submatrix (Subtype.val : s.val → ι) Subtype.val)).symm

end TraceCoefficient

section MultiplicativeVolume

open scoped Matrix.Norms.L2Operator

variable {K : Type*} [RCLike K]

omit [LinearOrder κ] in
private theorem toMatrix_toEuclideanLin_basisFun [Fintype ι] [Fintype κ]
    (A : Matrix κ ι K) :
    LinearMap.toMatrix (EuclideanSpace.basisFun ι K).toBasis (EuclideanSpace.basisFun κ K).toBasis
      A.toEuclideanLin = A :=
  LinearMap.toMatrix'_toLin' A

/-- The compound matrix norm in standard Euclidean coordinates uses the ordered
singular values of the actual matrix action. -/
theorem matrix_compound_opNorm_eq_prefix_product [Fintype ι] [Fintype κ]
    (A : Matrix κ ι K) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ‖compoundMatrix k A‖ = ∏ i : Fin k, A.toEuclideanLin.singularValues i := by
  have h := (exteriorPower_maximum_volume_gain A.toEuclideanLin
    (EuclideanSpace.basisFun ι K) (EuclideanSpace.basisFun κ K)
    (k := k) (by simpa using hk)).1
  rwa [toMatrix_toEuclideanLin_basisFun] at h

/-- Exercise 18.5. The product of the first k singular values is submultiplicative. -/
theorem singular_value_prefix_product_mul_le [Fintype ι]
    (A B : Matrix ι ι K) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (∏ i : Fin k, (A * B).toEuclideanLin.singularValues i) ≤
      (∏ i : Fin k, A.toEuclideanLin.singularValues i) *
        (∏ i : Fin k, B.toEuclideanLin.singularValues i) := by
  rw [← matrix_compound_opNorm_eq_prefix_product _ hk,
    ← matrix_compound_opNorm_eq_prefix_product _ hk,
    ← matrix_compound_opNorm_eq_prefix_product _ hk, compoundMatrix_mul]
  exact Matrix.l2_opNorm_mul _ _

private theorem compoundMatrix_diagonal_one_opNorm [Fintype ι] (d : ι → K) :
    ‖compoundMatrix 1 (Matrix.diagonal d)‖ = ‖d‖ := by
  rw [compoundMatrix_diagonal, Matrix.l2_opNorm_diagonal]
  simp only [Fin.prod_univ_one]
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg d)).2 fun J ↦ norm_le_pi_norm _ _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    let e : Fin 1 ↪o ι := OrderEmbedding.ofStrictMono (fun _ ↦ i) (by
      intro a b hab
      exact (hab.ne (Subsingleton.elim a b)).elim)
    have h := norm_le_pi_norm
      (fun J : Set.powersetCard ι 1 ↦ d (Set.powersetCard.ofFinEmbEquiv.symm J 0))
      (Set.powersetCard.ofFinEmbEquiv e)
    simpa [e] using h

/-- In full dimension the compound map is one-dimensional and has norm `|det A|`. -/
theorem matrix_compound_full_opNorm (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    ‖compoundMatrix n A‖ = ‖A.det‖ := by
  let e := (OrderIso.refl (Fin n)).toOrderEmbedding
  let full := Set.powersetCard.ofFinEmbEquiv e
  have hs (J : Set.powersetCard (Fin n) n) : J.val = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [J.property, Finset.card_univ, Fintype.card_fin])
  letI : Unique (Set.powersetCard (Fin n) n) :=
    { default := full
      uniq := fun J ↦ Subtype.ext ((hs J).trans (hs full).symm) }
  have h : compoundMatrix n A = Matrix.diagonal (fun _ ↦ A.det) := by
    ext I J
    rw [Subsingleton.elim I full, Subsingleton.elim J full, Matrix.diagonal_apply_eq, compoundMatrix]
    simp [full, e]
  rw [h, Matrix.l2_opNorm_diagonal, pi_norm_const]

end MultiplicativeVolume

section VolumeExamples

open scoped Matrix.Norms.L2Operator

/-- Exercise 18.3. The maximum area scale of diag(5,3,2) is 15, and the
plane generated by the first and third standard vectors has scale 10. -/
theorem diagonal_area_gain_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![5, 3, 2]
    let T := A.toEuclideanLin
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let area := fun v : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
      ‖wedgeCoordinates 2 b (exteriorPower.ιMulti ℝ 2 (T ∘ v))‖
    T.singularValues 0 = 5 ∧ T.singularValues 1 = 3 ∧
      (∀ v, Orthonormal ℝ v → area v ≤ 15) ∧
      area (b ∘ orderedPair 0 1 (by decide)) = 15 ∧
      area (b ∘ orderedPair 0 2 (by decide)) = 10 := by
  intro A T b area
  let s : ℕ → ℝ := fun i ↦ if i = 0 then 5 else if i = 1 then 3 else 2
  have hs (i : ℕ) : 0 ≤ s i := by unfold s; split_ifs <;> norm_num
  have hm : Antitone s := by
    intro i j hij
    unfold s
    split_ifs
    all_goals norm_num
    all_goals omega
  have hG : Aᴴ * A = Matrix.diagonal (fun i : Fin 3 ↦ ((s i ^ 2 : ℝ) : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, s, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  have hfive : T.singularValues 0 = 5 := by
    have h := (matrix_compound_opNorm_eq_prefix_product (k := 1) A (by simp)).symm.trans
      (compoundMatrix_norm_of_gram_diagonal (k := 1) (by decide) A s hs hm hG)
    simpa [T, s, Fin.prod_univ_one] using h
  have hfifteen : ‖compoundMatrix 2 A‖ = 15 := by
    have h := compoundMatrix_norm_of_gram_diagonal (k := 2) (by decide) A s hs hm hG
    norm_num [s, Fin.prod_univ_two] at h
    exact h
  have hthree : T.singularValues 1 = 3 := by
    have h := matrix_compound_opNorm_eq_prefix_product (k := 2) A (by simp)
    change ‖compoundMatrix 2 A‖ = ∏ i : Fin 2, T.singularValues i at h
    rw [hfifteen, Fin.prod_univ_two] at h
    change (15 : ℝ) = T.singularValues 0 * T.singularValues 1 at h
    rw [hfive] at h
    linarith
  have hGram : Matrix.gram ℝ (T ∘ b) = Matrix.diagonal (fun i : Fin 3 ↦ s i ^ 2) := by
    have h := matrix_gram_of_orthonormal_bases T b b
    change (LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin)ᴴ *
      LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin = _ at h
    rw [toMatrix_toEuclideanLin_basisFun] at h
    exact h.symm.trans hG
  have gain (e : Fin 2 ↪o Fin 3) : area (b ∘ e) = ∏ i : Fin 2, s (e i) := by
    have hn : area (b ∘ e) ^ 2 = (Matrix.gram ℝ (T ∘ (b ∘ e))).det :=
      exteriorPower_wedge_norm_sq_eq_gram 2 b _
    have hv : Matrix.gram ℝ (T ∘ (b ∘ e)) = (Matrix.gram ℝ (T ∘ b)).submatrix e e := rfl
    rw [hv, hGram, Matrix.submatrix_diagonal _ _ e.injective, Matrix.det_diagonal] at hn
    have hnon : 0 ≤ ∏ i : Fin 2, s (e i) := Finset.prod_nonneg fun _ _ ↦ hs _
    apply (sq_eq_sq₀ (norm_nonneg _) hnon).mp
    simpa [Function.comp_apply, Finset.prod_pow] using hn
  refine ⟨hfive, hthree, ?_, ?_, ?_⟩
  · intro v hv
    have hinput : ‖wedgeCoordinates 2 b (exteriorPower.ιMulti ℝ 2 v)‖ = 1 := by
      have hg : Matrix.gram ℝ v = 1 := by
        ext i j
        rw [Matrix.gram_apply, orthonormal_iff_ite.mp hv, Matrix.one_apply]
      have h := exteriorPower_wedge_norm_sq_eq_gram 2 b v
      change ‖wedgeCoordinates 2 b (exteriorPower.ιMulti ℝ 2 v)‖ ^ 2 =
        (Matrix.gram ℝ v).det at h
      rw [hg, Matrix.det_one] at h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)
    let L := (compoundMatrix 2 A).toEuclideanLin.toContinuousLinearMap
    have h := L.le_opNorm (wedgeCoordinates 2 b (exteriorPower.ιMulti ℝ 2 v))
    have hL : ‖L‖ = 15 := (Matrix.l2_opNorm_def (compoundMatrix 2 A)).symm.trans hfifteen
    rw [hL, hinput, mul_one] at h
    have hact := compoundMatrix_toEuclideanLin_apply_wedgeCoordinates 2 b b T
      (exteriorPower.ιMulti ℝ 2 v)
    change (compoundMatrix 2 (LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin)).toEuclideanLin
      _ = _ at hact
    rw [toMatrix_toEuclideanLin_basisFun, exteriorPower.map_apply_ιMulti] at hact
    change ‖(compoundMatrix 2 A).toEuclideanLin (wedgeCoordinates 2 b
      (exteriorPower.ιMulti ℝ 2 v))‖ ≤ 15 at h
    rw [hact] at h
    exact h
  · rw [gain]
    norm_num [s, Fin.prod_univ_two, orderedPair]
  · rw [gain]
    norm_num [s, Fin.prod_univ_two, orderedPair]
    decide

private theorem norm_fin_two_vector (x y : ℝ) : ‖![x, y]‖ = max ‖x‖ ‖y‖ := by
  refine le_antisymm ?_ (max_le (norm_le_pi_norm ![x, y] (0 : Fin 2)) (norm_le_pi_norm ![x, y] (1 : Fin 2)))
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans (le_max_left _ _))).2
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Exercise 18.5. The stated two diagonal matrices give strict inequality in
degree one and equality in full dimension. -/
theorem singular_prefix_strict_then_equal_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let P := fun (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) ↦ ∏ i : Fin k, M.toEuclideanLin.singularValues i
    P A 1 = 3 ∧ P B 1 = 3 ∧ P (A * B) 1 = 3 ∧
      P A 2 = 3 ∧ P B 2 = 3 ∧ P (A * B) 2 = 9 ∧
      P (A * B) 1 < P A 1 * P B 1 ∧ P (A * B) 2 = P A 2 * P B 2 := by
  intro A B P
  have hAB : A * B = Matrix.diagonal ![3, 3] := by
    change Matrix.diagonal ![(3 : ℝ), 1] * Matrix.diagonal ![1, 3] = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have hP1 (d : Fin 2 → ℝ) : P (Matrix.diagonal d) 1 = ‖d‖ :=
    (matrix_compound_opNorm_eq_prefix_product _ (k := 1) (by simp)).symm.trans
      (compoundMatrix_diagonal_one_opNorm d)
  have hP2 (d : Fin 2 → ℝ) : P (Matrix.diagonal d) 2 = ‖(∏ i, d i)‖ := by
    rw [show P (Matrix.diagonal d) 2 = ‖compoundMatrix 2 (Matrix.diagonal d)‖ from
      (matrix_compound_opNorm_eq_prefix_product _ (k := 2) (by simp)).symm,
      matrix_compound_full_opNorm, Matrix.det_diagonal]
  have h₁ : P A 1 = 3 := by
    change P (Matrix.diagonal ![(3 : ℝ), 1]) 1 = 3
    rw [hP1, norm_fin_two_vector]
    norm_num
  have h₂ : P B 1 = 3 := by
    change P (Matrix.diagonal ![(1 : ℝ), 3]) 1 = 3
    rw [hP1, norm_fin_two_vector]
    norm_num
  have h₃ : P (A * B) 1 = 3 := by rw [hAB, hP1, norm_fin_two_vector]; norm_num
  have h₄ : P A 2 = 3 := by
    change P (Matrix.diagonal ![(3 : ℝ), 1]) 2 = 3
    rw [hP2]
    norm_num [Fin.prod_univ_two]
  have h₅ : P B 2 = 3 := by
    change P (Matrix.diagonal ![(1 : ℝ), 3]) 2 = 3
    rw [hP2]
    norm_num [Fin.prod_univ_two]
  have h₆ : P (A * B) 2 = 9 := by rw [hAB, hP2]; norm_num [Fin.prod_univ_two]
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, ?_, ?_⟩
  · rw [h₁, h₂, h₃]
    norm_num
  · rw [h₄, h₅, h₆]
    norm_num

end VolumeExamples

end MathLibrary.LinearAlgebra.ExteriorPowers
