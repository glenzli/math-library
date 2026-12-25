import MathLibrary.LinearAlgebra.SpectralTheorem
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Order.Interval.Finset.Fin

/-!
# Variational eigenvalues of real symmetric operators

Eigenvalues are indexed in increasing order. Subspace extrema use the actual
unit sphere, and dimension estimates apply to arbitrary linear subspaces.
-/

open scoped InnerProductSpace BigOperators Matrix
open Module Set

namespace MathLibrary.LinearAlgebra.VariationalEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

/-- The actual Rayleigh values on the unit sphere of a subspace. -/
def unit_rayleigh_values (A : E →ₗ[ℝ] E) (L : Submodule ℝ E) : Set ℝ :=
  (fun x : E => ⟪x, A x⟫_ℝ) '' ((L : Set E) ∩ Metric.sphere 0 1)

/-- The minimum Rayleigh value on a positive-dimensional subspace. -/
noncomputable def subspace_min_rayleigh (A : E →ₗ[ℝ] E) (L : Submodule ℝ E) : ℝ :=
  sInf (unit_rayleigh_values A L)

/-- The maximum Rayleigh value on a positive-dimensional subspace. -/
noncomputable def subspace_max_rayleigh (A : E →ₗ[ℝ] E) (L : Submodule ℝ E) : ℝ :=
  sSup (unit_rayleigh_values A L)

omit [FiniteDimensional ℝ E] in
private theorem unit_rayleigh_value_mem (A : E →ₗ[ℝ] E) {L : Submodule ℝ E}
    {x : E} (hx : x ∈ L) (hu : ‖x‖ = 1) : ⟪x, A x⟫_ℝ ∈ unit_rayleigh_values A L :=
  ⟨x, ⟨hx, by simpa only [Metric.mem_sphere, dist_zero_right] using hu⟩, rfl⟩

private theorem exists_unit_of_finrank_pos (L : Submodule ℝ E) (hL : 0 < finrank ℝ L) :
    ∃ x : E, x ∈ L ∧ ‖x‖ = 1 := by
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hL
  have hx' : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
  refine ⟨‖(x : E)‖⁻¹ • (x : E), L.smul_mem _ x.property, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]

/-- Both subspace Rayleigh extrema are attained when the subspace has positive dimension. -/
theorem subspace_rayleigh_extrema (A : E →ₗ[ℝ] E) (L : Submodule ℝ E)
    (hL : 0 < finrank ℝ L) :
    IsLeast (unit_rayleigh_values A L) (subspace_min_rayleigh A L) ∧
      IsGreatest (unit_rayleigh_values A L) (subspace_max_rayleigh A L) := by
  obtain ⟨x, hxL, hx⟩ := exists_unit_of_finrank_pos L hL
  have hne : (unit_rayleigh_values A L).Nonempty := ⟨_, unit_rayleigh_value_mem A hxL hx⟩
  have hc : IsCompact (unit_rayleigh_values A L) := by
    refine ((isCompact_sphere (0 : E) 1).inter_left (L.closed_of_finiteDimensional)).image ?_
    exact continuous_id.inner A.toContinuousLinearMap.continuous
  obtain ⟨m, hm⟩ := hc.exists_isLeast hne
  obtain ⟨M, hM⟩ := hc.exists_isGreatest hne
  exact ⟨by simpa only [subspace_min_rayleigh, hm.csInf_eq] using hm,
    by simpa only [subspace_max_rayleigh, hM.csSup_eq] using hM⟩

/-- The standard descending finite eigenvalue enumeration, read in reverse to
follow the increasing order used by the variational formulas. -/
noncomputable def ascending_eigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (k : Fin n) : ℝ := hA.eigenvalues hn k.rev

/-- An orthonormal eigenbasis in the same order as `ascending_eigenvalue`. -/
noncomputable def ascending_eigenbasis {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) : OrthonormalBasis (Fin n) ℝ E :=
  (hA.eigenvectorBasis hn).reindex Fin.revPerm

/-- The ascending spectral enumeration is monotone, including repeated values. -/
theorem ascending_eigenvalue_mono {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) : Monotone (ascending_eigenvalue hA hn) :=
  fun _ _ hij => hA.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)

/-- Each vector in the reversed orthonormal basis has the corresponding eigenvalue. -/
theorem ascending_eigenbasis_apply {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (k : Fin n) :
    A (ascending_eigenbasis hA hn k) = ascending_eigenvalue hA hn k • ascending_eigenbasis hA hn k := by
  rw [ascending_eigenbasis, OrthonormalBasis.reindex_apply]
  exact hA.apply_eigenvectorBasis hn k.rev

/-- The span of the basis vectors through the index `k`. -/
noncomputable def lower_eigenspan (b : OrthonormalBasis (Fin n) ℝ E) (k : Fin n) : Submodule ℝ E :=
  Submodule.span ℝ (b '' Set.Iic k)

/-- The span of the basis vectors from the index `k` onwards. -/
noncomputable def upper_eigenspan (b : OrthonormalBasis (Fin n) ℝ E) (k : Fin n) : Submodule ℝ E :=
  Submodule.span ℝ (b '' Set.Ici k)

omit [FiniteDimensional ℝ E] in
private theorem eigenspan_finrank (b : OrthonormalBasis (Fin n) ℝ E) (s : Set (Fin n))
    [Fintype s] : finrank ℝ (Submodule.span ℝ (b '' s)) = Fintype.card s := by
  have hrange : Set.range (fun i : s => b i) = b '' s := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← hrange]
  exact finrank_span_eq_card (b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective)

omit [FiniteDimensional ℝ E] in
/-- The candidate lower and upper spectral subspaces have exactly the required dimensions. -/
theorem eigenspan_dimensions (b : OrthonormalBasis (Fin n) ℝ E) (k : Fin n) :
    finrank ℝ (lower_eigenspan b k) = k.val + 1 ∧ finrank ℝ (upper_eigenspan b k) = n - k.val := by
  classical
  constructor
  · rw [lower_eigenspan, eigenspan_finrank b (Set.Iic k), Fintype.card_Iic, Fin.card_Iic]
  · rw [upper_eigenspan, eigenspan_finrank b (Set.Ici k), Fintype.card_Ici, Fin.card_Ici]

omit [FiniteDimensional ℝ E] in
private theorem repr_eq_zero_of_notMem {b : OrthonormalBasis (Fin n) ℝ E} {s : Set (Fin n)}
    {x : E} (hx : x ∈ Submodule.span ℝ (b '' s)) {i : Fin n} (hi : i ∉ s) : b.repr x i = 0 := by
  have h := b.toBasis.mem_span_image.mp hx
  rw [← b.coe_toBasis_repr_apply]
  exact Finsupp.notMem_support_iff.mp (fun hmem => hi (h hmem))

omit [FiniteDimensional ℝ E] in
/-- On the lower spectral span every unit Rayleigh value is at most its last eigenvalue. -/
theorem lower_eigenspan_rayleigh_le (A : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E)
    (values : Fin n → ℝ) (hmono : Monotone values) (he : ∀ i, A (b i) = values i • b i)
    (k : Fin n) {x : E} (hx : x ∈ lower_eigenspan b k) (hu : ‖x‖ = 1) :
    ⟪x, A x⟫_ℝ ≤ values k := by
  obtain ⟨hnorm, hquad⟩ := SpectralTheorem.eigenbasis_quadratic_coordinates A b values he x
  calc
    ⟪x, A x⟫_ℝ = ∑ i, values i * (b.repr x i) ^ 2 := hquad
    _ ≤ ∑ i, values k * (b.repr x i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ≤ k
      · exact mul_le_mul_of_nonneg_right (hmono hi) (sq_nonneg _)
      · simp [repr_eq_zero_of_notMem hx hi]
    _ = values k := by rw [← Finset.mul_sum, ← hnorm, hu, one_pow, mul_one]

omit [FiniteDimensional ℝ E] in
/-- On the upper spectral span every unit Rayleigh value is at least its first eigenvalue. -/
theorem le_upper_eigenspan_rayleigh (A : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E)
    (values : Fin n → ℝ) (hmono : Monotone values) (he : ∀ i, A (b i) = values i • b i)
    (k : Fin n) {x : E} (hx : x ∈ upper_eigenspan b k) (hu : ‖x‖ = 1) :
    values k ≤ ⟪x, A x⟫_ℝ := by
  obtain ⟨hnorm, hquad⟩ := SpectralTheorem.eigenbasis_quadratic_coordinates A b values he x
  calc
    values k = ∑ i, values k * (b.repr x i) ^ 2 := by rw [← Finset.mul_sum, ← hnorm, hu, one_pow, mul_one]
    _ ≤ ∑ i, values i * (b.repr x i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : k ≤ i
      · exact mul_le_mul_of_nonneg_right (hmono hi) (sq_nonneg _)
      · simp [repr_eq_zero_of_notMem hx hi]
    _ = ⟪x, A x⟫_ℝ := hquad.symm

private theorem le_finrank_inf {d : ℕ} (L U : Submodule ℝ E)
    (h : finrank ℝ E + d ≤ finrank ℝ L + finrank ℝ U) :
    d ≤ finrank ℝ (L ⊓ U : Submodule ℝ E) := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L U
  have hsup := (L ⊔ U).finrank_le
  omega

private theorem exists_unit_mem_inf (L U : Submodule ℝ E)
    (h : finrank ℝ E < finrank ℝ L + finrank ℝ U) :
    ∃ x : E, x ∈ L ∧ x ∈ U ∧ ‖x‖ = 1 := by
  have hpos := le_finrank_inf (d := 1) L U (by omega)
  obtain ⟨x, hx, hnorm⟩ := exists_unit_of_finrank_pos (L ⊓ U) hpos
  exact ⟨x, hx.1, hx.2, hnorm⟩

omit [FiniteDimensional ℝ E] in
private theorem basis_value_attained (A : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E)
    (values : Fin n → ℝ) (he : ∀ i, A (b i) = values i • b i) (k : Fin n) :
    ⟪b k, A (b k)⟫_ℝ = values k := by
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]

omit [FiniteDimensional ℝ E] in
/-- The spectral spans attain their relevant unit Rayleigh extrema at the shared
basis vector `b k`. -/
theorem eigenspan_rayleigh_extrema (A : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E)
    (values : Fin n → ℝ) (hmono : Monotone values) (he : ∀ i, A (b i) = values i • b i)
    (k : Fin n) :
    IsGreatest (unit_rayleigh_values A (lower_eigenspan b k)) (values k) ∧
    IsLeast (unit_rayleigh_values A (upper_eigenspan b k)) (values k) := by
  have hvlow : values k ∈ unit_rayleigh_values A (lower_eigenspan b k) := by
    rw [← basis_value_attained A b values he k]
    exact unit_rayleigh_value_mem A (Submodule.subset_span ⟨k, Set.self_mem_Iic, rfl⟩) (b.norm_eq_one k)
  have hvupp : values k ∈ unit_rayleigh_values A (upper_eigenspan b k) := by
    rw [← basis_value_attained A b values he k]
    exact unit_rayleigh_value_mem A (Submodule.subset_span ⟨k, Set.self_mem_Ici, rfl⟩) (b.norm_eq_one k)
  have hlow : IsGreatest (unit_rayleigh_values A (lower_eigenspan b k)) (values k) := by
    refine ⟨hvlow, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact lower_eigenspan_rayleigh_le A b values hmono he k hx.1
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hx.2)
  have hupp : IsLeast (unit_rayleigh_values A (upper_eigenspan b k)) (values k) := by
    refine ⟨hvupp, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact le_upper_eigenspan_rayleigh A b values hmono he k hx.1
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hx.2)
  exact ⟨hlow, hupp⟩

/-- The Courant–Fischer extrema over all subspaces of the specified dimensions,
with attainment in the low and high spectral spans of any ordered eigenbasis. -/
theorem courant_fischer_in_eigenbasis (A : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E)
    (values : Fin n → ℝ) (hmono : Monotone values) (he : ∀ i, A (b i) = values i • b i)
    (k : Fin n) :
    IsLeast (subspace_max_rayleigh A '' {L : Submodule ℝ E | finrank ℝ L = k.val + 1}) (values k) ∧
      IsGreatest (subspace_min_rayleigh A '' {L : Submodule ℝ E | finrank ℝ L = n - k.val}) (values k) := by
  obtain ⟨hdlow, hdupp⟩ := eigenspan_dimensions b k
  have hn : finrank ℝ E = n := by rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hklow : 0 < k.val + 1 := by omega
  have hkupp : 0 < n - k.val := by omega
  obtain ⟨hlow, hupp⟩ := eigenspan_rayleigh_extrema A b values hmono he k
  refine ⟨⟨⟨lower_eigenspan b k, hdlow, hlow.csSup_eq⟩, ?_⟩,
    ⟨⟨upper_eigenspan b k, hdupp, hupp.csInf_eq⟩, ?_⟩⟩
  · rintro _ ⟨L, hL, rfl⟩
    change finrank ℝ L = k.val + 1 at hL
    obtain ⟨x, hxL, hxU, hu⟩ := exists_unit_mem_inf L (upper_eigenspan b k) (by omega)
    exact (le_upper_eigenspan_rayleigh A b values hmono he k hxU hu).trans
      ((subspace_rayleigh_extrema A L (hL ▸ hklow)).2.2 (unit_rayleigh_value_mem A hxL hu))
  · rintro _ ⟨L, hL, rfl⟩
    change finrank ℝ L = n - k.val at hL
    obtain ⟨x, hxL, hxU, hu⟩ := exists_unit_mem_inf L (lower_eigenspan b k) (by omega)
    exact ((subspace_rayleigh_extrema A L (hL ▸ hkupp)).1.2 (unit_rayleigh_value_mem A hxL hu)).trans
      (lower_eigenspan_rayleigh_le A b values hmono he k hxU hu)

/-- The actual increasingly ordered eigenvalue is both variational extrema. -/
theorem courant_fischer {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hn : finrank ℝ E = n) (k : Fin n) :
    IsLeast (subspace_max_rayleigh A '' {L : Submodule ℝ E | finrank ℝ L = k.val + 1})
      (ascending_eigenvalue hA hn k) ∧
    IsGreatest (subspace_min_rayleigh A '' {L : Submodule ℝ E | finrank ℝ L = n - k.val})
      (ascending_eigenvalue hA hn k) :=
  courant_fischer_in_eigenbasis A (ascending_eigenbasis hA hn) (ascending_eigenvalue hA hn)
    (ascending_eigenvalue_mono hA hn) (ascending_eigenbasis_apply hA hn) k

/-- Any ascending orthonormal eigenbasis gives the same eigenvalue in each
position, including positions within blocks of repeated eigenvalues. -/
theorem ascending_eigenvalue_eq_of_eigenbasis {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hn : finrank ℝ E = n)
    (b : OrthonormalBasis (Fin n) ℝ E) (values : Fin n → ℝ) (hmono : Monotone values)
    (he : ∀ i, A (b i) = values i • b i) (k : Fin n) : ascending_eigenvalue hA hn k = values k :=
  (courant_fischer hA hn k).1.unique (courant_fischer_in_eigenbasis A b values hmono he k).1

/-- The eigenvalue list counts roots of the characteristic polynomial with
algebraic multiplicity. -/
theorem ascending_eigenvalue_charpoly {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hn : finrank ℝ E = n) :
    A.charpoly = ∏ k, (Polynomial.X - Polynomial.C (ascending_eigenvalue hA hn k)) := by
  let b := ascending_eigenbasis hA hn
  have hd : A.toMatrix b.toBasis b.toBasis = Matrix.diagonal (ascending_eigenvalue hA hn) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (A (b j)) i = _
    rw [ascending_eigenbasis_apply hA hn j]
    by_cases hij : i = j <;> simp [b, hij]
  rw [← LinearMap.charpoly_toMatrix A b.toBasis, hd, Matrix.charpoly_diagonal]

/-- A sufficiently large subspace with every Rayleigh value at most a number
certifies the corresponding upper bound on the ordered eigenvalue. -/
theorem ascending_eigenvalue_le_of_subspace {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (k : Fin n) (L : Submodule ℝ E) (hdim : k.val + 1 ≤ finrank ℝ L)
    {t : ℝ} (hle : ∀ x ∈ L, ‖x‖ = 1 → ⟪x, A x⟫_ℝ ≤ t) : ascending_eigenvalue hA hn k ≤ t := by
  let b := ascending_eigenbasis hA hn
  have hupp := (eigenspan_dimensions b k).2
  obtain ⟨x, hxL, hxU, hx⟩ := exists_unit_mem_inf L (upper_eigenspan b k) (by omega)
  exact (le_upper_eigenspan_rayleigh A b _ (ascending_eigenvalue_mono hA hn)
    (ascending_eigenbasis_apply hA hn) k hxU hx).trans (hle x hxL hx)

/-- A sufficiently large subspace with every Rayleigh value at least a number
certifies the corresponding lower bound on the ordered eigenvalue. -/
theorem le_ascending_eigenvalue_of_subspace {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (k : Fin n) (L : Submodule ℝ E) (hdim : n - k.val ≤ finrank ℝ L)
    {t : ℝ} (hle : ∀ x ∈ L, ‖x‖ = 1 → t ≤ ⟪x, A x⟫_ℝ) : t ≤ ascending_eigenvalue hA hn k := by
  let b := ascending_eigenbasis hA hn
  have hlow := (eigenspan_dimensions b k).1
  obtain ⟨x, hxL, hxU, hx⟩ := exists_unit_mem_inf L (lower_eigenspan b k) (by omega)
  exact (hle x hxL hx).trans (lower_eigenspan_rayleigh_le A b _ (ascending_eigenvalue_mono hA hn)
    (ascending_eigenbasis_apply hA hn) k hxU hx)

/-- The compression to `U` applies the original operator and then projects
orthogonally back to `U`. -/
noncomputable def compression (A : E →ₗ[ℝ] E) (U : Submodule ℝ E) : U →ₗ[ℝ] U :=
  U.orthogonalProjection.toLinearMap ∘ₗ A ∘ₗ U.subtype

/-- Compressing a symmetric operator produces a symmetric operator on the subspace. -/
theorem compression_is_symmetric {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (U : Submodule ℝ E) :
    (compression A U).IsSymmetric := by
  intro x y
  change ⟪U.orthogonalProjection (A x), y⟫_ℝ = ⟪x, U.orthogonalProjection (A y)⟫_ℝ
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_right, Submodule.inner_orthogonalProjection_eq_of_mem_left]
  exact hA _ _

/-- The quadratic form of a compression equals the original form on the subspace. -/
theorem compression_quadratic (A : E →ₗ[ℝ] E) (U : Submodule ℝ E) (x : U) :
    ⟪x, compression A U x⟫_ℝ = ⟪(x : E), A x⟫_ℝ := Submodule.inner_orthogonalProjection_eq_of_mem_left x _

/-- For an invariant subspace, projection has no effect after applying the operator. -/
theorem compression_eq_restrict (A : E →ₗ[ℝ] E) (U : Submodule ℝ E)
    (hU : ∀ x ∈ U, A x ∈ U) : compression A U = A.restrict hU := by
  ext x : 1
  exact U.orthogonalProjection_mem_subspace_eq_self (⟨A x, hU x x.property⟩ : U)

/-- The matrix of the compression is `Qᵀ * A * Q` in orthonormal coordinates,
where `Q` is the rectangular matrix of the subspace inclusion. -/
theorem compression_to_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : E →ₗ[ℝ] E) (U : Submodule ℝ E) (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ U) :
    let Q := U.subtype.toMatrix c.toBasis b.toBasis
    (compression A U).toMatrix c.toBasis c.toBasis = Qᵀ * A.toMatrix b.toBasis b.toBasis * Q := by
  have hP : U.orthogonalProjection.toLinearMap.toMatrix b.toBasis c.toBasis =
      (U.subtype.toMatrix c.toBasis b.toBasis)ᵀ := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply, c.coe_toBasis_repr_apply,
      b.coe_toBasis_repr_apply, c.repr_apply_apply, b.repr_apply_apply]
    change ⟪c i, U.orthogonalProjection (b j)⟫_ℝ = ⟪b j, (c i : E)⟫_ℝ
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_left, real_inner_comm]
  dsimp only [compression]
  rw [LinearMap.toMatrix_comp c.toBasis b.toBasis c.toBasis, hP,
    LinearMap.toMatrix_comp c.toBasis b.toBasis b.toBasis, Matrix.mul_assoc]

/-- Poincaré separation for the actual orthogonal compression to any subspace,
including its smallest and largest possible dimensions. -/
theorem compression_interlacing {m : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (U : Submodule ℝ E) (hm : finrank ℝ U = m) (i : Fin m) :
    let μ := ascending_eigenvalue (compression_is_symmetric hA U) hm i
    let hmn : m ≤ n := by simpa only [hm, hn] using U.finrank_le
    ascending_eigenvalue hA hn ⟨i.val, i.isLt.trans_le hmn⟩ ≤ μ ∧
      μ ≤ ascending_eigenvalue hA hn ⟨i.val + (n - m), by omega⟩ := by
  dsimp only
  let hC := compression_is_symmetric hA U
  let c := ascending_eigenbasis hC hm
  let values := ascending_eigenvalue hC hm
  have hmn : m ≤ n := by simpa only [hm, hn] using U.finrank_le
  obtain ⟨hdlow, hdupp⟩ := eigenspan_dimensions c i
  constructor
  · apply ascending_eigenvalue_le_of_subspace hA hn _ (Submodule.map U.subtype (lower_eigenspan c i))
    · rw [Submodule.finrank_map_subtype_eq, hdlow]
    · rintro _ ⟨x, hx, rfl⟩ hu
      change ⟪(x : E), A x⟫_ℝ ≤ values i
      rw [← compression_quadratic A U x]
      exact lower_eigenspan_rayleigh_le (compression A U) c values (ascending_eigenvalue_mono hC hm)
        (ascending_eigenbasis_apply hC hm) i hx hu
  · apply le_ascending_eigenvalue_of_subspace hA hn _ (Submodule.map U.subtype (upper_eigenspan c i))
    · rw [Submodule.finrank_map_subtype_eq, hdupp]
      change n - (i.val + (n - m)) ≤ m - i.val
      omega
    · rintro _ ⟨x, hx, rfl⟩ hu
      change values i ≤ ⟪(x : E), A x⟫_ℝ
      rw [← compression_quadratic A U x]
      exact le_upper_eigenspan_rayleigh (compression A U) c values (ascending_eigenvalue_mono hC hm)
        (ascending_eigenbasis_apply hC hm) i hx hu

/-- The Weyl lower bound in increasing order at the zero-based position `i+j`. -/
theorem weyl_eigenvalue_lower {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = n) (i j : Fin n) (hij : i.val + j.val < n) :
    ascending_eigenvalue hA hn i + ascending_eigenvalue hB hn j ≤
      ascending_eigenvalue (hA.add hB) hn ⟨i.val + j.val, hij⟩ := by
  let a := ascending_eigenbasis hA hn
  let b := ascending_eigenbasis hB hn
  let L := upper_eigenspan a i
  let U := upper_eigenspan b j
  have hdL := (eigenspan_dimensions a i).2
  have hdU := (eigenspan_dimensions b j).2
  apply le_ascending_eigenvalue_of_subspace (hA.add hB) hn _ (L ⊓ U)
  · change n - (i.val + j.val) ≤ finrank ℝ (L ⊓ U : Submodule ℝ E)
    apply le_finrank_inf L U
    change finrank ℝ E + (n - (i.val + j.val)) ≤
      finrank ℝ (upper_eigenspan a i) + finrank ℝ (upper_eigenspan b j)
    rw [hdL, hdU, hn]
    omega
  · intro x hx hnorm
    rw [LinearMap.add_apply, inner_add_right]
    exact add_le_add (le_upper_eigenspan_rayleigh A a _ (ascending_eigenvalue_mono hA hn)
      (ascending_eigenbasis_apply hA hn) i hx.1 hnorm)
      (le_upper_eigenspan_rayleigh B b _ (ascending_eigenvalue_mono hB hn)
        (ascending_eigenbasis_apply hB hn) j hx.2 hnorm)

/-- The Weyl upper bound in increasing order at the zero-based position `i+j+1-n`. -/
theorem weyl_eigenvalue_upper {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = n) (i j : Fin n) (hij : n ≤ i.val + j.val + 1) :
    ascending_eigenvalue (hA.add hB) hn ⟨i.val + j.val + 1 - n, by omega⟩ ≤
      ascending_eigenvalue hA hn i + ascending_eigenvalue hB hn j := by
  let a := ascending_eigenbasis hA hn
  let b := ascending_eigenbasis hB hn
  let L := lower_eigenspan a i
  let U := lower_eigenspan b j
  have hdL := (eigenspan_dimensions a i).1
  have hdU := (eigenspan_dimensions b j).1
  apply ascending_eigenvalue_le_of_subspace (hA.add hB) hn _ (L ⊓ U)
  · change i.val + j.val + 1 - n + 1 ≤ finrank ℝ (L ⊓ U : Submodule ℝ E)
    apply le_finrank_inf L U
    change finrank ℝ E + (i.val + j.val + 1 - n + 1) ≤
      finrank ℝ (lower_eigenspan a i) + finrank ℝ (lower_eigenspan b j)
    rw [hdL, hdU, hn]
    omega
  · intro x hx hnorm
    rw [LinearMap.add_apply, inner_add_right]
    exact add_le_add (lower_eigenspan_rayleigh_le A a _ (ascending_eigenvalue_mono hA hn)
      (ascending_eigenbasis_apply hA hn) i hx.1 hnorm)
      (lower_eigenspan_rayleigh_le B b _ (ascending_eigenvalue_mono hB hn)
        (ascending_eigenbasis_apply hB hn) j hx.2 hnorm)

/-- The eigenvalue shift at any position lies between the two endpoint
eigenvalues of the added operator. -/
theorem weyl_same_index {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = n) (k : Fin n) :
    ascending_eigenvalue hA hn k + ascending_eigenvalue hB hn ⟨0, by have := k.isLt; omega⟩ ≤
      ascending_eigenvalue (hA.add hB) hn k ∧
    ascending_eigenvalue (hA.add hB) hn k ≤
      ascending_eigenvalue hA hn k + ascending_eigenvalue hB hn ⟨n - 1, by have := k.isLt; omega⟩ := by
  constructor
  · simpa only [Nat.add_zero, Fin.eta] using
      weyl_eigenvalue_lower hA hB hn k ⟨0, by have := k.isLt; omega⟩ (by simpa only [Nat.add_zero] using k.isLt)
  · have h := weyl_eigenvalue_upper hA hB hn k ⟨n - 1, by have := k.isLt; omega⟩ (by change n ≤ k.val + (n - 1) + 1; omega)
    have hk : (⟨k.val + (n - 1) + 1 - n, by omega⟩ : Fin n) = k := Fin.ext (by change k.val + (n - 1) + 1 - n = k.val; omega)
    rwa [hk] at h

private theorem norm_ascending_eigenvalue_le {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (k : Fin n) : |ascending_eigenvalue hA hn k| ≤ ‖A.toContinuousLinearMap‖ := by
  let b := ascending_eigenbasis hA hn
  have h := A.toContinuousLinearMap.le_opNorm (b k)
  change ‖A (b k)‖ ≤ ‖A.toContinuousLinearMap‖ * ‖b k‖ at h
  rw [ascending_eigenbasis_apply hA hn k, norm_smul, b.norm_eq_one, mul_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- The spectral perturbation bound uses the actual operator norm and compares
eigenvalues in the same ordered position. -/
theorem eigenvalue_perturbation_norm {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = n) (k : Fin n) :
    |ascending_eigenvalue (hA.add hB) hn k - ascending_eigenvalue hA hn k| ≤ ‖B.toContinuousLinearMap‖ := by
  obtain ⟨hl, hu⟩ := weyl_same_index hA hB hn k
  have hmin := neg_le_of_abs_le (norm_ascending_eigenvalue_le hB hn ⟨0, by have := k.isLt; omega⟩)
  have hmax := le_of_abs_le (norm_ascending_eigenvalue_le hB hn ⟨n - 1, by have := k.isLt; omega⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The upper shift bound for rank perturbations. The index condition is the
actual existence of the shifted position. -/
theorem rank_eigenvalue_perturbation_upper {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = n) {r : ℕ} (hr : finrank ℝ B.range ≤ r) (k : Fin n) (hk : k.val + r < n) :
    ascending_eigenvalue (hA.add hB) hn k ≤ ascending_eigenvalue hA hn ⟨k.val + r, hk⟩ := by
  let b := ascending_eigenbasis hA hn
  let j : Fin n := ⟨k.val + r, hk⟩
  let L := lower_eigenspan b j
  have hd : finrank ℝ L = k.val + r + 1 := (eigenspan_dimensions b j).1
  have hker := B.finrank_range_add_finrank_ker
  apply ascending_eigenvalue_le_of_subspace (hA.add hB) hn k (L ⊓ B.ker)
  · exact le_finrank_inf L B.ker (by omega)
  · intro x hx hnorm
    have hzero := LinearMap.mem_ker.mp hx.2
    rw [LinearMap.add_apply, hzero, add_zero]
    exact lower_eigenspan_rayleigh_le A b _ (ascending_eigenvalue_mono hA hn)
      (ascending_eigenbasis_apply hA hn) j hx.1 hnorm

/-- The lower shift bound for rank perturbations. -/
theorem rank_eigenvalue_perturbation_lower {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = n) {r : ℕ} (hr : finrank ℝ B.range ≤ r) (k : Fin n) (hk : r ≤ k.val) :
    ascending_eigenvalue hA hn ⟨k.val - r, by omega⟩ ≤ ascending_eigenvalue (hA.add hB) hn k := by
  let b := ascending_eigenbasis hA hn
  let j : Fin n := ⟨k.val - r, by omega⟩
  let L := upper_eigenspan b j
  have hd : finrank ℝ L = n - (k.val - r) := (eigenspan_dimensions b j).2
  have hker := B.finrank_range_add_finrank_ker
  apply le_ascending_eigenvalue_of_subspace (hA.add hB) hn k (L ⊓ B.ker)
  · exact le_finrank_inf L B.ker (by omega)
  · intro x hx hnorm
    have hzero := LinearMap.mem_ker.mp hx.2
    rw [LinearMap.add_apply, hzero, add_zero]
    exact le_upper_eigenspan_rayleigh A b _ (ascending_eigenvalue_mono hA hn)
      (ascending_eigenbasis_apply hA hn) j hx.1 hnorm

/-- Adding a positive semidefinite operator does not decrease any ordered eigenvalue. -/
theorem eigenvalue_add_nonneg {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsPositive)
    (hn : finrank ℝ E = n) (k : Fin n) :
    ascending_eigenvalue hA hn k ≤ ascending_eigenvalue (hA.add hB.isSymmetric) hn k := by
  let i : Fin n := ⟨0, by have := k.isLt; omega⟩
  let b := ascending_eigenbasis hB.isSymmetric hn
  have hnneg := hB.inner_nonneg_right (b i)
  rw [basis_value_attained B b _ (ascending_eigenbasis_apply hB.isSymmetric hn) i] at hnneg
  exact (le_add_of_nonneg_right hnneg).trans (weyl_same_index hA hB.isSymmetric hn k).1

/-- The symmetric operator norm is the maximum absolute eigenvalue. -/
theorem norm_eq_max_abs_ascending_eigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) [Nonempty (Fin n)] :
    ‖A.toContinuousLinearMap‖ = Finset.univ.sup' Finset.univ_nonempty (fun i => |ascending_eigenvalue hA hn i|) := by
  let b := ascending_eigenbasis hA hn
  let values := ascending_eigenvalue hA hn
  let c := Finset.univ.sup' Finset.univ_nonempty (fun i => |values i|)
  have hmax (i : Fin n) : |values i| ≤ c := Finset.le_sup' (fun j => |values j|) (Finset.mem_univ i)
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  have hc : 0 ≤ c := (abs_nonneg _).trans (hmax i₀)
  have hform (x : E) : |⟪x, A x⟫_ℝ| ≤ c * ‖x‖ ^ 2 := by
    obtain ⟨hnorm, hquad⟩ := SpectralTheorem.eigenbasis_quadratic_coordinates A b values
      (ascending_eigenbasis_apply hA hn) x
    rw [hquad, hnorm]
    calc
      |∑ i, values i * (b.repr x i) ^ 2| ≤ ∑ i, |values i * (b.repr x i) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, c * (b.repr x i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (sq_nonneg (b.repr x i))]
        exact mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
      _ = c * ∑ i, (b.repr x i) ^ 2 := (Finset.mul_sum ..).symm
  change ‖A.toContinuousLinearMap‖ = c
  apply le_antisymm
  · have hs : A.toContinuousLinearMap.IsSymmetric := hA
    rw [A.toContinuousLinearMap.norm_eq_iSup_rayleighQuotient hs]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · subst x
      simp only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      exact hc
    · change |⟪A x, x⟫_ℝ / ‖x‖ ^ 2| ≤ c
      rw [real_inner_comm x (A x), abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
      exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (hform x)
  · exact Finset.sup'_le Finset.univ_nonempty _ (fun i _ => norm_ascending_eigenvalue_le hA hn i)

/-- Monotonicity in Löwner order, and the uniform strict shift when the actual
quadratic form of the difference is positive at every nonzero vector. -/
theorem eigenvalue_positive_difference {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hD : (B - A).IsPositive) (hn : finrank ℝ E = n) (hpos : 0 < n) :
    let hB : B.IsSymmetric := (show A + (B - A) = B by abel) ▸ hA.add hD.isSymmetric
    (∀ k, ascending_eigenvalue hA hn k ≤ ascending_eigenvalue hB hn k) ∧
      ((∀ x : E, x ≠ 0 → 0 < ⟪x, (B - A) x⟫_ℝ) →
        ∃ c : ℝ, 0 < c ∧ ∀ k, ascending_eigenvalue hA hn k + c ≤ ascending_eigenvalue hB hn k) := by
  intro hB
  let D := B - A
  let b := ascending_eigenbasis hD.isSymmetric hn
  let a := ascending_eigenbasis hA hn
  let i : Fin n := ⟨0, hpos⟩
  let c := ascending_eigenvalue hD.isSymmetric hn i
  have htop : upper_eigenspan b i = ⊤ := by
    have hs : Set.Ici i = Set.univ := Set.eq_univ_of_forall fun _ => Nat.zero_le _
    rw [upper_eigenspan, hs, Set.image_univ]
    exact b.toBasis.span_eq
  have hcomb (x : E) : ⟪x, A x⟫_ℝ + ⟪x, D x⟫_ℝ = ⟪x, B x⟫_ℝ := by
    change ⟪x, A x⟫_ℝ + ⟪x, (B - A) x⟫_ℝ = ⟪x, B x⟫_ℝ
    rw [LinearMap.sub_apply, inner_sub_right]
    ring
  have hbound (k : Fin n) : ascending_eigenvalue hA hn k + c ≤ ascending_eigenvalue hB hn k := by
    apply le_ascending_eigenvalue_of_subspace hB hn k (upper_eigenspan a k) (eigenspan_dimensions a k).2.ge
    intro x hx hu
    rw [← hcomb x]
    refine add_le_add (le_upper_eigenspan_rayleigh A a _ (ascending_eigenvalue_mono hA hn)
      (ascending_eigenbasis_apply hA hn) k hx hu) ?_
    exact le_upper_eigenspan_rayleigh D b _ (ascending_eigenvalue_mono hD.isSymmetric hn)
      (ascending_eigenbasis_apply hD.isSymmetric hn) i (htop ▸ Submodule.mem_top) hu
  have hcform : ⟪b i, D (b i)⟫_ℝ = c :=
    basis_value_attained D b _ (ascending_eigenbasis_apply hD.isSymmetric hn) i
  constructor
  · have hc := hD.inner_nonneg_right (b i)
    rw [hcform] at hc
    exact fun k => (le_add_of_nonneg_right hc).trans (hbound k)
  · intro hstrict
    have hc := hstrict (b i) (b.toBasis.ne_zero i)
    rw [hcform] at hc
    exact ⟨c, hc, hbound⟩

end MathLibrary.LinearAlgebra.VariationalEigenvalues
