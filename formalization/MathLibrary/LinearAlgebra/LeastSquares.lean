import MathLibrary.LinearAlgebra.SingularValues
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Least squares and the Moore–Penrose inverse -/

namespace MathLibrary.LinearAlgebra.LeastSquares

open LinearMap
open scoped InnerProductSpace BigOperators

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- 最小二乘解. The distance is the inner-product norm in the data space. -/
def IsLeastSquares (A : E →ₗ[ℝ] F) (b : F) (x : E) : Prop :=
  ∀ y, ‖A x - b‖ ≤ ‖A y - b‖

/-- 最近点与全部最小二乘解. The optimal data vector is the orthogonal projection onto
the range. The preimage may contain many parameter vectors. -/
theorem isLeastSquares_iff_fit (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    IsLeastSquares A b x ↔ A x = A.range.starProjection b := by
  have hbelow : BddBelow (Set.range fun y : A.range => ‖b - (y : F)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
  have hx : A x ∈ A.range := ⟨x, rfl⟩
  constructor
  · intro h
    have hmin : ‖b - A x‖ = ⨅ y : A.range, ‖b - (y : F)‖ := by
      apply le_antisymm
      · apply le_ciInf
        intro y
        obtain ⟨z, hz⟩ := y.property
        rw [← hz, norm_sub_rev b (A x), norm_sub_rev b (A z)]
        exact h z
      · exact ciInf_le hbelow ⟨A x, hx⟩
    exact (A.range.eq_starProjection_of_mem_of_inner_eq_zero hx
      ((A.range.norm_eq_iInf_iff_inner_eq_zero hx).mp hmin)).symm
  · intro hx' y
    rw [hx', norm_sub_rev, Submodule.starProjection_minimal, norm_sub_rev (A y) b]
    exact ciInf_le hbelow ⟨A y, ⟨y, rfl⟩⟩

/-- 最近点与全部最小二乘解. A least-squares parameter exists, and its fiber is a translate
of the kernel by any minimizing parameter. -/
theorem leastSquares_fiber (A : E →ₗ[ℝ] F) (b : F) :
    (∃ x, IsLeastSquares A b x) ∧
      (∀ x : E, IsLeastSquares A b x → ‖A x - b‖ = ‖b - A.range.starProjection b‖) ∧
      (∀ x₀, IsLeastSquares A b x₀ →
        {x | IsLeastSquares A b x} = (fun h : E => x₀ + h) '' (A.ker : Set E)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (A.range.orthogonalProjection b).property
    exact ⟨x, (isLeastSquares_iff_fit A b x).mpr hx⟩
  · intro x hx
    rw [(isLeastSquares_iff_fit A b x).mp hx, norm_sub_rev]
  · intro x₀ hx₀
    have hfit := (isLeastSquares_iff_fit A b x₀).mp hx₀
    ext x
    change IsLeastSquares A b x ↔ ∃ h ∈ (A.ker : Set E), x₀ + h = x
    rw [isLeastSquares_iff_fit, ← hfit, ← LinearMap.sub_mem_ker_iff]
    constructor
    · intro hx
      exact ⟨x - x₀, hx, by rw [add_comm x₀, sub_add_cancel]⟩
    · rintro ⟨h, hh, rfl⟩
      simpa using hh

/-- 法方程. The residual is orthogonal to the range exactly at a least-squares solution. -/
theorem isLeastSquares_iff_residual (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    IsLeastSquares A b x ↔ b - A x ∈ A.rangeᗮ := by
  rw [isLeastSquares_iff_fit]
  constructor
  · rintro hx
    rw [hx]
    exact Submodule.sub_starProjection_mem_orthogonal b
  · intro h
    exact (A.range.eq_starProjection_of_mem_orthogonal ⟨x, rfl⟩ h).symm

/-- 法方程. In real Euclidean coordinates the adjoint is the matrix transpose. -/
theorem isLeastSquares_iff_normal [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    IsLeastSquares A b x ↔ A.adjoint (A x) = A.adjoint b := by
  rw [isLeastSquares_iff_residual, A.orthogonal_range, LinearMap.mem_ker, map_sub, sub_eq_zero, eq_comm]

/-- The restricted operator takes the orthogonal complement of its kernel bijectively
onto its range. -/
private noncomputable def kernelComplementEquivRange (A : E →ₗ[ℝ] F) :
    A.kerᗮ ≃ₗ[ℝ] A.range :=
  LinearEquiv.ofBijective (A.rangeRestrict.domRestrict A.kerᗮ) <| by
    constructor
    · intro x y h
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hd : (x : E) - (y : E) ∈ A.ker ⊓ A.kerᗮ :=
        ⟨LinearMap.sub_mem_ker_iff.mpr (congrArg Subtype.val h),
          A.kerᗮ.sub_mem x.property y.property⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hd
      simpa using hd
    · intro y
      obtain ⟨x, hx⟩ := y.property
      refine ⟨A.kerᗮ.orthogonalProjection x, Subtype.ext ?_⟩
      change A (A.kerᗮ.starProjection x) = (y : F)
      have hk : A (A.ker.starProjection x) = 0 :=
        LinearMap.mem_ker.mp (A.ker.orthogonalProjection x).property
      rw [Submodule.starProjection_orthogonal_val, map_sub, hk, sub_zero, hx]

/-- 广义逆. Project the data onto the range and invert the operator on the orthogonal
complement of its kernel. The SVD formula is proved from this canonical construction. -/
noncomputable def moorePenrose (A : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  A.kerᗮ.subtype.comp
    ((kernelComplementEquivRange A).symm.toLinearMap.comp A.range.orthogonalProjection.toLinearMap)

theorem moorePenrose_mem_kernel_orthogonal (A : E →ₗ[ℝ] F) (b : F) :
    moorePenrose A b ∈ A.kerᗮ :=
  ((kernelComplementEquivRange A).symm (A.range.orthogonalProjection b)).property

/-- 最小范数解与投影公式. The left product is the orthogonal projection onto the range. -/
theorem map_moorePenrose (A : E →ₗ[ℝ] F) (b : F) :
    A (moorePenrose A b) = A.range.starProjection b :=
  congrArg Subtype.val ((kernelComplementEquivRange A).apply_symm_apply
    (A.range.orthogonalProjection b))

/-- 最小范数解与投影公式. The right product projects onto the kernel complement. -/
theorem moorePenrose_map (A : E →ₗ[ℝ] F) (x : E) :
    moorePenrose A (A x) = A.kerᗮ.starProjection x := by
  apply congrArg Subtype.val
  change (kernelComplementEquivRange A).symm (A.range.orthogonalProjection (A x)) =
    A.kerᗮ.orthogonalProjection x
  apply (kernelComplementEquivRange A).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change A.range.starProjection (A x) = A (A.kerᗮ.starProjection x)
  have hk : A (A.ker.starProjection x) = 0 :=
    LinearMap.mem_ker.mp (A.ker.orthogonalProjection x).property
  rw [A.range.starProjection_eq_self_iff.mpr ⟨x, rfl⟩,
    Submodule.starProjection_orthogonal_val, map_sub, hk, sub_zero]

/-- The optimal parameter is the unique parameter both fitting the data projection
and lying in the kernel complement. -/
theorem eq_moorePenrose_of_leastSquares_of_orthogonal (A : E →ₗ[ℝ] F) (b : F) {x : E}
    (hx : IsLeastSquares A b x) (hxperp : x ∈ A.kerᗮ) : x = moorePenrose A b := by
  calc
    x = A.kerᗮ.starProjection x := (A.kerᗮ.starProjection_eq_self_iff.mpr hxperp).symm
    _ = moorePenrose A (A x) := (moorePenrose_map A x).symm
    _ = moorePenrose A (A (moorePenrose A b)) := by
      rw [(isLeastSquares_iff_fit A b x).mp hx, map_moorePenrose]
    _ = moorePenrose A b := by
      rw [moorePenrose_map, A.kerᗮ.starProjection_eq_self_iff.mpr
        (moorePenrose_mem_kernel_orthogonal A b)]

/-- 最小范数解与投影公式. Among all least-squares parameters the Moore–Penrose
solution has least norm, with equality exactly at that parameter. -/
theorem moorePenrose_minimum_norm (A : E →ₗ[ℝ] F) (b : F) :
    IsLeastSquares A b (moorePenrose A b) ∧
      ∀ x : E, IsLeastSquares A b x →
        ‖moorePenrose A b‖ ≤ ‖x‖ ∧ (‖x‖ = ‖moorePenrose A b‖ ↔ x = moorePenrose A b) := by
  have hb := map_moorePenrose A b
  refine ⟨(isLeastSquares_iff_fit A b _).mpr hb, fun x hx => ?_⟩
  have hp : A.kerᗮ.starProjection x = moorePenrose A b := by
    rw [← moorePenrose_map, (isLeastSquares_iff_fit A b x).mp hx, ← hb, moorePenrose_map,
      A.kerᗮ.starProjection_eq_self_iff.mpr (moorePenrose_mem_kernel_orthogonal A b)]
  refine ⟨hp ▸ A.kerᗮ.norm_starProjection_apply_le x, ?_⟩
  constructor
  · intro hn
    have hx' : x ∈ A.kerᗮ := (A.kerᗮ.mem_iff_norm_starProjection x).mpr (by rw [hp, hn])
    exact ((A.kerᗮ.starProjection_eq_self_iff.mpr hx').symm).trans hp
  · intro hx'
    rw [hx']

/-- 最小范数解与投影公式. Every optimizer is obtained by adding a projected
kernel direction to the minimum-norm parameter. -/
theorem leastSquares_iff_projected_kernel (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    IsLeastSquares A b x ↔
      ∃ z : E, x = moorePenrose A b + (z - moorePenrose A (A z)) := by
  have hp (z : E) : z - moorePenrose A (A z) = A.ker.starProjection z := by
    rw [moorePenrose_map, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  constructor
  · intro hx
    have hf : x - moorePenrose A b ∈ A.ker := by
      rw [LinearMap.sub_mem_ker_iff, (isLeastSquares_iff_fit A b x).mp hx, map_moorePenrose]
    refine ⟨x - moorePenrose A b, ?_⟩
    rw [hp, A.ker.starProjection_eq_self_iff.mpr hf, add_comm (moorePenrose A b), sub_add_cancel]
  · rintro ⟨z, rfl⟩
    have hz : A (A.ker.starProjection z) = 0 :=
      LinearMap.mem_ker.mp
        (show A.ker.starProjection z ∈ A.ker from (A.ker.orthogonalProjection z).property)
    rw [hp, isLeastSquares_iff_fit, map_add, map_moorePenrose, hz, add_zero]

/-- ch09-ex03. Zero is a least-squares solution exactly when the data are orthogonal
to the range. In this case the set of solutions is the kernel. -/
theorem zero_leastSquares_iff (A : E →ₗ[ℝ] F) (b : F) :
    IsLeastSquares A b 0 ↔ b ∈ A.rangeᗮ ∧ {x | IsLeastSquares A b x} = (A.ker : Set E) := by
  rw [isLeastSquares_iff_residual, map_zero, sub_zero]
  refine ⟨fun hb => ⟨hb, ?_⟩, And.left⟩
  ext x
  change IsLeastSquares A b x ↔ x ∈ A.ker
  rw [isLeastSquares_iff_fit, A.range.starProjection_apply_eq_zero_iff.mpr hb, LinearMap.mem_ker]

/-- ch09-ex03. Even for a single datum, every parameter minimizes the residual if
and only if the original linear map is zero. -/
theorem all_leastSquares_iff (A : E →ₗ[ℝ] F) (b : F) :
    (∀ x, IsLeastSquares A b x) ↔ A = 0 := by
  constructor
  · intro h
    have hker := ((zero_leastSquares_iff A b).mp (h 0)).2
    ext x
    exact LinearMap.mem_ker.mp (show x ∈ (A.ker : Set E) by rw [← hker]; exact h x)
  · rintro rfl x y
    simp


/-- 广义逆 and 最小范数解与投影公式. Any orthonormal singular expansion with positive
singular values gives the same Moore–Penrose map, including the case of an empty expansion.
The paired projection formulas retain exactly the displayed left and right directions. -/
theorem moorePenrose_of_singular_expansion {ι : Type*} [Fintype ι] (A : E →ₗ[ℝ] F)
    (u : ι → F) (v : ι → E) (σ : ι → ℝ) (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hσ : ∀ i, 0 < σ i) (hA : ∀ x : E, A x = ∑ i, (σ i * ⟪v i, x⟫_ℝ) • u i) :
    (∀ b : F, moorePenrose A b = ∑ i, (⟪u i, b⟫_ℝ / σ i) • v i) ∧
      (∀ b : F, A (moorePenrose A b) = ∑ i, ⟪u i, b⟫_ℝ • u i) ∧
      (∀ x : E, moorePenrose A (A x) = ∑ i, ⟪v i, x⟫_ℝ • v i) := by
  have hcoeff (x : E) (i : ι) : ⟪u i, A x⟫_ℝ = σ i * ⟪v i, x⟫_ℝ := by
    rw [hA]
    exact hu.inner_right_fintype _ i
  have hformula (b : F) :
      moorePenrose A b = ∑ i, (⟪u i, b⟫_ℝ / σ i) • v i := by
    let x : E := ∑ i, (⟪u i, b⟫_ℝ / σ i) • v i
    have hx (i : ι) : ⟪v i, x⟫_ℝ = ⟪u i, b⟫_ℝ / σ i := hv.inner_right_fintype _ i
    have hres (i : ι) : ⟪u i, b - A x⟫_ℝ = 0 := by
      rw [inner_sub_right, hcoeff, hx, mul_comm (σ i), div_mul_cancel₀ _ (hσ i).ne', sub_self]
    apply (eq_moorePenrose_of_leastSquares_of_orthogonal A b (x := x) ?_ ?_).symm
    · rw [isLeastSquares_iff_residual]
      intro y hy
      obtain ⟨z, rfl⟩ := hy
      rw [hA z, sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hres i, mul_zero]
    · intro y hy
      have hy₀ := LinearMap.mem_ker.mp hy
      have hyv (i : ι) : ⟪v i, y⟫_ℝ = 0 := by
        have h := hcoeff y i
        rw [hy₀, inner_zero_right] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hσ i).ne'
      change ⟪y, ∑ i, (⟪u i, b⟫_ℝ / σ i) • v i⟫_ℝ = 0
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right, real_inner_comm (v i) y, hyv i, mul_zero]
  refine ⟨hformula, ?_, ?_⟩
  · intro b
    rw [hA (moorePenrose A b)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hformula b, hv.inner_right_fintype, mul_comm (σ i), div_mul_cancel₀ _ (hσ i).ne']
  · intro x
    rw [hformula (A x)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoeff, mul_comm (σ i), mul_div_cancel_right₀ _ (hσ i).ne']

/-- 广义逆. A positive singular expansion exists for every finite-dimensional map,
and its reciprocal expansion is the canonical Moore–Penrose inverse. The index type
is empty at rank zero. -/
theorem exists_moorePenrose_singular_expansion [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) :
    let r := Module.finrank ℝ A.range
    ∃ (right : Fin r → E) (left : Fin r → F),
      Orthonormal ℝ right ∧ Orthonormal ℝ left ∧
      (∀ i : Fin r, 0 < A.singularValues i) ∧
      (∀ x : E, A x = ∑ i : Fin r, (A.singularValues i * ⟪right i, x⟫_ℝ) • left i) ∧
      ∀ b : F, moorePenrose A b = ∑ i : Fin r, (⟪left i, b⟫_ℝ / A.singularValues i) • right i := by
  obtain ⟨right, left, hr, hl, hs, hA⟩ := SingularValues.exists_positive_singular_expansion A
  obtain ⟨hformula, _, _⟩ :=
    moorePenrose_of_singular_expansion A left right (fun i => A.singularValues i) hl hr hs hA
  exact ⟨right, left, hr, hl, hs, hA, hformula⟩

/-- ch09-ex04. For a map of full row rank, the Gram endomorphism of the data space is
invertible, and the Moore–Penrose map applies its inverse followed by the adjoint. -/
theorem moorePenrose_full_range [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F)
    (hA : Function.Surjective A) :
    ∃ g : F ≃ₗ[ℝ] F, g.toLinearMap = A.comp A.adjoint ∧
      moorePenrose A = A.adjoint.comp g.symm.toLinearMap := by
  have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr hA
  let C := A.comp A.adjoint
  have hCr : C.range = ⊤ := A.range_self_comp_adjoint.trans hr
  have hCs : Function.Surjective C := LinearMap.range_eq_top.mp hCr
  have hCi : Function.Injective C := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot_iff_range_eq_top.mpr hCr)
  let g := LinearEquiv.ofBijective C ⟨hCi, hCs⟩
  refine ⟨g, rfl, LinearMap.ext fun b => ?_⟩
  change moorePenrose A b = A.adjoint (g.symm b)
  have hb : A (A.adjoint (g.symm b)) = b := g.apply_symm_apply b
  refine (eq_moorePenrose_of_leastSquares_of_orthogonal A b ?_ ?_).symm
  · rw [isLeastSquares_iff_fit, hb, A.range.starProjection_eq_self_iff.mpr]
    rw [hr]
    trivial
  · rw [A.orthogonal_ker]
    exact ⟨g.symm b, rfl⟩

/-- ch09-ex05. All linear selections of least-squares parameters differ from the
Moore–Penrose map by an arbitrary linear map followed by projection onto the kernel. -/
theorem leastSquares_selector_iff (A : E →ₗ[ℝ] F) (G : F →ₗ[ℝ] E) :
    (∀ b, IsLeastSquares A b (G b)) ↔
      ∃ H : F →ₗ[ℝ] E, G = moorePenrose A + (LinearMap.id - (moorePenrose A).comp A).comp H := by
  constructor
  · intro h
    refine ⟨G - moorePenrose A, LinearMap.ext fun b => ?_⟩
    change G b = moorePenrose A b + ((G b - moorePenrose A b) -
      moorePenrose A (A (G b - moorePenrose A b)))
    rw [map_sub, (isLeastSquares_iff_fit A b (G b)).mp (h b), map_moorePenrose, sub_self,
      map_zero, sub_zero, add_comm, sub_add_cancel]
  · rintro ⟨H, rfl⟩ b
    apply (leastSquares_iff_projected_kernel A b _).mpr
    exact ⟨H b, rfl⟩

/-- For a nonzero rank-one operator the Moore–Penrose inverse interchanges the
input and output directions, with coefficient given by their squared norms. -/
theorem moorePenrose_rank_one (A : E →ₗ[ℝ] F) {u : F} {v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hA : ∀ x, A x = ⟪v, x⟫_ℝ • u) (b : F) :
    moorePenrose A b = (⟪u, b⟫_ℝ / (‖u‖ ^ 2 * ‖v‖ ^ 2)) • v := by
  let c := ⟪u, b⟫_ℝ / (‖u‖ ^ 2 * ‖v‖ ^ 2)
  have hc : (c * ‖v‖ ^ 2) * ‖u‖ ^ 2 = ⟪u, b⟫_ℝ := by
    dsimp [c]
    field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]
  apply (eq_moorePenrose_of_leastSquares_of_orthogonal A b (x := c • v) ?_ ?_).symm
  · rw [isLeastSquares_iff_residual, Submodule.mem_orthogonal]
    rintro y ⟨x, rfl⟩
    have hi : ⟪u, b - A (c • v)⟫_ℝ = 0 := by
      rw [inner_sub_right, hA, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hc, sub_self]
    rw [hA, real_inner_smul_left, hi, mul_zero]
  · rw [Submodule.mem_orthogonal]
    intro x hx
    have hx' : ⟪v, x⟫_ℝ • u = 0 := by
      rw [← hA, LinearMap.mem_ker.mp hx]
    have hi : ⟪v, x⟫_ℝ = 0 := (smul_eq_zero.mp hx').resolve_right hu
    rw [real_inner_smul_right, real_inner_comm v x, hi, mul_zero]

section MatrixCoordinates

open Matrix WithLp

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- 法方程 in the ledger's ordinary column coordinates. The norm in the least-squares
predicate is the Euclidean norm, supplied by the `WithLp` coordinates. -/
theorem matrix_isLeastSquares_iff_normal (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 x) ↔
      Aᵀ *ᵥ (A *ᵥ x) = Aᵀ *ᵥ b := by
  have ha : LinearMap.adjoint (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin Aᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) A).symm
  rw [isLeastSquares_iff_normal, ha]
  change toLp 2 (Aᵀ *ᵥ (A *ᵥ x)) = toLp 2 (Aᵀ *ᵥ b) ↔ _
  exact ⟨congrArg ofLp, congrArg (toLp 2)⟩

/-- The Moore–Penrose inverse expressed as a rectangular matrix in the standard
orthonormal coordinates. -/
noncomputable def moorePenroseMatrix (A : Matrix m n ℝ) : Matrix n m ℝ :=
  Matrix.toEuclideanLin.symm (moorePenrose A.toEuclideanLin)

theorem moorePenroseMatrix_mulVec (A : Matrix m n ℝ) (b : m → ℝ) :
    moorePenroseMatrix A *ᵥ b = (moorePenrose A.toEuclideanLin (toLp 2 b)).ofLp := by
  change (Matrix.toEuclideanLin (moorePenroseMatrix A) (toLp 2 b)).ofLp = _
  rw [moorePenroseMatrix, LinearEquiv.apply_symm_apply]

omit [DecidableEq m] [DecidableEq n] in
private theorem normal_matrix_mulVec_cancel (A : Matrix m n ℝ) (x : n → ℝ) :
    (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ (A *ᵥ x) :=
  (Matrix.mulVec_mulVec _ _ _).symm

private theorem coordinate_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (toLp 2 x : EuclideanSpace ℝ ι)

/-- 三次读数拟合一条直线. The actual normal equations, unique fit, residual,
and squared error in the worked example. -/
theorem three_readings_linear_fit :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, -1; 1, 0; 1, 1]
    let b : Fin 3 → ℝ := ![1, 2, 2]
    let x : Fin 2 → ℝ := ![5 / 3, 1 / 2]
    Aᵀ * A = !![3, 0; 0, 2] ∧ Aᵀ *ᵥ b = ![5, 1] ∧
      (∀ z : Fin 2 → ℝ, IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 z) ↔ z = x) ∧
      A *ᵥ x = ![7 / 6, 5 / 3, 13 / 6] ∧ b - A *ᵥ x = ![-(1 / 6), 1 / 3, -(1 / 6)] ∧
      Aᵀ *ᵥ (b - A *ᵥ x) = 0 ∧
      ‖(toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 / 6 ∧
      ‖(toLp 2 (b - A *ᵥ ![3 / 2, 1 / 2]) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 / 4 := by
  intro A b x
  have htrans : Aᵀ = !![1, 1, 1; -1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hgram : Aᵀ * A = !![3, 0; 0, 2] := by
    rw [htrans]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.cons_val_two]
  have hrhs : Aᵀ *ᵥ b = ![5, 1] := by
    rw [htrans]
    ext i
    fin_cases i <;>
      norm_num [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hsol (z : Fin 2 → ℝ) :
      IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 z) ↔ z = x := by
    rw [matrix_isLeastSquares_iff_normal, ← normal_matrix_mulVec_cancel, hgram, hrhs]
    constructor
    · intro h
      have h₀ := congrFun h (0 : Fin 2)
      have h₁ := congrFun h (1 : Fin 2)
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
      ext i
      fin_cases i <;> dsimp [x] <;> linarith
    · rintro rfl
      ext i
      fin_cases i <;> norm_num [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfit : A *ᵥ x = ![7 / 6, 5 / 3, 13 / 6] := by
    ext i
    fin_cases i <;> norm_num [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_two]
  have hres : b - A *ᵥ x = ![-(1 / 6), 1 / 3, -(1 / 6)] := by
    rw [hfit]
    ext i
    fin_cases i <;> norm_num [b, Pi.sub_apply, Matrix.cons_val_two]
  refine ⟨hgram, hrhs, hsol, hfit, hres, ?_, ?_, ?_⟩
  · rw [hres, htrans]
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · rw [hres, coordinate_norm_sq]
    norm_num [Fin.sum_univ_three, Matrix.cons_val_two]
  · rw [coordinate_norm_sq]
    norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Pi.sub_apply, Matrix.cons_val_two]

/-- ch09-ex01. The specified data have exactly one least-squares parameter.
Its residual is orthogonal to every column and has the requested Euclidean norm. -/
theorem normal_equations_exercise :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 0, 1]
    let b : Fin 3 → ℝ := ![1, 2, 0]
    let x : Fin 2 → ℝ := ![4 / 3, 1 / 3]
    Aᵀ * A = !![2, 1; 1, 2] ∧ Aᵀ *ᵥ b = ![3, 2] ∧
      (∀ z : Fin 2 → ℝ, IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 z) ↔ z = x) ∧
      A *ᵥ x = ![4 / 3, 5 / 3, 1 / 3] ∧ b - A *ᵥ x = ![-(1 / 3), 1 / 3, -(1 / 3)] ∧
      Aᵀ *ᵥ (b - A *ᵥ x) = 0 ∧
      ‖(toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt 3 / 3 := by
  intro A b x
  have htrans : Aᵀ = !![1, 1, 0; 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hgram : Aᵀ * A = !![2, 1; 1, 2] := by
    rw [htrans]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.cons_val_two]
  have hrhs : Aᵀ *ᵥ b = ![3, 2] := by
    rw [htrans]
    ext i
    fin_cases i <;>
      norm_num [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hsol (z : Fin 2 → ℝ) :
      IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 z) ↔ z = x := by
    rw [matrix_isLeastSquares_iff_normal, ← normal_matrix_mulVec_cancel, hgram, hrhs]
    constructor
    · intro h
      have h₀ := congrFun h (0 : Fin 2)
      have h₁ := congrFun h (1 : Fin 2)
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
      ext i
      fin_cases i <;> dsimp [x] <;> linarith
    · rintro rfl
      ext i
      fin_cases i <;> norm_num [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfit : A *ᵥ x = ![4 / 3, 5 / 3, 1 / 3] := by
    ext i
    fin_cases i <;> norm_num [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_two]
  have hres : b - A *ᵥ x = ![-(1 / 3), 1 / 3, -(1 / 3)] := by
    rw [hfit]
    ext i
    fin_cases i <;> norm_num [b, Pi.sub_apply, Matrix.cons_val_two]
  refine ⟨hgram, hrhs, hsol, hfit, hres, ?_, ?_⟩
  · rw [hres, htrans]
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · let residual := (toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin 3))
    have hs : ‖residual‖ ^ 2 = 1 / 3 := by
      change ‖(toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 / 3
      rw [hres, coordinate_norm_sq]
      norm_num [Fin.sum_univ_three, Matrix.cons_val_two]
    have hs' : (Real.sqrt 3 / 3) ^ 2 = 1 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg residual), hs, ← hs', Real.sqrt_sq (by positivity)]

private theorem euclidean_inner_real {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simpa only [star_trivial, dotProduct_comm] using
    (EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) x y)

/-- The concrete pseudoinverse of a real nonzero outer product. -/
theorem moorePenroseMatrix_outer (u : m → ℝ) (v : n → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    moorePenroseMatrix (vecMulVec u v) = ((u ⬝ᵥ u) * (v ⬝ᵥ v))⁻¹ • vecMulVec v u := by
  let U : EuclideanSpace ℝ m := toLp 2 u
  let V : EuclideanSpace ℝ n := toLp 2 v
  have hU : U ≠ 0 := fun h => hu (congrArg ofLp h)
  have hV : V ≠ 0 := fun h => hv (congrArg ofLp h)
  have huNorm : ‖U‖ ^ 2 = u ⬝ᵥ u := by
    rw [← real_inner_self_eq_norm_sq, euclidean_inner_real]
  have hvNorm : ‖V‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, euclidean_inner_real]
  have hA (x : EuclideanSpace ℝ n) : (vecMulVec u v).toEuclideanLin x = ⟪V, x⟫_ℝ • U := by
    rw [euclidean_inner_real]
    change toLp 2 (vecMulVec u v *ᵥ x.ofLp) = (v ⬝ᵥ x.ofLp) • toLp 2 u
    rw [vecMulVec_mulVec, IsCentralScalar.op_smul_eq_smul, WithLp.toLp_smul]
  apply Matrix.mulVec_injective
  funext b
  rw [moorePenroseMatrix_mulVec, moorePenrose_rank_one _ hU hV hA,
    euclidean_inner_real, huNorm, hvNorm, WithLp.ofLp_smul,
    Matrix.smul_mulVec, vecMulVec_mulVec, IsCentralScalar.op_smul_eq_smul, smul_smul]
  change ((u ⬝ᵥ b) / ((u ⬝ᵥ u) * (v ⬝ᵥ v))) • v =
    (((u ⬝ᵥ u) * (v ⬝ᵥ v))⁻¹ * (u ⬝ᵥ b)) • v
  rw [div_eq_mul_inv, mul_comm]

/-- ch09-ex05. An explicit linear selector delivers a least-squares solution for
every datum and can still fail to select the minimum-norm one. -/
theorem selector_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    (∀ y : Fin 2 → ℝ, IsLeastSquares A.toEuclideanLin (toLp 2 y) (toLp 2 (G *ᵥ y))) ∧
      moorePenroseMatrix A = A ∧ G ≠ moorePenroseMatrix A ∧
      G *ᵥ b = ![1, 1] ∧ moorePenroseMatrix A *ᵥ b = ![1, 0] ∧
      ‖(toLp 2 (moorePenroseMatrix A *ᵥ b) : EuclideanSpace ℝ (Fin 2))‖ <
        ‖(toLp 2 (G *ᵥ b) : EuclideanSpace ℝ (Fin 2))‖ := by
  intro A G b
  let e : Fin 2 → ℝ := ![1, 0]
  have he : e ≠ 0 := by intro h; have := congrFun h (0 : Fin 2); norm_num [e] at this
  have hA : vecMulVec e e = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply, A, e]
  have hpinv : moorePenroseMatrix A = A := by
    conv_lhs => rw [← hA, moorePenroseMatrix_outer e e he he, hA]
    simp [dotProduct, e, Fin.sum_univ_two]
  have hg : G *ᵥ b = ![1, 1] := by
    ext i
    fin_cases i <;> norm_num [G, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hb : moorePenroseMatrix A *ᵥ b = ![1, 0] := by
    rw [hpinv]
    ext i
    fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, hpinv, ?_, hg, hb, ?_⟩
  · intro y
    rw [matrix_isLeastSquares_iff_normal]
    ext i
    fin_cases i <;> simp [A, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have hv := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => (M *ᵥ b) 1) h
    change (G *ᵥ b) 1 = (moorePenroseMatrix A *ᵥ b) 1 at hv
    rw [hg, hb] at hv
    norm_num at hv
  · have h1 : ‖(toLp 2 (moorePenroseMatrix A *ᵥ b) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [hb, coordinate_norm_sq]
      norm_num [Fin.sum_univ_two]
    have h2 : ‖(toLp 2 (G *ᵥ b) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [hg, coordinate_norm_sq]
      norm_num [Fin.sum_univ_two]
    nlinarith [norm_nonneg (toLp 2 (moorePenroseMatrix A *ᵥ b) : EuclideanSpace ℝ (Fin 2)),
      norm_nonneg (toLp 2 (G *ᵥ b) : EuclideanSpace ℝ (Fin 2))]


private theorem outer_leastSquares_iff (u : m → ℝ) (v : n → ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (b : m → ℝ) (x : n → ℝ) :
    IsLeastSquares (vecMulVec u v).toEuclideanLin (toLp 2 b) (toLp 2 x) ↔
      v ⬝ᵥ x = (u ⬝ᵥ b) / (u ⬝ᵥ u) := by
  have htranspose : (vecMulVec u v)ᵀ = vecMulVec v u := by
    ext i j
    simp [Matrix.transpose_apply, vecMulVec_apply, mul_comm]
  have hu' : u ⬝ᵥ u ≠ 0 := fun h => hu (dotProduct_self_eq_zero.mp h)
  rw [matrix_isLeastSquares_iff_normal, htranspose]
  simp only [vecMulVec_mulVec, IsCentralScalar.op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  rw [(smul_left_injective ℝ hv).eq_iff, eq_div_iff hu', mul_comm (v ⬝ᵥ x)]

private theorem normalized_outer_dot_self {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : x ≠ 0) :
    let n := Real.sqrt (x ⬝ᵥ x)
    0 < n ∧ ((n⁻¹ • x) ⬝ᵥ (n⁻¹ • x)) = 1 := by
  intro n
  have hpos : 0 < x ⬝ᵥ x := by
    apply lt_of_le_of_ne ?_ (Ne.symm fun h => hx (dotProduct_self_eq_zero.mp h))
    unfold dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hn : 0 < n := Real.sqrt_pos.mpr hpos
  have hs : n ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hpos.le
  refine ⟨hn, ?_⟩
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hs]
  field_simp [hn.ne']

omit [DecidableEq m] [DecidableEq n] in
/-- Normalizing both nonzero factors gives a positive singular coefficient and a
one-term singular expansion. -/
theorem outer_singular_factors (u : m → ℝ) (v : n → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    let a := Real.sqrt (u ⬝ᵥ u)
    let b := Real.sqrt (v ⬝ᵥ v)
    let U := a⁻¹ • u
    let V := b⁻¹ • v
    0 < a * b ∧ U ⬝ᵥ U = 1 ∧ V ⬝ᵥ V = 1 ∧ vecMulVec u v = (a * b) • vecMulVec U V := by
  intro a b U V
  obtain ⟨ha, hU⟩ := normalized_outer_dot_self u hu
  obtain ⟨hb, hV⟩ := normalized_outer_dot_self v hv
  refine ⟨mul_pos ha hb, hU, hV, ?_⟩
  ext i j
  simp only [U, V, vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  field_simp [ha', hb']

/-- 一个不可逆的二阶矩阵. The explicit pseudoinverse, all optimizer parameters,
both projections evaluated at the displayed data and optimal parameter, and the
actual minimum residual of the worked example. -/
theorem singular_fit_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, 2]
    let b : Fin 2 → ℝ := ![3, 1]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    moorePenroseMatrix A = !![1 / 10, 1 / 5; 1 / 10, 1 / 5] ∧
      (∀ x : Fin 2 → ℝ, IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 x) ↔ x 0 + x 1 = 1) ∧
      moorePenroseMatrix A *ᵥ b = p ∧ A *ᵥ p = ![1, 2] ∧ b - A *ᵥ p = ![2, -1] ∧
      ‖(toLp 2 (b - A *ᵥ p) : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 5 ∧
      IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 ![1, 0]) := by
  intro A b p
  let u : Fin 2 → ℝ := ![1, 2]
  let v : Fin 2 → ℝ := ![1, 1]
  have hu : u ≠ 0 := by intro h; have h' := congrFun h (0 : Fin 2); norm_num [u] at h'
  have hv : v ≠ 0 := by intro h; have h' := congrFun h (0 : Fin 2); norm_num [v] at h'
  have hA : A = vecMulVec u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, u, v, vecMulVec_apply]
  have hpinv : moorePenroseMatrix A = !![1 / 10, 1 / 5; 1 / 10, 1 / 5] := by
    rw [hA, moorePenroseMatrix_outer u v hu hv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [u, v, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have hsolve (x : Fin 2 → ℝ) :
      IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 x) ↔ x 0 + x 1 = 1 := by
    rw [hA, outer_leastSquares_iff u v hu hv]
    norm_num [u, v, b, dotProduct, Fin.sum_univ_two]
  have hfit : A *ᵥ p = ![1, 2] := by
    ext i
    fin_cases i <;> norm_num [A, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hres : b - A *ᵥ p = ![2, -1] := by
    rw [hfit]
    ext i
    fin_cases i <;> norm_num [b, Pi.sub_apply]
  refine ⟨hpinv, hsolve, ?_, hfit, hres, ?_, (hsolve _).mpr (by norm_num)⟩
  · rw [hpinv]
    ext i
    fin_cases i <;> norm_num [b, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hres]
    simpa only [Real.norm_eq_abs, sq_abs] using
      (show ‖(toLp 2 (![2, -1] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 5 by
        rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        norm_num [Fin.sum_univ_two])

/-- 欠定但能精确拟合. The concrete row matrix, its inverse on the fitted direction,
and the complete parametric fiber with an orthogonal homogeneous direction. -/
theorem underdetermined_fit_example :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
    let p : Fin 2 → ℝ := ![1, 2]
    moorePenroseMatrix A = !![1 / 5; 2 / 5] ∧
      moorePenroseMatrix A *ᵥ ![5] = p ∧ A *ᵥ p = ![5] ∧
      (∀ x : Fin 2 → ℝ, A *ᵥ x = ![5] ↔ ∃ t : ℝ, x = p + t • ![-2, 1]) ∧
      p ⬝ᵥ ![-2, 1] = 0 := by
  intro A p
  let u : Fin 1 → ℝ := ![1]
  let v : Fin 2 → ℝ := ![1, 2]
  have hu : u ≠ 0 := by intro h; have h' := congrFun h (0 : Fin 1); norm_num [u] at h'
  have hv : v ≠ 0 := by intro h; have h' := congrFun h (0 : Fin 2); norm_num [v] at h'
  have hA : A = vecMulVec u v := by
    ext i j
    fin_cases i; fin_cases j <;> norm_num [A, u, v, vecMulVec_apply]
  have hpinv : moorePenroseMatrix A = !![1 / 5; 2 / 5] := by
    rw [hA, moorePenroseMatrix_outer u v hu hv]
    ext i j
    fin_cases j
    fin_cases i <;>
      norm_num [u, v, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have hlin (x : Fin 2 → ℝ) : A *ᵥ x = ![x 0 + 2 * x 1] := by
    ext i
    fin_cases i; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hpinv, ?_, by rw [hlin]; norm_num [p], ?_, by norm_num [p, dotProduct, Fin.sum_univ_two]⟩
  · rw [hpinv]
    ext i
    fin_cases i <;> norm_num [p, Matrix.mulVec, dotProduct]
  · intro x
    rw [hlin]
    constructor
    · intro h
      have h' : x 0 + 2 * x 1 = 5 := congrFun h 0
      refine ⟨x 1 - 2, ?_⟩
      ext i
      fin_cases i
      · simp [p, Pi.add_apply, smul_eq_mul]
        linarith
      · simp [p, Pi.add_apply, smul_eq_mul]
    · rintro ⟨t, rfl⟩
      ext i
      fin_cases i
      simp [p, Pi.add_apply, smul_eq_mul]
      ring

/-- ch09-ex02. The supplied rank-one problem has the stated pseudoinverse and
complete minimizing fiber. Its optimal residual is exactly one in Euclidean norm. -/
theorem rank_one_exercise :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, -1, 2; 0, 0, 0]
    let b : Fin 2 → ℝ := ![3, -1]
    let p : Fin 3 → ℝ := ![1 / 2, -(1 / 2), 1]
    moorePenroseMatrix A = !![1 / 6, 0; -1 / 6, 0; 1 / 3, 0] ∧
      (∀ x : Fin 3 → ℝ, IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 x) ↔
        ∃ s t : ℝ, x = ![3 + s - 2 * t, s, t]) ∧
      moorePenroseMatrix A *ᵥ b = p ∧ A *ᵥ p = ![3, 0] ∧ b - A *ᵥ p = ![0, -1] ∧
      ‖(toLp 2 (b - A *ᵥ p) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  intro A b p
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 3 → ℝ := ![1, -1, 2]
  have hu : u ≠ 0 := by intro h; have h' := congrFun h (0 : Fin 2); norm_num [u] at h'
  have hv : v ≠ 0 := by intro h; have h' := congrFun h (0 : Fin 3); norm_num [v] at h'
  have hA : A = vecMulVec u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, u, v, vecMulVec_apply, Matrix.cons_val_two]
  have hpinv : moorePenroseMatrix A = !![1 / 6, 0; -1 / 6, 0; 1 / 3, 0] := by
    rw [hA, moorePenroseMatrix_outer u v hu hv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
      [u, v, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.smul_apply,
        vecMulVec_apply, smul_eq_mul, Matrix.cons_val_two]
  have hlin (x : Fin 3 → ℝ) :
      IsLeastSquares A.toEuclideanLin (toLp 2 b) (toLp 2 x) ↔ x 0 - x 1 + 2 * x 2 = 3 := by
    rw [hA, outer_leastSquares_iff u v hu hv]
    norm_num [u, v, b, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_two,
      sub_eq_add_neg]
  have hfit : A *ᵥ p = ![3, 0] := by
    ext i
    fin_cases i <;> norm_num [A, p, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two]
  have hres : b - A *ᵥ p = ![0, -1] := by
    rw [hfit]
    ext i
    fin_cases i <;> norm_num [b, Pi.sub_apply]
  refine ⟨hpinv, ?_, ?_, hfit, hres, ?_⟩
  · intro x
    rw [hlin]
    constructor
    · intro h
      refine ⟨x 1, x 2, ?_⟩
      ext i
      fin_cases i
      · simp
        linarith
      · simp
      · simp
    · rintro ⟨s, t, rfl⟩
      simp [Matrix.cons_val_two]; ring
  · rw [hpinv]
    ext i
    fin_cases i <;> norm_num [b, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_two]
  · rw [hres, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two]


/-- ch09-ex04 in standard matrix coordinates. Full row rank gives an ordinary
inverse for the data Gram matrix, with the stated formula for the pseudoinverse. -/
theorem moorePenroseMatrix_full_row_rank (A : Matrix m n ℝ) (hA : A.rank = Fintype.card m) :
    IsUnit (A * Aᵀ) ∧ moorePenroseMatrix A = Aᵀ * (A * Aᵀ)⁻¹ := by
  have hrank : A.rank = Module.finrank ℝ A.toEuclideanLin.range :=
    A.rank_eq_finrank_range_toLin (PiLp.basisFun 2 ℝ m) (PiLp.basisFun 2 ℝ n)
  have hr : A.toEuclideanLin.range = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [← hrank, hA, finrank_euclideanSpace]
  obtain ⟨g, hg, hmoore⟩ := moorePenrose_full_range A.toEuclideanLin (LinearMap.range_eq_top.mp hr)
  have hadj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) A).symm
  let C := A * Aᵀ
  have hC : C.toEuclideanLin = g.toLinearMap := by
    change (Matrix.toLpLin 2 2) (A * Aᵀ) = g.toLinearMap
    rw [Matrix.toLpLin_mul_same, hg, hadj]
  have hCUnit : IsUnit C := Matrix.mulVec_injective_iff_isUnit.mp <| by
    intro x y h
    have hxy : g (toLp 2 x) = g (toLp 2 y) := by
      change g.toLinearMap (toLp 2 x) = g.toLinearMap (toLp 2 y)
      rw [← hC]
      exact congrArg (toLp 2) h
    exact congrArg ofLp (g.injective hxy)
  have hProd : C.toEuclideanLin.comp (C⁻¹).toEuclideanLin = LinearMap.id := by
    change ((Matrix.toLpLin 2 2) C).comp ((Matrix.toLpLin 2 2) C⁻¹) = LinearMap.id
    rw [← Matrix.toLpLin_mul_same, C.mul_nonsing_inv (C.isUnit_iff_isUnit_det.mp hCUnit),
      Matrix.toLpLin_one]
  have hInv : (C⁻¹).toEuclideanLin = g.symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    apply g.injective
    change g.toLinearMap ((C⁻¹).toEuclideanLin y) = g (g.symm y)
    rw [← hC, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hProd y
  refine ⟨hCUnit, Matrix.toEuclideanLin.injective ?_⟩
  rw [moorePenroseMatrix, LinearEquiv.apply_symm_apply, hmoore, hadj, ← hInv]
  exact (Matrix.toLpLin_mul_same 2 Aᵀ (C⁻¹)).symm

/-- The two projection matrices in the worked example with a singular two-by-two
coefficient matrix. -/
theorem singular_fit_projection_matrices :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, 2]
    A * moorePenroseMatrix A = !![1 / 5, 2 / 5; 2 / 5, 4 / 5] ∧
      moorePenroseMatrix A * A = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  intro A
  have h : moorePenroseMatrix A = !![1 / 10, 1 / 5; 1 / 10, 1 / 5] :=
    singular_fit_example.1
  rw [h]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]

end MatrixCoordinates

end MathLibrary.LinearAlgebra.LeastSquares
