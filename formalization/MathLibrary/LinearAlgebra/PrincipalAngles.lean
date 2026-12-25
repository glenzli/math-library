import MathLibrary.LinearAlgebra.LowRankApproximation
import MathLibrary.LinearAlgebra.SingularValues
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Principal angles for a pair of real subspaces

The restricted orthogonal projection gives the principal cosines. Paired singular directions
produce the common lines and the two-dimensional blocks of the two ambient projections.
-/

namespace MathLibrary.LinearAlgebra.PrincipalAngles

open scoped InnerProductSpace Matrix
open Module

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Orthogonal projection onto the second subspace with domain restricted to the first. -/
noncomputable def restricted_projection (U V : Submodule ℝ H) : U →ₗ[ℝ] V :=
  V.orthogonalProjection.toLinearMap.comp U.subtype

/-- The principal cosine is an actual ordered singular value of the restricted projection. -/
noncomputable def principal_cosine (U V : Submodule ℝ H) (i : Fin (finrank ℝ U)) : ℝ :=
  (restricted_projection U V).singularValues i

/-- The angle in radians corresponding to a principal cosine. -/
noncomputable def principal_angle (U V : Submodule ℝ H) (i : Fin (finrank ℝ U)) : ℝ :=
  Real.arccos (principal_cosine U V i)

private theorem restricted_projection_apply (U V : Submodule ℝ H) (x : U) :
    restricted_projection U V x = V.orthogonalProjection (x : H) := rfl

private theorem restricted_projection_adjoint (U V : Submodule ℝ H) :
    (restricted_projection U V).adjoint = restricted_projection V U := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right (restricted_projection U V) x y,
    restricted_projection_apply, restricted_projection_apply,
    V.inner_orthogonalProjection_eq_of_mem_right, U.inner_orthogonalProjection_eq_of_mem_left]

/-- Each principal cosine belongs to the unit interval, even for unequal subspace dimensions. -/
theorem principal_cosine_mem_unit_interval (U V : Submodule ℝ H) (i : Fin (finrank ℝ U)) :
    principal_cosine U V i ∈ Set.Icc 0 1 := by
  let T := restricted_projection U V
  have hd : 0 < finrank ℝ U := Nat.zero_lt_of_lt i.isLt
  obtain ⟨_, h0⟩ := SingularValues.op_norm_eq_first_singular_value T hd
  obtain ⟨x, hxnorm, hx⟩ := h0.1
  have hle : ‖T x‖ ≤ ‖x‖ := V.norm_orthogonalProjection_apply_le (x : H)
  refine ⟨T.singularValues_nonneg i, ?_⟩
  change T.singularValues i ≤ 1
  calc
    _ ≤ T.singularValues 0 := T.singularValues_antitone (Nat.zero_le _)
    _ = ‖T x‖ := hx.symm
    _ ≤ 1 := hxnorm ▸ hle

/-- The actual ordered cosine list is nonincreasing and the angle list is nondecreasing. -/
theorem principal_cosine_antitone (U V : Submodule ℝ H) : Antitone (principal_cosine U V) :=
  fun _ _ h => (restricted_projection U V).singularValues_antitone h

theorem principal_angle_monotone (U V : Submodule ℝ H) : Monotone (principal_angle U V) :=
  fun _ _ h => Real.antitone_arccos (principal_cosine_antitone U V h)

/-- With the smaller subspace first, full orthonormal bases have a rectangular diagonal
cross Gram matrix. The ambient projections in both directions and the exact Gram spectrum
are those of these same bases. -/
theorem exists_principal_bases (U V : Submodule ℝ H) (hUV : finrank ℝ U ≤ finrank ℝ V) :
    ∃ (u : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U)
      (v : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V),
      (∀ i j, ⟪(u i : H), (v j : H)⟫_ℝ =
        if Fin.castLE hUV i = j then principal_cosine U V i else 0) ∧
      (∀ i, V.starProjection (u i : H) = principal_cosine U V i • (v (Fin.castLE hUV i) : H)) ∧
      ∀ i, (restricted_projection V U) ((restricted_projection U V) (u i)) =
        (principal_cosine U V i ^ 2) • u i := by
  let T := restricted_projection U V
  obtain ⟨u, v, he, hTv⟩ := SingularValues.exists_full_singular_bases T rfl rfl
  have hT i : T (u i) = principal_cosine U V i • v (Fin.castLE hUV i) := by
    simpa only [dif_pos (i.isLt.trans_le hUV)] using hTv i
  refine ⟨u, v, ?_, fun i => congrArg Subtype.val (hT i), ?_⟩
  · intro i j
    calc
      _ = ⟪T (u i), v j⟫_ℝ := (V.inner_orthogonalProjection_eq_of_mem_right (v j) (u i)).symm
      _ = _ := by
        rw [hT i, real_inner_smul_left, orthonormal_iff_ite.mp v.orthonormal]
        split_ifs <;> simp
  · intro i
    rw [← restricted_projection_adjoint U V]
    exact he i

def squared_unit_projection_lengths (U V : Submodule ℝ H) (S : Submodule ℝ U) : Set ℝ :=
  {r | ∃ x ∈ S, ‖x‖ = 1 ∧ ‖V.starProjection (x : H)‖ ^ 2 = r}

private theorem least_squared_projection_length (U V : Submodule ℝ H) (S : Submodule ℝ U)
    {r : ℝ} (hr : IsLeast (LowRankApproximation.unit_image_lengths (restricted_projection U V) S) r) :
    IsLeast (squared_unit_projection_lengths U V S) (r ^ 2) := by
  obtain ⟨x, hxS, hxnorm, hxout⟩ := hr.1
  refine ⟨⟨x, hxS, hxnorm, congrArg (· ^ 2) hxout⟩, ?_⟩
  rintro s ⟨y, hyS, hynorm, rfl⟩
  have hn : 0 ≤ r := hxout ▸ norm_nonneg _
  exact (sq_le_sq₀ hn (norm_nonneg _)).mpr (hr.2 ⟨y, hyS, hynorm, rfl⟩)

/-- Squared principal cosines are the attained max–min of squared orthogonal
projection lengths on unit vectors, with dimensions indexed from one. -/
theorem principal_cosine_sq_is_greatest_least_projection (U V : Submodule ℝ H)
    (i : Fin (finrank ℝ U)) :
    IsGreatest {r | ∃ S : Submodule ℝ U, finrank ℝ S = i.val + 1 ∧
      IsLeast (squared_unit_projection_lengths U V S) r} (principal_cosine U V i ^ 2) := by
  let T := restricted_projection U V
  have h := LowRankApproximation.singular_value_is_greatest_least_unit_image_length T i i.isLt
  obtain ⟨S, hs, hleast⟩ := h.1
  refine ⟨⟨S, hs, least_squared_projection_length U V S hleast⟩, ?_⟩
  rintro r ⟨W, hW, hr⟩
  obtain ⟨b, hb⟩ := LowRankApproximation.exists_least_unit_image_length T W (hW ▸ Nat.succ_pos i.val)
  obtain ⟨x, hx, hxn, hxout⟩ := hb.1
  have hbn : 0 ≤ b := hxout ▸ norm_nonneg _
  have hbc : b ≤ principal_cosine U V i := h.2 ⟨W, hW, hb⟩
  have hrb := hr.unique (least_squared_projection_length U V W hb)
  simpa only [hrb] using (sq_le_sq₀ hbn (T.singularValues_nonneg i)).mpr hbc

/-- The cross Gram matrix in any two orthonormal bases of the subspaces. -/
noncomputable def cross_gram {U V : Submodule ℝ H}
    (u : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U)
    (v : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) :
    Matrix (Fin (finrank ℝ U)) (Fin (finrank ℝ V)) ℝ :=
  fun i j => ⟪(u i : H), (v j : H)⟫_ℝ

private theorem cross_gram_to_euclidean {U V : Submodule ℝ H}
    (u : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U)
    (v : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) :
    (cross_gram u v).toEuclideanLin =
      u.repr.toLinearMap.comp ((restricted_projection V U).comp v.repr.symm.toLinearMap) := by
  apply LinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  funext i
  change ((cross_gram u v) *ᵥ WithLp.ofLp x) i =
    u.repr (restricted_projection V U (v.repr.symm x)) i
  rw [u.repr_apply_apply, restricted_projection_apply, U.inner_orthogonalProjection_eq_of_mem_left,
    ← v.sum_repr_symm]
  simp only [cross_gram, Matrix.mulVec, dotProduct, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, real_inner_smul_right, mul_comm]

/-- The ordered singular values of the actual cross Gram matrix are the principal cosines,
independently of the two coordinate bases. -/
theorem cross_gram_singular_values {U V : Submodule ℝ H} (hUV : finrank ℝ U ≤ finrank ℝ V)
    (u : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U)
    (v : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) (i : Fin (finrank ℝ U)) :
    (cross_gram u v).toEuclideanLin.singularValues i = principal_cosine U V i := by
  let T := restricted_projection V U
  let S := (cross_gram u v).toEuclideanLin
  have hS : S = u.repr.toLinearMap.comp (T.comp v.repr.symm.toLinearMap) :=
    cross_gram_to_euclidean u v
  have hSx (x : V) : S (v.repr x) = u.repr (T x) := by
    rw [hS]
    simp
  have hSy (y : U) : S.adjoint (u.repr y) = v.repr (T.adjoint y) := by
    rw [hS, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
      LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
    simp
  obtain ⟨a,_,ha,_⟩ := SingularValues.exists_full_singular_bases T rfl rfl
  let a' := a.map v.repr
  have ha' (j : Fin (finrank ℝ V)) : (S.adjoint ∘ₗ S) (a' j) =
      (T.singularValues j ^ 2) • a' j := by
    change S.adjoint (S (v.repr (a j))) = _ • v.repr (a j)
    rw [hSx,hSy,← LinearMap.comp_apply,ha,map_smul]
  have hord : Antitone (fun j : Fin (finrank ℝ V) => T.singularValues j ^ 2) :=
    fun j k h => (sq_le_sq₀ (T.singularValues_nonneg k) (T.singularValues_nonneg j)).mpr
      (T.singularValues_antitone h)
  let j := Fin.castLE hUV i
  have hj := SingularValues.singular_values_of_ordered_gram_eigenbasis S a'
    (fun j : Fin (finrank ℝ V) => T.singularValues j ^ 2) hord ha' j
  rw [Real.sqrt_sq (T.singularValues_nonneg j)] at hj
  change S.singularValues j = (restricted_projection U V).singularValues j
  rw [hj, show T = (restricted_projection U V).adjoint from (restricted_projection_adjoint U V).symm,
    LowRankApproximation.singular_value_adjoint]


/-- An ordered pair of principal bases with the rectangular diagonal cross Gram matrix. -/
structure PrincipalBasisPair (U V : Submodule ℝ H) where
  dimension_le : finrank ℝ U ≤ finrank ℝ V
  left : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U
  right : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V
  cross_inner (i : Fin (finrank ℝ U)) (j : Fin (finrank ℝ V)) :
    ⟪(left i : H), (right j : H)⟫_ℝ =
      if Fin.castLE dimension_le i = j then principal_cosine U V i else 0

/-- Principal bases can be chosen including zero singular directions in both spaces. -/
theorem principal_basis_pair_nonempty (U V : Submodule ℝ H) (hUV : finrank ℝ U ≤ finrank ℝ V) :
    Nonempty (PrincipalBasisPair U V) := by
  obtain ⟨u,v,h,_,_⟩ := exists_principal_bases U V hUV
  exact ⟨⟨hUV,u,v,h⟩⟩

namespace PrincipalBasisPair

variable {U V : Submodule ℝ H} (p : PrincipalBasisPair U V)

private theorem left_inner (i j : Fin (finrank ℝ U)) :
    ⟪(p.left i : H), (p.left j : H)⟫_ℝ = if i=j then 1 else 0 := by
  change ⟪p.left i, p.left j⟫_ℝ = _
  exact orthonormal_iff_ite.mp p.left.orthonormal _ _

private theorem right_inner (i j : Fin (finrank ℝ V)) :
    ⟪(p.right i : H), (p.right j : H)⟫_ℝ = if i=j then 1 else 0 := by
  change ⟪p.right i, p.right j⟫_ℝ = _
  exact orthonormal_iff_ite.mp p.right.orthonormal _ _

/-- The projection of each left principal vector onto the second subspace. -/
theorem right_projection (i : Fin (finrank ℝ U)) :
    V.starProjection (p.left i : H) = principal_cosine U V i •
      (p.right (Fin.castLE p.dimension_le i) : H) := by
  have h : V.orthogonalProjection (p.left i : H) = principal_cosine U V i •
      p.right (Fin.castLE p.dimension_le i) := by
    apply p.right.repr.injective
    apply WithLp.ofLp_injective
    funext j
    change p.right.repr (V.orthogonalProjection (p.left i : H)) j =
      p.right.repr (principal_cosine U V i • p.right (Fin.castLE p.dimension_le i)) j
    rw [p.right.repr_apply_apply, p.right.repr_apply_apply,
      V.inner_orthogonalProjection_eq_of_mem_left, real_inner_comm (p.left i : H) (p.right j : H),
      p.cross_inner, real_inner_smul_right, orthonormal_iff_ite.mp p.right.orthonormal]
    by_cases h : Fin.castLE p.dimension_le i = j
    · simp [h]
    · simp [h, Ne.symm h]
  exact congrArg Subtype.val h

/-- The projection of the paired right principal vector onto the first subspace. -/
theorem left_projection (i : Fin (finrank ℝ U)) :
    U.starProjection (p.right (Fin.castLE p.dimension_le i) : H) =
      principal_cosine U V i • (p.left i : H) := by
  have h : U.orthogonalProjection (p.right (Fin.castLE p.dimension_le i) : H) =
      principal_cosine U V i • p.left i := by
    apply p.left.repr.injective
    apply WithLp.ofLp_injective
    funext j
    change p.left.repr (U.orthogonalProjection (p.right (Fin.castLE p.dimension_le i) : H)) j =
      p.left.repr (principal_cosine U V i • p.left i) j
    rw [p.left.repr_apply_apply, p.left.repr_apply_apply, U.inner_orthogonalProjection_eq_of_mem_left,
      p.cross_inner, real_inner_smul_right, orthonormal_iff_ite.mp p.left.orthonormal]
    by_cases h : j=i
    · simp [h]
    · have hn : Fin.castLE p.dimension_le j ≠ Fin.castLE p.dimension_le i := by
        intro he
        exact h (Fin.ext (congrArg (fun k : Fin (finrank ℝ V) => k.val) he))
      simp [h, hn]
  exact congrArg Subtype.val h

/-- Extra right principal vectors are orthogonal to the first subspace. -/
theorem extra_right_left_projection (j : Fin (finrank ℝ V)) (hj : finrank ℝ U ≤ j.val) :
    U.starProjection (p.right j : H) = 0 := by
  have h : U.orthogonalProjection (p.right j : H) = 0 := by
    apply p.left.repr.injective
    apply WithLp.ofLp_injective
    funext i
    change p.left.repr (U.orthogonalProjection (p.right j : H)) i = p.left.repr 0 i
    have hn : Fin.castLE p.dimension_le i ≠ j := by
      intro he
      exact (not_le_of_gt i.isLt) (congrArg Fin.val he ▸ hj)
    rw [p.left.repr_apply_apply, U.inner_orthogonalProjection_eq_of_mem_left, p.cross_inner, if_neg hn]
    simp
  exact congrArg Subtype.val h

/-- A principal cosine equal to one determines a common line. -/
theorem common_line (i : Fin (finrank ℝ U)) (hi : principal_cosine U V i = 1) :
    (p.left i : H) = (p.right (Fin.castLE p.dimension_le i) : H) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  have hl : ‖(p.left i : H)‖ = 1 := p.left.orthonormal.1 i
  have hr : ‖(p.right (Fin.castLE p.dimension_le i) : H)‖ = 1 :=
    p.right.orthonormal.1 _
  rw [norm_sub_sq_real, hl, hr, p.cross_inner, if_pos rfl, hi]
  norm_num

private theorem sine_sq (i : Fin (finrank ℝ U)) :
    Real.sin (principal_angle U V i) ^ 2 = 1 - principal_cosine U V i ^ 2 := by
  unfold principal_angle
  rw [Real.sin_arccos, Real.sq_sqrt]
  obtain ⟨h0,h1⟩ := principal_cosine_mem_unit_interval U V i
  nlinarith [sq_le_sq₀ h0 zero_le_one |>.mpr h1]

private theorem sine_pos (i : Fin (finrank ℝ U)) (hi : principal_cosine U V i < 1) :
    0 < Real.sin (principal_angle U V i) := by
  unfold principal_angle
  rw [Real.sin_arccos]
  have h0 := (principal_cosine_mem_unit_interval U V i).1
  exact Real.sqrt_pos_of_pos (sub_pos.mpr ((sq_lt_sq₀ h0 zero_le_one).mpr hi |>.trans_eq (one_pow 2)))

/-- Normalized component of the paired right vector perpendicular to the first subspace. -/
noncomputable def block_vector (i : Fin (finrank ℝ U)) : H :=
  (Real.sin (principal_angle U V i))⁻¹ •
    ((p.right (Fin.castLE p.dimension_le i) : H) - principal_cosine U V i • (p.left i : H))

/-- The paired right vector in the ordered basis of a non-common block. -/
theorem right_vector_eq_block_expansion (i : Fin (finrank ℝ U))
    (hi : principal_cosine U V i < 1) :
    (p.right (Fin.castLE p.dimension_le i) : H) =
      principal_cosine U V i • (p.left i : H) + Real.sin (principal_angle U V i) • p.block_vector i := by
  unfold block_vector
  rw [smul_smul, mul_inv_cancel₀ (sine_pos i hi).ne', one_smul, add_sub_cancel]

/-- The normalized companion of a left principal vector is orthogonal to the whole first space. -/
theorem block_vector_mem_orthogonal (i : Fin (finrank ℝ U)) : p.block_vector i ∈ Uᗮ := by
  rw [← U.starProjection_apply_eq_zero_iff]
  unfold block_vector
  rw [map_smul, map_sub, map_smul, p.left_projection, U.starProjection_mem_subspace_eq_self,
    sub_self, smul_zero]

/-- Every non-common projection block has the two stated ambient actions on its companion. -/
theorem block_vector_projections (i : Fin (finrank ℝ U)) (hi : principal_cosine U V i < 1) :
    U.starProjection (p.block_vector i) = 0 ∧
      V.starProjection (p.block_vector i) =
        Real.sin (principal_angle U V i) • (p.right (Fin.castLE p.dimension_le i) : H) := by
  refine ⟨U.starProjection_apply_eq_zero_iff.mpr (p.block_vector_mem_orthogonal i), ?_⟩
  let s := Real.sin (principal_angle U V i)
  let c := principal_cosine U V i
  let v : H := p.right (Fin.castLE p.dimension_le i)
  let u : H := p.left i
  change V.starProjection (s⁻¹ • (v - c • u)) = s • v
  have hv : V.starProjection v = v := V.starProjection_mem_subspace_eq_self _
  have hu : V.starProjection u = c • v := p.right_projection i
  have hdiff : v - (c*c) • v = (1-c*c) • v := by
    simpa only [one_smul] using (sub_smul (1 : ℝ) (c*c) v).symm
  rw [map_smul, map_sub, map_smul, hv, hu, smul_smul, hdiff, ← pow_two, ← sine_sq i]
  change s⁻¹ • (s^2 • v) = _
  rw [smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ (sine_pos i hi).ne', one_mul]

/-- Distinct companions are orthogonal and every non-common companion has unit norm. -/
theorem block_vector_inner (i j : Fin (finrank ℝ U))
    (hi : principal_cosine U V i < 1) (hj : principal_cosine U V j < 1) :
    ⟪p.block_vector i, p.block_vector j⟫_ℝ = if i=j then 1 else 0 := by
  by_cases he : i=j
  · subst j
    let c := principal_cosine U V i
    let s := Real.sin (principal_angle U V i)
    let u : H := p.left i
    let v : H := p.right (Fin.castLE p.dimension_le i)
    have hs : s ≠ 0 := (sine_pos i hi).ne'
    have hv : ⟪v,v⟫_ℝ = 1 := (p.right_inner _ _).trans (if_pos rfl)
    have hu : ⟪u,u⟫_ℝ = 1 := (p.left_inner _ _).trans (if_pos rfl)
    have huv : ⟪u,v⟫_ℝ = c := by simp [u,v,c,p.cross_inner]
    have hvu : ⟪v,u⟫_ℝ = c := (real_inner_comm u v).trans huv
    change ⟪s⁻¹ • (v - c • u), s⁻¹ • (v - c • u)⟫_ℝ = _
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hv, hu, huv, hvu]
    calc
      _ = s⁻¹ * s⁻¹ * (1 - c^2) := by ring
      _ = 1 := by
        rw [← sine_sq i]
        change s⁻¹ * s⁻¹ * s^2 = 1
        rw [← pow_two, ← mul_pow, inv_mul_cancel₀ hs, one_pow]
  · have hn : Fin.castLE p.dimension_le i ≠ Fin.castLE p.dimension_le j := by
      intro h
      exact he (Fin.ext (congrArg (fun k : Fin (finrank ℝ V) => k.val) h))
    have hcross : ⟪(p.right (Fin.castLE p.dimension_le i) : H), (p.left j : H)⟫_ℝ = 0 := by
      rw [real_inner_comm (p.left j : H) (p.right (Fin.castLE p.dimension_le i) : H),
        p.cross_inner, if_neg (Ne.symm hn)]
    unfold block_vector
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hcross, p.cross_inner, p.left_inner, p.right_inner, if_neg he, if_neg hn,
      mul_zero, sub_zero]

/-- The two columns of each actual projection in the ordered orthonormal block. -/
theorem projection_block_actions (i : Fin (finrank ℝ U)) (hi : principal_cosine U V i < 1) :
    let u : H := p.left i
    let w := p.block_vector i
    let c := principal_cosine U V i
    let s := Real.sin (principal_angle U V i)
    U.starProjection u = u ∧ U.starProjection w = 0 ∧
      V.starProjection u = c^2 • u + (c*s) • w ∧
      V.starProjection w = (c*s) • u + s^2 • w := by
  intro u w c s
  refine ⟨U.starProjection_mem_subspace_eq_self (p.left i), (p.block_vector_projections i hi).1, ?_, ?_⟩
  · change V.starProjection (p.left i : H) = _
    rw [p.right_projection, p.right_vector_eq_block_expansion i hi]
    change c • (c • u + s • w) = _
    rw [smul_add, smul_smul, smul_smul, pow_two]
  · change V.starProjection (p.block_vector i) = _
    rw [(p.block_vector_projections i hi).2, p.right_vector_eq_block_expansion i hi]
    change s • (c • u + s • w) = _
    rw [smul_add, smul_smul, smul_smul, pow_two, mul_comm s c]

/-- The difference of the two coordinate projection matrices in a non-common
principal block has eigenvalues the positive and negative sine of its angle. -/
theorem projection_block_difference_charpoly (i : Fin (finrank ℝ U)) :
    let c := principal_cosine U V i
    let s := Real.sin (principal_angle U V i)
    (!![s^2, -(c*s); -(c*s), -s^2] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C s) * (Polynomial.X + Polynomial.C s) := by
  intro c s
  have hs : s^2 + c^2 = 1 := by
    change Real.sin (principal_angle U V i)^2 + principal_cosine U V i^2 = 1
    rw [sine_sq,sub_add_cancel]
  have ht : (!![s^2,-(c*s);-(c*s),-s^2] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
    simp [Matrix.trace,Fin.sum_univ_two]
  have hd : (!![s^2,-(c*s);-(c*s),-s^2] : Matrix (Fin 2) (Fin 2) ℝ).det = -(s^2) := by
    rw [Matrix.det_fin_two]
    change s^2 * -s^2 - (-(c*s)) * (-(c*s)) = -(s^2)
    calc
      _ = -(s^2) * (s^2 + c^2) := by ring
      _ = _ := by rw [hs,mul_one]
  have hc : Polynomial.C (s^2) = (Polynomial.C s)^2 :=
    (Polynomial.C : ℝ →+* Polynomial ℝ).map_pow s 2
  rw [Matrix.charpoly_fin_two,ht,hd,map_zero,zero_mul,sub_zero,map_neg,hc]
  ring

private theorem left_block_orthogonal (i j : Fin (finrank ℝ U)) :
    ⟪(p.left i : H), p.block_vector j⟫_ℝ = 0 :=
  (U.mem_orthogonal _).mp (p.block_vector_mem_orthogonal j) _ (p.left i).prop

private theorem left_extra_orthogonal (i : Fin (finrank ℝ U)) (j : Fin (finrank ℝ V))
    (hj : finrank ℝ U ≤ j.val) : ⟪(p.left i : H), (p.right j : H)⟫_ℝ = 0 := by
  have hn : Fin.castLE p.dimension_le i ≠ j := by
    intro he
    exact (not_le_of_gt i.isLt) (congrArg Fin.val he ▸ hj)
  rw [p.cross_inner, if_neg hn]

private theorem block_extra_orthogonal (i : Fin (finrank ℝ U)) (j : Fin (finrank ℝ V))
    (hj : finrank ℝ U ≤ j.val) : ⟪p.block_vector i, (p.right j : H)⟫_ℝ = 0 := by
  have hn : Fin.castLE p.dimension_le i ≠ j := by
    intro he
    exact (not_le_of_gt i.isLt) (congrArg Fin.val he ▸ hj)
  unfold block_vector
  rw [real_inner_smul_left, inner_sub_left, p.right_inner, if_neg hn, real_inner_smul_left,
    p.left_extra_orthogonal _ _ hj]
  ring

/-- Indices of the left directions, the non-common companions and the unpaired right directions. -/
abbrev BlockIndex :=
  Fin (finrank ℝ U) ⊕ ({i : Fin (finrank ℝ U) // principal_cosine U V i < 1} ⊕
    {j : Fin (finrank ℝ V) // finrank ℝ U ≤ j.val})

/-- The frame on the sum of the two subspaces ordered by its projection blocks. -/
noncomputable def block_frame : BlockIndex (U := U) (V := V) → H
  | .inl i => p.left i
  | .inr (.inl i) => p.block_vector i
  | .inr (.inr j) => p.right j

/-- The full listed frame is orthonormal, including right-only and zero-cosine directions. -/
theorem block_frame_orthonormal : Orthonormal ℝ p.block_frame := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro (i | (i | i)) (j | (j | j))
  · simpa only [block_frame, Sum.inl.injEq] using p.left_inner i j
  · simpa only [block_frame, Sum.inl_ne_inr, if_false] using p.left_block_orthogonal i j
  · simpa only [block_frame, Sum.inl_ne_inr, if_false] using p.left_extra_orthogonal i j j.prop
  · simpa only [block_frame, Sum.inr_ne_inl, if_false, real_inner_comm (p.block_vector i)] using
      p.left_block_orthogonal j i
  · simpa only [block_frame, Sum.inr.injEq, Sum.inl.injEq, Subtype.coe_inj] using
      p.block_vector_inner i j i.prop j.prop
  · simpa only [block_frame, Sum.inr.injEq, Sum.inl_ne_inr, if_false] using
      p.block_extra_orthogonal i j j.prop
  · simpa only [block_frame, Sum.inr_ne_inl, if_false, real_inner_comm (p.right i : H)] using
      p.left_extra_orthogonal j i i.prop
  · simpa only [block_frame, Sum.inr.injEq, Sum.inr_ne_inl, if_false, real_inner_comm (p.right i : H)] using
      p.block_extra_orthogonal j i i.prop
  · simpa only [block_frame, Sum.inr.injEq, Subtype.coe_inj] using p.right_inner i j

omit [FiniteDimensional ℝ H] in
private theorem span_coe_basis {ι : Type*} [Fintype ι] {W : Submodule ℝ H}
    (b : OrthonormalBasis ι ℝ W) : Submodule.span ℝ (Set.range fun i => (b i : H)) = W := by
  have h : Set.range (fun i => (b i : H)) = W.subtype '' Set.range b :=
    Set.range_comp W.subtype b
  rw [h, ← Submodule.map_span]
  change Submodule.map W.subtype (Submodule.span ℝ (Set.range b.toBasis)) = W
  rw [b.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The listed common lines, two-dimensional blocks and unpaired right lines
account for the whole sum of the two subspaces. -/
theorem block_frame_span : Submodule.span ℝ (Set.range p.block_frame) = U ⊔ V := by
  let W := Submodule.span ℝ (Set.range p.block_frame)
  change W = U ⊔ V
  have hU : U ≤ U ⊔ V := le_sup_left
  have hV : V ≤ U ⊔ V := le_sup_right
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ ?_)
  · rintro _ ⟨i | (i | i), rfl⟩
    · exact hU (p.left i).prop
    · exact (U ⊔ V).smul_mem _ ((U ⊔ V).sub_mem (hV (p.right _).prop)
        ((U ⊔ V).smul_mem _ (hU (p.left i).prop)))
    · exact hV (p.right i).prop
  · rw [← span_coe_basis p.left]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  · rw [← span_coe_basis p.right]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val < finrank ℝ U
    · let i := Fin.castLT j hj
      have he : Fin.castLE p.dimension_le i = j := Fin.ext rfl
      rw [← he]
      change (p.right (Fin.castLE p.dimension_le i) : H) ∈ W
      have hu : (p.left i : H) ∈ W := Submodule.subset_span ⟨Sum.inl i, rfl⟩
      have hc := (principal_cosine_mem_unit_interval U V i).2
      rcases lt_or_eq_of_le hc with hlt | heq
      · rw [p.right_vector_eq_block_expansion i hlt]
        refine W.add_mem (W.smul_mem _ hu) (W.smul_mem _ ?_)
        exact Submodule.subset_span ⟨Sum.inr (Sum.inl ⟨i,hlt⟩), rfl⟩
      · rwa [← p.common_line i heq]
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inr ⟨j, le_of_not_gt hj⟩), rfl⟩

/-- The two projections vanish on the orthogonal complement of the listed blocks. -/
theorem common_orthogonal_projection_zero (x : H)
    (hx : x ∈ (Submodule.span ℝ (Set.range p.block_frame))ᗮ) :
    U.starProjection x = 0 ∧ V.starProjection x = 0 := by
  rw [p.block_frame_span] at hx
  exact ⟨U.starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le le_sup_left hx),
    V.starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le le_sup_right hx)⟩

/-- The actual difference of the two ambient orthogonal projections. -/
noncomputable def projection_difference (U V : Submodule ℝ H) : H →L[ℝ] H :=
  U.starProjection - V.starProjection

private theorem projection_difference_symmetric :
    (projection_difference U V).toLinearMap.IsSymmetric :=
  U.starProjection_isSymmetric.sub V.starProjection_isSymmetric

private theorem projection_difference_left_right (i : Fin (finrank ℝ U))
    (hi : principal_cosine U V i < 1) :
    let D := projection_difference U V
    let u : H := p.left i
    let w := p.block_vector i
    let c := principal_cosine U V i
    let s := Real.sin (principal_angle U V i)
    D u = s^2 • u - (c*s) • w ∧ D w = -(c*s) • u - s^2 • w := by
  intro D u w c s
  obtain ⟨hUu,hUw,hVu,hVw⟩ := p.projection_block_actions i hi
  have hs : (s^2 : ℝ) = 1-c^2 := sine_sq i
  refine ⟨?_, ?_⟩
  · change U.starProjection u - V.starProjection u = _
    rw [hUu,hVu,hs,sub_smul,one_smul]
    abel
  · change U.starProjection w - V.starProjection w = _
    rw [hUw,hVw,neg_smul]
    abel

private theorem projection_difference_sq_block (i : Fin (finrank ℝ U))
    (hi : principal_cosine U V i < 1) :
    let D := projection_difference U V
    let u : H := p.left i
    let w := p.block_vector i
    let s := Real.sin (principal_angle U V i)
    D (D u) = s^2 • u ∧ D (D w) = s^2 • w := by
  intro D u w s
  let c := principal_cosine U V i
  have hs : (s^2 : ℝ) + c^2 = 1 := by
    change Real.sin (principal_angle U V i)^2 + principal_cosine U V i^2 = _
    rw [sine_sq, sub_add_cancel]
  have hu : D u = s^2 • u - (c*s) • w := (p.projection_difference_left_right i hi).1
  have hw : D w = -(c*s) • u - s^2 • w := (p.projection_difference_left_right i hi).2
  constructor
  · rw [hu, map_sub, map_smul, map_smul, hu, hw]
    calc
      _ = (s^2 * (s^2 + c^2)) • u := by module
      _ = _ := by rw [hs, mul_one]
  · rw [hw, map_sub, map_smul, map_smul, hu, hw]
    calc
      _ = (s^2 * (s^2 + c^2)) • w := by module
      _ = _ := by rw [hs, mul_one]

/-- Squared projection difference on each of the stated directions. Common directions
have eigenvalue zero and unpaired directions have eigenvalue one. -/
theorem projection_difference_sq_on_frame (i : BlockIndex (U := U) (V := V)) :
    let D := projection_difference U V
    D (D (p.block_frame i)) =
      (match i with
       | .inl j => Real.sin (principal_angle U V j)^2
       | .inr (.inl j) => Real.sin (principal_angle U V j)^2
       | .inr (.inr _) => 1) • p.block_frame i := by
  intro D
  rcases i with i | (i | i)
  · change D (D (p.left i : H)) = Real.sin (principal_angle U V i)^2 • (p.left i : H)
    rcases lt_or_eq_of_le (principal_cosine_mem_unit_interval U V i).2 with hi | hi
    · exact (p.projection_difference_sq_block i hi).1
    · have hD : D (p.left i : H) = 0 := by
        change U.starProjection (p.left i : H) - V.starProjection (p.left i : H) = _
        rw [U.starProjection_mem_subspace_eq_self, p.right_projection i, hi, one_smul,
          p.common_line i hi, sub_self]
      rw [hD,map_zero,sine_sq,hi,one_pow,sub_self,zero_smul]
  · exact (p.projection_difference_sq_block i i.prop).2
  · change D (D (p.right i : H)) = (1 : ℝ) • (p.right i : H)
    have hD : D (p.right i : H) = -(p.right i : H) := by
      change U.starProjection (p.right i : H) - V.starProjection (p.right i : H) = _
      rw [p.extra_right_left_projection i i.prop, V.starProjection_mem_subspace_eq_self, zero_sub]
    rw [hD,map_neg,hD,neg_neg,one_smul]

private noncomputable def squared_block_value : BlockIndex (U := U) (V := V) → ℝ
  | .inl i => Real.sin (principal_angle U V i)^2
  | .inr (.inl i) => Real.sin (principal_angle U V i)^2
  | .inr (.inr _) => 1

private theorem projection_difference_eq_zero_of_orthogonal (x : H)
    (hx : x ∈ (Submodule.span ℝ (Set.range p.block_frame))ᗮ) :
    projection_difference U V x = 0 := by
  obtain ⟨hu,hv⟩ := p.common_orthogonal_projection_zero x hx
  change U.starProjection x - V.starProjection x = 0
  rw [hu,hv,sub_zero]

private theorem projection_difference_norm_sq (x : H) :
    ‖projection_difference U V x‖^2 =
      ⟪x, projection_difference U V (projection_difference U V x)⟫_ℝ := by
  let D := projection_difference U V
  change ‖D x‖^2 = ⟪x,D (D x)⟫_ℝ
  have hsym : D.toLinearMap.IsSymmetric := projection_difference_symmetric
  calc
    ‖D x‖^2 = ⟪D x,D x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x,D (D x)⟫_ℝ := hsym x (D x)

private theorem projection_difference_norm_frame (i : BlockIndex (U := U) (V := V)) :
    ‖projection_difference U V (p.block_frame i)‖^2 = squared_block_value i := by
  rw [projection_difference_norm_sq, p.projection_difference_sq_on_frame]
  change ⟪p.block_frame i, squared_block_value i • p.block_frame i⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, p.block_frame_orthonormal.1 i, one_pow, mul_one]

private theorem exists_block_frame_extension :
    ∃ (J : Finset H) (b : OrthonormalBasis J ℝ H) (e : BlockIndex (U := U) (V := V) ↪ J),
      (∀ i, b (e i) = p.block_frame i) ∧
      ∀ j, j ∉ Set.range e → b j ∈ (Submodule.span ℝ (Set.range p.block_frame))ᗮ := by
  classical
  have hinj := p.block_frame_orthonormal.linearIndependent.injective
  have horth := (orthonormal_subtype_range hinj).2 p.block_frame_orthonormal
  obtain ⟨J,b,hJ,hb⟩ := horth.exists_orthonormalBasis_extension
  let e : BlockIndex (U := U) (V := V) ↪ J :=
    ⟨fun i => ⟨p.block_frame i, hJ ⟨i,rfl⟩⟩, fun _ _ he => hinj (congrArg Subtype.val he)⟩
  have he (i) : b (e i) = p.block_frame i := congrFun hb (e i)
  refine ⟨J,b,e,he,?_⟩
  intro j hj
  have hspan : Submodule.span ℝ (Set.range p.block_frame) ≤
      (innerSL ℝ (b j)).toLinearMap.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change ⟪b j, p.block_frame i⟫_ℝ = 0
    rw [← he i, orthonormal_iff_ite.mp b.orthonormal, if_neg]
    exact fun hj' => hj ⟨i,hj'.symm⟩
  exact (Submodule.mem_orthogonal' _ _).mpr (fun x hx => hspan hx)

include p in
private theorem projection_difference_op_norm_le_of_blocks {L : ℝ} (hL : 0 ≤ L)
    (hbnd : ∀ i : BlockIndex (U := U) (V := V), squared_block_value i ≤ L^2) :
    ‖projection_difference U V‖ ≤ L := by
  classical
  let D := projection_difference U V
  obtain ⟨J,b,e,he,hperp⟩ := p.exists_block_frame_extension
  have hex (j : J) : ∃ c : ℝ, c ≤ L^2 ∧ D (D (b j)) = c • b j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨squared_block_value i, hbnd i, he i ▸ p.projection_difference_sq_on_frame i⟩
    · refine ⟨0,sq_nonneg L,?_⟩
      rw [p.projection_difference_eq_zero_of_orthogonal _ (hperp j hj), map_zero, zero_smul]
  choose c hcl hc using hex
  refine D.opNorm_le_bound hL ?_
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  have hD2 : D (D x) = ∑ j, (c j * ⟪b j,x⟫_ℝ) • b j := by
    calc
      _ = D (D (∑ j, ⟪b j,x⟫_ℝ • b j)) :=
        congrArg (fun y => D (D y)) (b.sum_repr' x).symm
      _ = _ := by simp only [map_sum, map_smul, hc, smul_smul, mul_comm]
  rw [projection_difference_norm_sq, hD2, inner_sum, mul_pow]
  have hParseval : (∑ j, ⟪b j,x⟫_ℝ ^ 2) = ‖x‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right x
  calc
    _ = ∑ j, c j * ⟪b j,x⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [real_inner_smul_right, real_inner_comm (b j) x, pow_two, mul_assoc]
    _ ≤ ∑ j, L^2 * ⟪b j,x⟫_ℝ ^ 2 :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcl j) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum,hParseval]

include p in
private theorem projection_difference_block_norm_le (i : BlockIndex (U := U) (V := V)) :
    squared_block_value i ≤ ‖projection_difference U V‖^2 := by
  have h := (projection_difference U V).le_opNorm (p.block_frame i)
  rw [p.block_frame_orthonormal.1 i, mul_one] at h
  rw [← p.projection_difference_norm_frame i]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h

private theorem principal_sine_nonneg (i : Fin (finrank ℝ U)) :
    0 ≤ Real.sin (principal_angle U V i) := by
  unfold principal_angle
  rw [Real.sin_arccos]
  exact Real.sqrt_nonneg _

include p in
/-- In equal positive dimensions, the actual norm is the maximum sine of the principal angles. -/
theorem projection_gap_equal_dimensions (hU : 0 < finrank ℝ U) (h : finrank ℝ U = finrank ℝ V) :
    IsGreatest (Set.range (fun i : Fin (finrank ℝ U) => Real.sin (principal_angle U V i)))
      ‖projection_difference U V‖ := by
  let f (i : Fin (finrank ℝ U)) := Real.sin (principal_angle U V i)
  have hne : (Finset.univ : Finset (Fin (finrank ℝ U))).Nonempty :=
    ⟨⟨0,hU⟩, Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f hne
  have hle (j : Fin (finrank ℝ U)) : f j ≤ f i := hi j (Finset.mem_univ _)
  have hn : 0 ≤ f i := principal_sine_nonneg i
  have hUpper : ‖projection_difference U V‖ ≤ f i := by
    refine p.projection_difference_op_norm_le_of_blocks hn ?_
    rintro (j | (j | j))
    · change f j^2 ≤ f i^2
      exact (sq_le_sq₀ (principal_sine_nonneg j) hn).mpr (hle j)
    · change f j.val^2 ≤ f i^2
      exact (sq_le_sq₀ (principal_sine_nonneg j.val) hn).mpr (hle j.val)
    · exact ((not_le_of_gt (j.val.isLt.trans_eq h.symm)) j.prop).elim
  have hLower : f i ≤ ‖projection_difference U V‖ :=
    (sq_le_sq₀ hn (norm_nonneg _)).mp (p.projection_difference_block_norm_le (Sum.inl i))
  have he := le_antisymm hUpper hLower
  refine ⟨⟨i,he.symm⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  change f j ≤ ‖projection_difference U V‖
  rw [he]
  exact hle j

include p in
/-- One excess right direction attains norm one, regardless of the shared principal angles. -/
theorem projection_gap_more_right_dimensions (h : finrank ℝ U < finrank ℝ V) :
    ‖projection_difference U V‖ = 1 := by
  have hbound (i : Fin (finrank ℝ U)) : Real.sin (principal_angle U V i)^2 ≤ 1^2 := by
    rw [sine_sq,one_pow]
    exact sub_le_self _ (sq_nonneg _)
  refine le_antisymm (p.projection_difference_op_norm_le_of_blocks zero_le_one ?_) ?_
  · rintro (i | (i | i))
    · exact hbound i
    · exact hbound i
    · change 1 ≤ (1 : ℝ)^2
      norm_num
  · let i : {j : Fin (finrank ℝ V) // finrank ℝ U ≤ j.val} := ⟨⟨finrank ℝ U,h⟩,le_rfl⟩
    apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    simpa only [one_pow] using p.projection_difference_block_norm_le (Sum.inr (Sum.inr i))

include p in
private theorem projection_gap_frobenius_blocks :
    LowRankApproximation.frobenius_sq (projection_difference U V).toLinearMap =
      ∑ i : BlockIndex (U := U) (V := V), squared_block_value i := by
  classical
  let D := projection_difference U V
  obtain ⟨J,b,e,he,hperp⟩ := p.exists_block_frame_extension
  unfold LowRankApproximation.frobenius_sq
  rw [LowRankApproximation.sum_singular_value_sq_eq_sum_image_norm_sq _ b]
  change (∑ j : J, ‖D (b j)‖ ^ 2) = _
  calc
    _ = ∑ j ∈ Finset.univ.map e, ‖D (b j)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hj' : j ∉ Set.range e := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [p.projection_difference_eq_zero_of_orthogonal _ (hperp j hj'), norm_zero, zero_pow (by decide)]
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [he, p.projection_difference_norm_frame]

include p in
private theorem card_extra_right :
    Fintype.card {j : Fin (finrank ℝ V) // finrank ℝ U ≤ j.val} =
      finrank ℝ V - finrank ℝ U := by
  have hl := p.dimension_le
  let e : {j : Fin (finrank ℝ V) // finrank ℝ U ≤ j.val} ≃ Fin (finrank ℝ V - finrank ℝ U) :=
    { toFun j := ⟨j.val.val - finrank ℝ U, by have := j.val.isLt; have := j.prop; omega⟩
      invFun i := ⟨⟨i.val + finrank ℝ U, by have := i.isLt; omega⟩,
        by change finrank ℝ U ≤ i.val + finrank ℝ U; omega⟩
      left_inv j := by
        apply Subtype.ext
        apply Fin.ext
        change j.val.val - finrank ℝ U + finrank ℝ U = j.val.val
        exact Nat.sub_add_cancel j.prop
      right_inv i := by
        apply Fin.ext
        change i.val + finrank ℝ U - finrank ℝ U = i.val
        exact Nat.add_sub_cancel_right _ _ }
  rw [Fintype.card_congr e, Fintype.card_fin]

include p in
/-- Frobenius energy includes twice the squared sines and one unit for every excess right direction. -/
theorem projection_gap_frobenius_sq :
    LowRankApproximation.frobenius_sq (projection_difference U V).toLinearMap =
      (↑(finrank ℝ V - finrank ℝ U) : ℝ) +
        2 * ∑ i : Fin (finrank ℝ U), Real.sin (principal_angle U V i)^2 := by
  classical
  let f (i : Fin (finrank ℝ U)) := Real.sin (principal_angle U V i)^2
  have hmiddle :
      (∑ i : {i : Fin (finrank ℝ U) // principal_cosine U V i < 1}, f i) = ∑ i, f i := by
    have hRest : (∑ i : {i : Fin (finrank ℝ U) // ¬principal_cosine U V i < 1}, f i) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have he := le_antisymm (principal_cosine_mem_unit_interval U V i).2 (le_of_not_gt i.prop)
      change Real.sin (principal_angle U V i)^2 = _
      rw [sine_sq, he, one_pow, sub_self]
    simpa only [hRest, add_zero] using
      Fintype.sum_subtype_add_sum_subtype (fun i => principal_cosine U V i < 1) f
  have hcount :
      (∑ _ : {j : Fin (finrank ℝ V) // finrank ℝ U ≤ j.val}, (1 : ℝ)) =
        (↑(finrank ℝ V - finrank ℝ U) : ℝ) := by
    simp [p.card_extra_right]
  rw [p.projection_gap_frobenius_blocks, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ i, f i) + ((∑ i : {i : Fin (finrank ℝ U) // principal_cosine U V i < 1}, f i) +
    (∑ _ : {j : Fin (finrank ℝ V) // finrank ℝ U ≤ j.val}, (1 : ℝ))) = _
  rw [hmiddle,hcount]
  change _ = _ + 2 * ∑ i, f i
  ring

include p in
/-- The number of principal cosines equal to one is the dimension of the intersection. -/
theorem finrank_intersection_eq_count_unit_cosines :
    finrank ℝ (U ⊓ V : Submodule ℝ H) =
      Fintype.card {i : Fin (finrank ℝ U) // principal_cosine U V i = 1} := by
  classical
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hframe := finrank_span_eq_card p.block_frame_orthonormal.linearIndependent
  rw [p.block_frame_span, Fintype.card_sum, Fintype.card_sum, p.card_extra_right, Fintype.card_fin] at hframe
  have he : {i : Fin (finrank ℝ U) // principal_cosine U V i = 1} ≃
      {i : Fin (finrank ℝ U) // ¬principal_cosine U V i < 1} :=
    Equiv.subtypeEquivRight (fun i => ⟨fun hi hlt => by rw [hi] at hlt; exact (lt_irrefl 1) hlt,
      fun hi => le_antisymm (principal_cosine_mem_unit_interval U V i).2 (le_of_not_gt hi)⟩)
  rw [Fintype.card_congr he, Fintype.card_subtype_compl, Fintype.card_fin]
  have hUV := p.dimension_le
  omega

end PrincipalBasisPair

private theorem finrank_orthogonal_intersection (U V : Submodule ℝ H) :
    finrank ℝ (U ⊓ Vᗮ : Submodule ℝ H) =
      finrank ℝ U - finrank ℝ (restricted_projection U V).range := by
  let T := restricted_projection U V
  have hker : T.ker = (U ⊓ Vᗮ).comap U.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change V.orthogonalProjection (x : H) = 0 ↔ (x : H) ∈ U ⊓ Vᗮ
    constructor
    · intro h
      refine ⟨x.prop,V.starProjection_apply_eq_zero_iff.mp ?_⟩
      exact congrArg Subtype.val h
    · intro h
      apply Subtype.val_injective
      exact V.starProjection_apply_eq_zero_iff.mpr h.2
  have hd := (Submodule.comapSubtypeEquivOfLe (q := U) (p := U ⊓ Vᗮ) inf_le_left).finrank_eq
  rw [← hker] at hd
  have h := T.finrank_range_add_finrank_ker
  change finrank ℝ (U ⊓ Vᗮ : Submodule ℝ H) = finrank ℝ U - finrank ℝ T.range
  omega

private theorem count_zero_cosines (U V : Submodule ℝ H) :
    Fintype.card {i : Fin (finrank ℝ U) // principal_cosine U V i = 0} =
      finrank ℝ U - finrank ℝ (restricted_projection U V).range := by
  classical
  let T := restricted_projection U V
  let p (i : Fin (finrank ℝ U)) := principal_cosine U V i ≠ 0
  have hzero : {i : Fin (finrank ℝ U) // principal_cosine U V i = 0} ≃
      {i : Fin (finrank ℝ U) // ¬p i} :=
    Equiv.subtypeEquivRight (fun i => not_not.symm)
  let e : {i : Fin (finrank ℝ U) // p i} ≃ Fin (finrank ℝ T.range) :=
    { toFun i := ⟨i.val.val, T.singularValues_pos_iff_lt_finrank_range.mp
        ((T.singularValues_pos_iff_ne_zero i.val).mpr i.prop)⟩
      invFun i := ⟨Fin.castLE T.finrank_range_le i,
        (T.singularValues_pos_iff_ne_zero _).mp (T.singularValues_pos_iff_lt_finrank_range.mpr i.isLt)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr hzero, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_congr e,
    Fintype.card_fin]

/-- The zero-cosine multiplicity counts the left orthogonal intersection and, with
the excess right dimension, counts the right orthogonal intersection. -/
theorem finrank_orthogonal_intersections_eq_zero_cosines (U V : Submodule ℝ H)
    (hle : finrank ℝ U ≤ finrank ℝ V) :
    let z := Fintype.card {i : Fin (finrank ℝ U) // principal_cosine U V i = 0}
    finrank ℝ (U ⊓ Vᗮ : Submodule ℝ H) = z ∧
      finrank ℝ (V ⊓ Uᗮ : Submodule ℝ H) = z + (finrank ℝ V - finrank ℝ U) := by
  intro z
  have hrank : finrank ℝ (restricted_projection V U).range =
      finrank ℝ (restricted_projection U V).range := by
    have h : (restricted_projection V U).singularValues = (restricted_projection U V).singularValues := by
      ext j
      rw [← restricted_projection_adjoint U V, LowRankApproximation.singular_value_adjoint]
    exact ((restricted_projection V U).card_support_singularValues).symm.trans
      ((congrArg (fun F : ℕ →₀ ℝ => F.support.card) h).trans
        (restricted_projection U V).card_support_singularValues)
  have hz : z = finrank ℝ U - finrank ℝ (restricted_projection U V).range := count_zero_cosines U V
  have hbound := (restricted_projection U V).finrank_range_le
  refine ⟨(finrank_orthogonal_intersection U V).trans hz.symm, ?_⟩
  rw [finrank_orthogonal_intersection V U,hrank,hz]
  omega


private noncomputable def frame_basis {n : ℕ} {a : Fin n → H} (h : Orthonormal ℝ a) :
    OrthonormalBasis (Fin n) ℝ (Submodule.span ℝ (Set.range a)) := by
  classical
  let W := Submodule.span ℝ (Set.range a)
  let t (i : Fin n) : W := ⟨a i, Submodule.subset_span ⟨i,rfl⟩⟩
  have ht : Orthonormal ℝ t :=
    orthonormal_iff_ite.mpr (fun i j => orthonormal_iff_ite.mp h i j)
  have hs : W ≤ Submodule.map W.subtype (Submodule.span ℝ (Set.range t)) := by
    change Submodule.span ℝ (Set.range a) ≤ _
    rw [Submodule.map_span, ← Set.range_comp]
    exact le_rfl
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range t) := by
    rw [← Submodule.map_le_map_iff_of_injective W.subtype_injective, Submodule.map_top,
      Submodule.range_subtype]
    exact hs
  exact OrthonormalBasis.mk ht htop

omit [FiniteDimensional ℝ H] in
private theorem frame_basis_apply {n : ℕ} {a : Fin n → H} (h : Orthonormal ℝ a) (i : Fin n) :
    (frame_basis h i : H) = a i := by
  simp [frame_basis]

private theorem prescribed_cross_gram_values {U V : Submodule ℝ H} {m n : ℕ}
    (u : OrthonormalBasis (Fin m) ℝ U) (v : OrthonormalBasis (Fin n) ℝ V)
    (hUV : m ≤ n) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (ho : Antitone c)
    (hcross : ∀ i j, ⟪(u i : H),(v j : H)⟫_ℝ = if Fin.castLE hUV i = j then c i else 0)
    (i : Fin m) : (restricted_projection U V).singularValues i = c i := by
  let T := restricted_projection U V
  have hT (i : Fin m) : T (u i) = c i • v (Fin.castLE hUV i) := by
    apply v.repr.injective
    apply WithLp.ofLp_injective
    funext j
    change v.repr (V.orthogonalProjection (u i : H)) j = v.repr (c i • v (Fin.castLE hUV i)) j
    rw [v.repr_apply_apply,v.repr_apply_apply,V.inner_orthogonalProjection_eq_of_mem_left,
      real_inner_comm (u i : H) (v j : H), hcross, real_inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal]
    by_cases hij : Fin.castLE hUV i = j
    · simp [hij]
    · simp [hij,Ne.symm hij]
  have hgram (i : Fin m) : (T.adjoint ∘ₗ T) (u i) = c i^2 • u i := by
    apply u.repr.injective
    apply WithLp.ofLp_injective
    funext j
    change u.repr (T.adjoint (T (u i))) j = u.repr (c i^2 • u i) j
    rw [u.repr_apply_apply,u.repr_apply_apply,LinearMap.adjoint_inner_right, hT i,hT j,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal,orthonormal_iff_ite.mp u.orthonormal]
    by_cases hi : j=i
    · subst j
      simp [pow_two]
    · have hj : Fin.castLE hUV j ≠ Fin.castLE hUV i := by
        intro h
        exact hi (Fin.ext (congrArg (fun k : Fin n => k.val) h))
      simp [hi,hj]
  have hord : Antitone (fun i => c i ^ 2) :=
    fun i j hij => (sq_le_sq₀ (hc j) (hc i)).mpr (ho hij)
  exact (SingularValues.singular_values_of_ordered_gram_eigenbasis T u (fun i => c i^2)
    hord hgram i).trans (Real.sqrt_sq (hc i))

omit [FiniteDimensional ℝ H] in
private theorem dimension_frame_span {n : ℕ} {a : Fin n → H} (h : Orthonormal ℝ a) :
    finrank ℝ (Submodule.span ℝ (Set.range a)) = n :=
  (finrank_span_eq_card h.linearIndependent).trans (Fintype.card_fin n)

private def rational_left_frame (i : Fin 2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (![![1,0,0,0], ![0,1,0,0]] i)

private noncomputable def rational_right_frame (i : Fin 2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (![![3/5,0,4/5,0], ![0,5/13,0,12/13]] i)

private theorem rational_left_frame_orthonormal : Orthonormal ℝ rational_left_frame := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change WithLp.ofLp (rational_left_frame j) ⬝ᵥ WithLp.ofLp (rational_left_frame i) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [rational_left_frame, dotProduct, Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem rational_right_frame_orthonormal : Orthonormal ℝ rational_right_frame := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change WithLp.ofLp (rational_right_frame j) ⬝ᵥ WithLp.ofLp (rational_right_frame i) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [rational_right_frame, dotProduct, Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

/-- The exact principal cosines of the indicated two planes in four dimensions. -/
theorem rational_plane_principal_cosines :
    let U := Submodule.span ℝ (Set.range rational_left_frame)
    let V := Submodule.span ℝ (Set.range rational_right_frame)
    ∀ i : Fin 2, (restricted_projection U V).singularValues i = (![3/5,5/13] : Fin 2 → ℝ) i := by
  intro U V i
  let u := frame_basis rational_left_frame_orthonormal
  let v := frame_basis rational_right_frame_orthonormal
  let c : Fin 2 → ℝ := ![3/5,5/13]
  have hc (i : Fin 2) : 0 ≤ c i := by fin_cases i <;> norm_num [c]
  have ho : Antitone c := by
    intro i j h
    fin_cases i
    · fin_cases j <;> norm_num [c]
    · fin_cases j
      · exact False.elim ((by decide : ¬((1 : Fin 2) ≤ 0)) h)
      · exact le_rfl
  have hcross (i j : Fin 2) : ⟪(u i : EuclideanSpace ℝ (Fin 4)),(v j : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
      if Fin.castLE le_rfl i=j then c i else 0 := by
    change ⟪(frame_basis rational_left_frame_orthonormal i : EuclideanSpace ℝ (Fin 4)),
      (frame_basis rational_right_frame_orthonormal j : EuclideanSpace ℝ (Fin 4))⟫_ℝ = _
    rw [frame_basis_apply,frame_basis_apply]
    change WithLp.ofLp (rational_right_frame j) ⬝ᵥ WithLp.ofLp (rational_left_frame i) = _
    fin_cases i <;> fin_cases j <;>
      norm_num [rational_left_frame,rational_right_frame,c,
        dotProduct,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]
  exact prescribed_cross_gram_values u v le_rfl c hc ho hcross i

/-- Both norms for the two stated rational planes in four dimensions. -/
theorem rational_plane_projection_gap :
    let U := Submodule.span ℝ (Set.range rational_left_frame)
    let V := Submodule.span ℝ (Set.range rational_right_frame)
    ‖PrincipalBasisPair.projection_difference U V‖ = 12/13 ∧
      LowRankApproximation.frobenius_sq (PrincipalBasisPair.projection_difference U V).toLinearMap =
        2 * ((4/5)^2 + (12/13)^2) := by
  intro U V
  have hU : finrank ℝ U = 2 := dimension_frame_span rational_left_frame_orthonormal
  have hV : finrank ℝ V = 2 := dimension_frame_span rational_right_frame_orthonormal
  have hUV := hU.trans hV.symm
  obtain ⟨p⟩ := principal_basis_pair_nonempty U V hUV.le
  let e : Fin 2 ≃ Fin (finrank ℝ U) := finCongr hU.symm
  let f i := Real.sin (principal_angle U V i)
  have hsin (i : Fin 2) : f (e i) = (![4/5,12/13] : Fin 2 → ℝ) i := by
    change Real.sin (Real.arccos ((restricted_projection U V).singularValues i)) = _
    rw [rational_plane_principal_cosines i, Real.sin_arccos]
    fin_cases i
    · change √(1 - (3/5 : ℝ)^2) = 4/5
      rw [show (1 : ℝ) - (3/5)^2 = (4/5)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    · change √(1 - (5/13 : ℝ)^2) = 12/13
      rw [show (1 : ℝ) - (5/13)^2 = (12/13)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : IsGreatest (Set.range f) (12/13) := by
    refine ⟨⟨e 1,hsin 1⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hsin]
    fin_cases i <;> norm_num
  have hsum : (∑ i : Fin (finrank ℝ U), f i^2) = (4/5)^2 + (12/13)^2 := by
    calc
      _ = ∑ i : Fin 2, f (e i)^2 :=
        (Fintype.sum_equiv e (fun i => f (e i)^2) (fun i => f i^2) (fun _ => rfl)).symm
      _ = _ := by simp only [hsin,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hz : finrank ℝ V - finrank ℝ U = 0 := Nat.sub_eq_zero_of_le hUV.ge
  refine ⟨(p.projection_gap_equal_dimensions (hU ▸ by decide) hUV).unique hmax,?_⟩
  rw [p.projection_gap_frobenius_sq,hz,Nat.cast_zero,zero_add]
  exact congrArg (2 * ·) hsum

/-- The actual normalized companions of the rational example are the third
and fourth coordinate directions. -/
theorem rational_plane_companions :
    let U := Submodule.span ℝ (Set.range rational_left_frame)
    let V := Submodule.span ℝ (Set.range rational_right_frame)
    ∀ i : Fin 2,
      let c := (restricted_projection U V).singularValues i
      let s := Real.sin (Real.arccos c)
      s⁻¹ • (rational_right_frame i - c • rational_left_frame i) =
        WithLp.toLp 2 (![![0,0,1,0], ![0,0,0,1]] i) := by
  intro U V i c s
  have hc : c = (![3/5,5/13] : Fin 2 → ℝ) i := rational_plane_principal_cosines i
  have hs : s = (![4/5,12/13] : Fin 2 → ℝ) i := by
    change Real.sin (Real.arccos c) = _
    rw [hc,Real.sin_arccos]
    fin_cases i
    · change √(1 - (3/5 : ℝ)^2) = 4/5
      rw [show (1 : ℝ) - (3/5)^2 = (4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    · change √(1 - (5/13 : ℝ)^2) = 12/13
      rw [show (1 : ℝ) - (5/13)^2 = (12/13)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hc,hs]
  apply WithLp.ofLp_injective
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [rational_left_frame,rational_right_frame,WithLp.ofLp_smul,WithLp.ofLp_sub,
      Pi.smul_apply,Pi.sub_apply,Matrix.cons_val_two,Matrix.cons_val_three,smul_eq_mul]

private def line_frame (_ : Fin 1) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1,0,0]

private noncomputable def plane_frame (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![![√3/2,1/2,0], ![0,0,1]] i)

private theorem line_frame_orthonormal : Orthonormal ℝ line_frame := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change WithLp.ofLp (line_frame j) ⬝ᵥ WithLp.ofLp (line_frame i) = _
  fin_cases i
  fin_cases j
  norm_num [line_frame,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]

private theorem plane_frame_orthonormal : Orthonormal ℝ plane_frame := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change WithLp.ofLp (plane_frame j) ⬝ᵥ WithLp.ofLp (plane_frame i) = _
  have hs := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [plane_frame,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  nlinarith

/-- The line–plane example has angle pi/6, sine 1/2 and projection gap one. The
additional actual coordinate vector is a witness for the gap. -/
theorem line_plane_principal_angle :
    let U := Submodule.span ℝ (Set.range line_frame)
    let V := Submodule.span ℝ (Set.range plane_frame)
    let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0,0,1]
    ∃ i : Fin (finrank ℝ U), principal_angle U V i = Real.pi/6 ∧
      Real.sin (principal_angle U V i) = 1/2 ∧ ‖PrincipalBasisPair.projection_difference U V‖ = 1 ∧
      U.starProjection e = 0 ∧ V.starProjection e = e := by
  intro U V e
  have hU : finrank ℝ U = 1 := dimension_frame_span line_frame_orthonormal
  have hV : finrank ℝ V = 2 := dimension_frame_span plane_frame_orthonormal
  let u := frame_basis line_frame_orthonormal
  let v := frame_basis plane_frame_orthonormal
  let c (_ : Fin 1) := √(3 : ℝ)/2
  have hc (i : Fin 1) : 0 ≤ c i := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hcross (i : Fin 1) (j : Fin 2) :
      ⟪(u i : EuclideanSpace ℝ (Fin 3)),(v j : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        if Fin.castLE (by decide : 1 ≤ 2) i=j then c i else 0 := by
    change ⟪(frame_basis line_frame_orthonormal i : EuclideanSpace ℝ (Fin 3)),
      (frame_basis plane_frame_orthonormal j : EuclideanSpace ℝ (Fin 3))⟫_ℝ = _
    rw [frame_basis_apply,frame_basis_apply]
    change WithLp.ofLp (plane_frame j) ⬝ᵥ WithLp.ofLp (line_frame i) = _
    fin_cases i
    fin_cases j <;>
      norm_num [line_frame,plane_frame,c,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  let i := Fin.cast hU.symm (0 : Fin 1)
  have hcos : principal_cosine U V i = √(3 : ℝ)/2 :=
    prescribed_cross_gram_values u v (by decide) c hc (fun _ _ _ => le_rfl) hcross 0
  have hang : principal_angle U V i = Real.pi/6 := by
    unfold principal_angle
    rw [hcos, ← Real.cos_pi_div_six, Real.arccos_cos]
    · positivity
    · linarith [Real.pi_pos]
  have hd : finrank ℝ U < finrank ℝ V := by rw [hU,hV]; decide
  obtain ⟨p⟩ := principal_basis_pair_nonempty U V hd.le
  refine ⟨i,hang,?_ , p.projection_gap_more_right_dimensions hd,?_,?_⟩
  · rw [hang, Real.sin_pi_div_six]
  · apply U.starProjection_apply_eq_zero_iff.mpr
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro x hx
    have hle : U ≤ (innerSL ℝ e).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change WithLp.ofLp (line_frame i) ⬝ᵥ WithLp.ofLp e = _
      norm_num [e,line_frame,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
    exact hle hx
  · apply V.starProjection_eq_self_iff.mpr
    exact Submodule.subset_span ⟨1,rfl⟩

private noncomputable def projection_frame_matrix {m n : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, Matrix.vecMulVec (WithLp.ofLp (w i)) (WithLp.ofLp (w i))

private theorem projection_frame_matrix_spec {m n : ℕ}
    {w : Fin m → EuclideanSpace ℝ (Fin n)} (hw : Orthonormal ℝ w) :
    (projection_frame_matrix w).toEuclideanLin =
      (Submodule.span ℝ (Set.range w)).starProjection.toLinearMap := by
  let U := Submodule.span ℝ (Set.range w)
  let b := frame_basis hw
  apply LinearMap.ext
  intro x
  have hx : U.starProjection x = ∑ i, ⟪w i,x⟫_ℝ • w i := by
    have h := congrArg (fun y : U => (y : EuclideanSpace ℝ (Fin n)))
      (b.orthogonalProjection_apply_eq_sum x)
    simpa only [Submodule.coe_orthogonalProjection_apply,Submodule.coe_sum,Submodule.coe_smul,
      b,frame_basis_apply] using h
  apply WithLp.ofLp_injective
  change projection_frame_matrix w *ᵥ WithLp.ofLp x = WithLp.ofLp (U.starProjection x)
  rw [hx,WithLp.ofLp_sum,projection_frame_matrix,Matrix.sum_mulVec]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul,WithLp.ofLp_smul]
  change (WithLp.ofLp (w i) ⬝ᵥ WithLp.ofLp x) • WithLp.ofLp (w i) =
    (WithLp.ofLp x ⬝ᵥ WithLp.ofLp (w i)) • WithLp.ofLp (w i)
  rw [dotProduct_comm]

private noncomputable def shared_plane_frame (i : Fin 2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (![![1,0,0,0], ![0,3/5,4/5,0]] i)

private theorem shared_plane_frame_orthonormal : Orthonormal ℝ shared_plane_frame := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change WithLp.ofLp (shared_plane_frame j) ⬝ᵥ WithLp.ofLp (shared_plane_frame i) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [shared_plane_frame,dotProduct,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

private def shared_left_matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,1,0,0; 0,0,0,0; 0,0,0,0]

private noncomputable def shared_right_matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,9/25,12/25,0; 0,12/25,16/25,0; 0,0,0,0]

private theorem shared_left_matrix_eq : projection_frame_matrix rational_left_frame = shared_left_matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [projection_frame_matrix,rational_left_frame,shared_left_matrix,
    Fin.sum_univ_two,Matrix.vecMulVec,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem shared_right_matrix_eq : projection_frame_matrix shared_plane_frame = shared_right_matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [projection_frame_matrix,shared_plane_frame,shared_right_matrix,
    Fin.sum_univ_two,Matrix.vecMulVec,Matrix.cons_val_two,Matrix.cons_val_three]

private noncomputable def shared_projection_product : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,9/25,12/25,0; 0,0,0,0; 0,0,0,0]

private noncomputable def shared_projection_difference : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,0,0; 0,16/25,-12/25,0; 0,-12/25,-16/25,0; 0,0,0,0]

private theorem shared_product_matrix_eq :
    shared_left_matrix * shared_right_matrix = shared_projection_product := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shared_left_matrix,shared_right_matrix,
    shared_projection_product,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem shared_difference_matrix_eq :
    shared_left_matrix - shared_right_matrix = shared_projection_difference := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shared_left_matrix,shared_right_matrix,
    shared_projection_difference,Matrix.cons_val_two,Matrix.cons_val_three]

/-- The actual projection product and difference for the two planes sharing the
first coordinate line. -/
theorem shared_line_projection_matrices :
    let U := Submodule.span ℝ (Set.range rational_left_frame)
    let V := Submodule.span ℝ (Set.range shared_plane_frame)
    U.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap =
      shared_projection_product.toEuclideanLin ∧
    (PrincipalBasisPair.projection_difference U V).toLinearMap =
      shared_projection_difference.toEuclideanLin := by
  intro U V
  have hu : shared_left_matrix.toEuclideanLin = U.starProjection.toLinearMap :=
    shared_left_matrix_eq ▸ projection_frame_matrix_spec rational_left_frame_orthonormal
  have hv : shared_right_matrix.toEuclideanLin = V.starProjection.toLinearMap :=
    shared_right_matrix_eq ▸ projection_frame_matrix_spec shared_plane_frame_orthonormal
  constructor
  · rw [← hu,← hv,← Matrix.toLpLin_mul_same,shared_product_matrix_eq]
  · change U.starProjection.toLinearMap - V.starProjection.toLinearMap = _
    rw [← hu,← hv,← map_sub,shared_difference_matrix_eq]

private theorem shared_product_mul_adjoint :
    shared_projection_product * shared_projection_product.conjTranspose =
      Matrix.diagonal (![1,9/25,0,0] : Fin 4 → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shared_projection_product,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.diagonal_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

/-- The product in the shared-line example has actual ordered singular values
one, three fifths, zero and zero. -/
theorem shared_line_projection_product_singular_values (i : Fin 4) :
    shared_projection_product.toEuclideanLin.singularValues i =
      (![1,3/5,0,0] : Fin 4 → ℝ) i := by
  let T := shared_projection_product.toEuclideanLin
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let a : Fin 4 → ℝ := ![1,9/25,0,0]
  have hGram : T.adjoint.adjoint ∘ₗ T.adjoint = (Matrix.diagonal a).toEuclideanLin := by
    have hadj : T.adjoint = shared_projection_product.conjTranspose.toEuclideanLin :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) shared_projection_product).symm
    rw [LinearMap.adjoint_adjoint,hadj]
    change shared_projection_product.toEuclideanLin ∘ₗ shared_projection_product.conjTranspose.toEuclideanLin = _
    rw [← Matrix.toLpLin_mul_same,shared_product_mul_adjoint]
  have he (j : Fin 4) : (T.adjoint.adjoint ∘ₗ T.adjoint) (b j) = a j • b j := by
    rw [hGram]
    apply WithLp.ofLp_injective
    funext k
    change ((Matrix.diagonal a) *ᵥ WithLp.ofLp (b j)) k = (a j • WithLp.ofLp (b j)) k
    have hb : WithLp.ofLp (b j) = Pi.single j 1 := by simp [b]
    rw [hb]
    rw [Matrix.mulVec_diagonal]
    by_cases hk : k=j <;> simp [hk,Pi.single_apply]
  have ho : Antitone a := by
    intro j k h
    have hval : j.val ≤ k.val := h
    fin_cases j <;> fin_cases k <;>
      first | (norm_num [a,Matrix.cons_val_two,Matrix.cons_val_three]; done) | (norm_num at hval)
  change T.singularValues i = _
  rw [← LowRankApproximation.singular_value_adjoint T i,
    SingularValues.singular_values_of_ordered_gram_eigenbasis T.adjoint b a ho he i]
  have h3 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h5 : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = (5 : ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  fin_cases i <;> norm_num [a,Matrix.cons_val_two,Matrix.cons_val_three,Real.sqrt_div,h3,h5]

private def four_coordinate_equiv : (Fin 1 ⊕ (Fin 2 ⊕ Fin 1)) ≃ Fin 4 :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans finSumFinEquiv

private noncomputable def four_coordinate_blocks (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex four_coordinate_equiv four_coordinate_equiv
    (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 => r) 0 0
      (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)))

private theorem charpoly_four_coordinate_blocks (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (four_coordinate_blocks r M).charpoly = (Polynomial.X - Polynomial.C r) * M.charpoly * Polynomial.X := by
  rw [four_coordinate_blocks,Matrix.charpoly_reindex,Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_fromBlocks_zero₁₂,Matrix.charpoly_diagonal,Matrix.charpoly_zero]
  simp [mul_assoc]

private theorem shared_product_as_blocks :
    shared_projection_product = four_coordinate_blocks 1 (!![9/25,12/25;0,0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem shared_difference_as_blocks :
    shared_projection_difference = four_coordinate_blocks 0 (!![16/25,-12/25;-12/25,-16/25]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The actual two characteristic polynomials record all eigenvalues, including the
two zero eigenvalues of the difference and product. -/
theorem shared_line_projection_characteristic_polynomials :
    shared_projection_difference.charpoly =
      Polynomial.X^2 * (Polynomial.X - Polynomial.C (4/5)) * (Polynomial.X + Polynomial.C (4/5)) ∧
    shared_projection_product.charpoly =
      Polynomial.X^2 * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (9/25)) := by
  have hD : (!![16/25,-12/25;-12/25,-16/25] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (4/5)) * (Polynomial.X + Polynomial.C (4/5)) := by
    rw [Matrix.charpoly_fin_two]
    have ht : (!![16/25,-12/25;-12/25,-16/25] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
      norm_num [Matrix.trace,Fin.sum_univ_two]
    have hd : (!![16/25,-12/25;-12/25,-16/25] : Matrix (Fin 2) (Fin 2) ℝ).det = -(16/25) := by
      norm_num [Matrix.det_fin_two]
    have hc : (Polynomial.C (4/5 : ℝ))^2 = Polynomial.C (16/25) := by
      rw [← map_pow]
      norm_num
    rw [ht,hd,map_zero,zero_mul,sub_zero,map_neg,← hc]
    ring
  have hP : (!![9/25,12/25;0,0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (9/25)) := by
    rw [Matrix.charpoly_fin_two]
    have ht : (!![9/25,12/25;0,0] : Matrix (Fin 2) (Fin 2) ℝ).trace = 9/25 := by
      norm_num [Matrix.trace,Fin.sum_univ_two]
    have hd : (!![9/25,12/25;0,0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
      norm_num [Matrix.det_fin_two]
    rw [ht,hd,map_zero,add_zero]
    ring
  constructor
  · rw [shared_difference_as_blocks,charpoly_four_coordinate_blocks,hD,map_zero,sub_zero]
    ring
  · rw [shared_product_as_blocks,charpoly_four_coordinate_blocks,hP,map_one]
    ring

/-- In the shared-line example the difference has eigenvalues zero and the two
signed values four fifths. The nonzero eigenvalues of the product are one and
nine twenty-fifths, distinct from its second singular value. -/
theorem shared_line_projection_spectra (r : ℝ) :
    (r ∈ spectrum ℝ shared_projection_difference ↔ r=0 ∨ r=4/5 ∨ r= -(4/5)) ∧
    (r ∈ spectrum ℝ shared_projection_product ↔ r=0 ∨ r=1 ∨ r=9/25) := by
  constructor
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly,shared_line_projection_characteristic_polynomials.1]
    simp [Polynomial.IsRoot.def,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly,shared_line_projection_characteristic_polynomials.2]
    simp [Polynomial.IsRoot.def,mul_eq_zero,sub_eq_zero,or_assoc]


section Graph

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private noncomputable def graph_lift (T : E →ₗ[ℝ] F) : E →ₗ[ℝ] WithLp 2 (E × F) :=
  (WithLp.linearEquiv 2 ℝ (E × F)).symm.toLinearMap.comp ((LinearMap.id : E →ₗ[ℝ] E).prod T)

/-- The graph of a linear map as a subspace of the orthogonal Hilbert sum. -/
noncomputable def graph_subspace (T : E →ₗ[ℝ] F) : Submodule ℝ (WithLp 2 (E × F)) :=
  (graph_lift T).range

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem graph_lift_apply (T : E →ₗ[ℝ] F) (x : E) :
    graph_lift T x = WithLp.toLp 2 (x,T x) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem span_graph_lift_rescaled_basis {n : ℕ} (T : E →ₗ[ℝ] F)
    (b : OrthonormalBasis (Fin n) ℝ E) (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    Submodule.span ℝ (Set.range fun i => c i • graph_lift T (b i)) = graph_subspace T := by
  let W := Submodule.span ℝ (Set.range fun i => c i • graph_lift T (b i))
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨c i • b i, map_smul _ _ _⟩
  · rintro _ ⟨x,rfl⟩
    change graph_lift T x ∈ W
    rw [← b.sum_repr x,map_sum]
    refine W.sum_mem (fun i _ => ?_)
    have hi := W.smul_mem (c i)⁻¹ (Submodule.subset_span ⟨i,rfl⟩)
    change (c i)⁻¹ • (c i • graph_lift T (b i)) ∈ W at hi
    rw [smul_smul,inv_mul_cancel₀ (hc i),one_smul] at hi
    rw [map_smul]
    exact W.smul_mem _ hi

private noncomputable def graph_cosine (r : ℝ) : ℝ :=
  (Real.sqrt (1+r^2))⁻¹

private theorem graph_cosine_pos (r : ℝ) : 0 < graph_cosine r :=
  inv_pos.mpr (Real.sqrt_pos_of_pos (by positivity))

private theorem graph_cosine_le_one (r : ℝ) : graph_cosine r ≤ 1 := by
  unfold graph_cosine
  apply inv_le_one_of_one_le₀
  exact (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [sq_nonneg r])

private theorem graph_sine (r : ℝ) (hr : 0 ≤ r) :
    Real.sin (Real.arccos (graph_cosine r)) = r / Real.sqrt (1+r^2) := by
  let d := Real.sqrt (1+r^2)
  have hd : 0 < d := Real.sqrt_pos_of_pos (by positivity)
  have hs : d^2 = 1+r^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ 1 - (graph_cosine r)^2 :=
    sub_nonneg.mpr (by simpa only [one_pow] using
      (sq_le_sq₀ (graph_cosine_pos r).le zero_le_one).mpr (graph_cosine_le_one r))
  rw [Real.sin_arccos]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hr hd.le)).mp
  rw [Real.sq_sqrt hn]
  change 1 - (d⁻¹)^2 = (r/d)^2
  field_simp
  nlinarith

private theorem graph_tangent (r : ℝ) (hr : 0 ≤ r) :
    Real.tan (Real.arccos (graph_cosine r)) = r := by
  have h := (graph_cosine_pos r).le
  rw [Real.tan_eq_sin_div_cos, graph_sine r hr,
    Real.cos_arccos (by linarith) (graph_cosine_le_one r)]
  unfold graph_cosine
  field_simp [ne_of_gt (Real.sqrt_pos_of_pos (by positivity : 0 < 1+r^2))]

/-- The graph and the horizontal subspace have the same dimension as the domain.
The principal cosine list is obtained from the reversed full singular value list. -/
theorem graph_principal_cosines (T : E →ₗ[ℝ] F) :
    let U := graph_subspace (0 : E →ₗ[ℝ] F)
    let V := graph_subspace T
    ∃ (hU : finrank ℝ U = finrank ℝ E) (_hV : finrank ℝ V = finrank ℝ E),
      ∀ i : Fin (finrank ℝ E),
        principal_cosine U V (Fin.cast hU.symm i) =
          (Real.sqrt (1+(T.singularValues i.rev)^2))⁻¹ := by
  intro U V
  let a := T.isSymmetric_adjoint_comp_self.eigenvectorBasis
    (rfl : finrank ℝ E = finrank ℝ E)
  let b := a.reindex Fin.revPerm
  let σ (i : Fin (finrank ℝ E)) := T.singularValues i.rev
  let c i := graph_cosine (σ i)
  have hc (i) : 0 < c i := graph_cosine_pos _
  have hGram (i : Fin (finrank ℝ E)) :
      (T.adjoint ∘ₗ T) (b i) = (σ i)^2 • b i := by
    have he : b i = a i.rev := by simp [b,Fin.revPerm]
    rw [he]
    change (T.adjoint ∘ₗ T) (a i.rev) = T.singularValues i.rev^2 • a i.rev
    rw [T.sq_singularValues_fin rfl i.rev]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl _
  let w (i : Fin (finrank ℝ E)) := graph_lift (0 : E →ₗ[ℝ] F) (b i)
  let g (i : Fin (finrank ℝ E)) := c i • graph_lift T (b i)
  have hw : Orthonormal ℝ w := by
    refine orthonormal_iff_ite.mpr (fun i j => ?_)
    change ⟪b i,b j⟫_ℝ + ⟪(0 : F),0⟫_ℝ = _
    rw [inner_zero_left,add_zero,orthonormal_iff_ite.mp b.orthonormal]
  have hg : Orthonormal ℝ g := by
    refine orthonormal_iff_ite.mpr (fun i j => ?_)
    change ⟪c i • graph_lift T (b i), c j • graph_lift T (b j)⟫_ℝ = _
    rw [real_inner_smul_left,real_inner_smul_right]
    change c i * (c j * (⟪b i,b j⟫_ℝ + ⟪T (b i),T (b j)⟫_ℝ)) = _
    rw [← LinearMap.adjoint_inner_right T, ← LinearMap.comp_apply, hGram,
      real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases he : i=j
    · subst j
      simp only [if_true,mul_one]
      let d := Real.sqrt (1+(σ i)^2)
      change d⁻¹ * (d⁻¹ * (1+(σ i)^2)) = 1
      have hd : 0 < d := Real.sqrt_pos_of_pos (by positivity)
      rw [← Real.sq_sqrt (show 0 ≤ 1+(σ i)^2 by positivity)]
      change d⁻¹ * (d⁻¹ * d^2) = 1
      rw [pow_two, ← mul_assoc d⁻¹ d d, inv_mul_cancel₀ hd.ne', one_mul, inv_mul_cancel₀ hd.ne']
    · simp [he]
  have hwspan : Submodule.span ℝ (Set.range w) = U := by
    simpa only [one_smul] using span_graph_lift_rescaled_basis (0 : E →ₗ[ℝ] F) b (fun _ => 1)
      (fun _ => one_ne_zero)
  have hgspan : Submodule.span ℝ (Set.range g) = V :=
    span_graph_lift_rescaled_basis T b c (fun i => (hc i).ne')
  let u := (frame_basis hw).map (LinearIsometryEquiv.ofEq _ _ hwspan)
  let v := (frame_basis hg).map (LinearIsometryEquiv.ofEq _ _ hgspan)
  have hU : finrank ℝ U = finrank ℝ E := (finrank_eq_card_basis u.toBasis).trans (Fintype.card_fin _)
  have hV : finrank ℝ V = finrank ℝ E := (finrank_eq_card_basis v.toBasis).trans (Fintype.card_fin _)
  have hcross (i j : Fin (finrank ℝ E)) :
      ⟪(u i : WithLp 2 (E × F)),(v j : WithLp 2 (E × F))⟫_ℝ =
        if Fin.castLE le_rfl i=j then c i else 0 := by
    have hui : (u i : WithLp 2 (E × F)) = w i := by
      simp only [u,OrthonormalBasis.map_apply,LinearIsometryEquiv.coe_ofEq_apply,frame_basis_apply]
    have hvj : (v j : WithLp 2 (E × F)) = g j := by
      simp only [v,OrthonormalBasis.map_apply,LinearIsometryEquiv.coe_ofEq_apply,frame_basis_apply]
    rw [hui,hvj]
    change ⟪graph_lift _ (b i), c j • graph_lift T (b j)⟫_ℝ = _
    rw [real_inner_smul_right]
    change c j * (⟪b i,b j⟫_ℝ + ⟪(0 : F),T (b j)⟫_ℝ) = _
    rw [inner_zero_left,add_zero,orthonormal_iff_ite.mp b.orthonormal]
    by_cases he : i=j <;> simp [he]
  have hanti : Antitone c := by
    intro i j hij
    have hs : σ i ≤ σ j := T.singularValues_antitone (Fin.rev_le_rev.mpr hij)
    have hsq : (σ i)^2 ≤ (σ j)^2 :=
      (sq_le_sq₀ (T.singularValues_nonneg _) (T.singularValues_nonneg _)).mpr hs
    apply inv_anti₀ (Real.sqrt_pos_of_pos (by positivity))
    exact Real.sqrt_le_sqrt (add_le_add_right hsq 1)
  refine ⟨hU,hV,fun i => ?_⟩
  exact prescribed_cross_gram_values u v le_rfl c (fun i => (hc i).le) hanti hcross i

private theorem graph_sine_ratio_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / Real.sqrt (1+x^2) ≤ y / Real.sqrt (1+y^2) := by
  have hy := hx.trans hxy
  have hx' : 0 < 1+x^2 := by positivity
  have hy' : 0 < 1+y^2 := by positivity
  apply (sq_le_sq₀ (div_nonneg hx (Real.sqrt_nonneg _)) (div_nonneg hy (Real.sqrt_nonneg _))).mp
  rw [div_pow,div_pow,Real.sq_sqrt hx'.le,Real.sq_sqrt hy'.le]
  apply (div_le_div_iff₀ hx' hy').mpr
  linarith [(sq_le_sq₀ hx hy).mpr hxy]

/-- The graph angles have the singular values of the original map as their tangents,
including all domain directions. The gap is the largest tangent divided by its
normalizing factor. -/
theorem graph_principal_tangents_and_gap (T : E →ₗ[ℝ] F) :
    let U := graph_subspace (0 : E →ₗ[ℝ] F)
    let V := graph_subspace T
    ∃ hU : finrank ℝ U = finrank ℝ E,
      (∀ i : Fin (finrank ℝ E),
        Real.tan (principal_angle U V (Fin.cast hU.symm i)) = T.singularValues i.rev) ∧
        ‖PrincipalBasisPair.projection_difference U V‖ =
          ‖T.toContinuousLinearMap‖ / Real.sqrt (1+‖T.toContinuousLinearMap‖^2) := by
  intro U V
  obtain ⟨hU,hV,hcos⟩ := graph_principal_cosines T
  let e : Fin (finrank ℝ E) ≃ Fin (finrank ℝ U) := finCongr hU.symm
  have hangle (i : Fin (finrank ℝ E)) :
      principal_angle U V (e i) = Real.arccos (graph_cosine (T.singularValues i.rev)) := by
    unfold principal_angle
    rw [show principal_cosine U V (e i) = graph_cosine (T.singularValues i.rev) from hcos i]
  refine ⟨hU,fun i => ?_,?_⟩
  · change Real.tan (principal_angle U V (e i)) = _
    rw [hangle,graph_tangent _ (T.singularValues_nonneg _)]
  · by_cases hn : 0 < finrank ℝ E
    · let first : Fin (finrank ℝ E) := ⟨0,hn⟩
      have hNorm := (SingularValues.op_norm_eq_first_singular_value T hn).1
      let f (j : Fin (finrank ℝ U)) := Real.sin (principal_angle U V j)
      have hs (i : Fin (finrank ℝ E)) :
          f (e i) = T.singularValues i.rev / Real.sqrt (1+(T.singularValues i.rev)^2) := by
        change Real.sin (principal_angle U V (e i)) = _
        rw [hangle,graph_sine _ (T.singularValues_nonneg _)]
      have hmax : IsGreatest (Set.range f) (T.singularValues 0 / Real.sqrt (1+(T.singularValues 0)^2)) := by
        refine ⟨⟨e first.rev,?_⟩,?_⟩
        · rw [hs,Fin.rev_rev]
        · rintro _ ⟨j,rfl⟩
          obtain ⟨i,rfl⟩ := e.surjective j
          rw [hs]
          exact graph_sine_ratio_mono (T.singularValues_nonneg _)
            (T.singularValues_antitone (Nat.zero_le _))
      have he := hU.trans hV.symm
      obtain ⟨p⟩ := principal_basis_pair_nonempty U V he.le
      rw [hNorm]
      exact (p.projection_gap_equal_dimensions (hU.symm ▸ hn) he).unique hmax
    · have hzero : finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hn
      haveI : Subsingleton E := Module.finrank_zero_iff.mp hzero
      have ht : T = 0 := by
        apply LinearMap.ext
        intro x
        rw [Subsingleton.elim x 0,map_zero,map_zero]
      change ‖PrincipalBasisPair.projection_difference (graph_subspace (0 : E →ₗ[ℝ] F))
        (graph_subspace T)‖ = _
      rw [ht]
      simp [PrincipalBasisPair.projection_difference]

end Graph

end MathLibrary.LinearAlgebra.PrincipalAngles
