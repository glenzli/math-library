import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional singular-value bounds

Variational characterizations and sharp bounds for low-rank approximation over `ℝ` and `ℂ`.
-/

namespace MathLibrary.LinearAlgebra.LowRankApproximation

open Module
open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private noncomputable def right_basis (T : E →ₗ[𝕜] F) :
    OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

private theorem right_basis_gram (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    (T.adjoint ∘ₗ T) (right_basis T i) = (↑(T.singularValues i ^ 2) : 𝕜) • right_basis T i := by
  rw [T.sq_singularValues_fin rfl i]
  simp [right_basis]

/-- The squared output norm is the sum of squared singular weights in the right basis. -/
private theorem weighted_norm_sq (T : E →ₗ[𝕜] F) (x : E) :
    ‖T x‖ ^ 2 = ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 * ‖(right_basis T).repr x i‖ ^ 2 := by
  let b := right_basis T
  change ‖T x‖ ^ 2 = ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 * ‖b.repr x i‖ ^ 2
  have hgram : (T.adjoint ∘ₗ T) x = ∑ i, (b.repr x i) • ((T.adjoint ∘ₗ T) (b i)) := by
    simp only [← map_smul, ← map_sum, b.sum_repr]
  calc
    ‖T x‖ ^ 2 = RCLike.re ⟪x, (T.adjoint ∘ₗ T) x⟫_𝕜 := by
      rw [LinearMap.comp_apply, T.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    _ = ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 * ‖b.repr x i‖ ^ 2 := by
      rw [hgram, inner_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [right_basis_gram T i, inner_smul_right, inner_smul_right]
      rw [show b.repr x i = ⟪b i, x⟫_𝕜 from b.repr_apply_apply x i]
      have hin : RCLike.re (⟪b i, x⟫_𝕜 * ⟪x, b i⟫_𝕜) = ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
        rw [inner_mul_symm_re_eq_norm, norm_mul, ← inner_conj_symm (b i) x, starRingEnd_apply,
          norm_star, pow_two]
      rw [show (⟪b i, x⟫_𝕜 * ((↑(T.singularValues i ^ 2) : 𝕜) * ⟪x, b i⟫_𝕜)) =
          (↑(T.singularValues i ^ 2) : 𝕜) * (⟪b i, x⟫_𝕜 * ⟪x, b i⟫_𝕜) by ring]
      rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, hin]

private theorem sum_coordinate_norm_sq (T : E →ₗ[𝕜] F) (x : E) :
    (∑ i : Fin (finrank 𝕜 E), ‖(right_basis T).repr x i‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa only [OrthonormalBasis.repr_apply_apply] using (right_basis T).sum_sq_norm_inner_right x

private noncomputable def leading_subspace (T : E →ₗ[𝕜] F) (k : ℕ) (hk : k ≤ finrank 𝕜 E) :
    Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range (right_basis T ∘ Fin.castLE hk))

private theorem finrank_leading_subspace (T : E →ₗ[𝕜] F) (k : ℕ) (hk : k ≤ finrank 𝕜 E) :
    finrank 𝕜 (leading_subspace T k hk) = k := by
  let b := right_basis T
  have h := b.orthonormal.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)
  rw [leading_subspace, finrank_span_eq_card h, Fintype.card_fin]

private theorem leading_subspace_coordinate_eq_zero (T : E →ₗ[𝕜] F) (k : ℕ) (hk : k ≤ finrank 𝕜 E)
    {x : E} (hx : x ∈ leading_subspace T k hk) (i : Fin (finrank 𝕜 E)) (hi : k ≤ i) :
    (right_basis T).repr x i = 0 := by
  let b := right_basis T
  obtain ⟨c, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  change b.repr x i = 0
  rw [← hcx, b.repr_apply_apply, inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  change ⟪b i, c j • b (Fin.castLE hk j)⟫_𝕜 = 0
  rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  have hne : i ≠ Fin.castLE hk j := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = j.val at hv
    omega
  rw [if_neg hne, mul_zero]

private noncomputable def leading_coordinates (T : E →ₗ[𝕜] F) (k : ℕ)
    (hk : k ≤ finrank 𝕜 E) : E →ₗ[𝕜] (Fin k → 𝕜) :=
  LinearMap.pi fun i : Fin k => (right_basis T).toBasis.coord (Fin.castLE hk i)

private theorem repr_eq_zero_of_leading_coordinates (T : E →ₗ[𝕜] F) (k : ℕ)
    (hk : k ≤ finrank 𝕜 E) {x : E} (hx : leading_coordinates T k hk x = 0)
    (i : Fin (finrank 𝕜 E)) (hi : i.val < k) : (right_basis T).repr x i = 0 := by
  have h := congrFun hx (⟨i.val, hi⟩ : Fin k)
  simpa [leading_coordinates, Module.Basis.coord_apply] using h

private theorem image_norm_ge (T : E →ₗ[𝕜] F) (j : ℕ)
    (hj : j + 1 ≤ finrank 𝕜 E) {x : E} (hx : x ∈ leading_subspace T (j + 1) hj) (hunit : ‖x‖ = 1) :
    T.singularValues j ≤ ‖T x‖ := by
  apply (sq_le_sq₀ (T.singularValues_nonneg j) (norm_nonneg _)).mp
  have hsum := sum_coordinate_norm_sq T x
  rw [hunit, one_pow] at hsum
  conv_lhs => rw [← mul_one (T.singularValues j ^ 2), ← hsum, Finset.mul_sum]
  rw [weighted_norm_sq T x]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : j + 1 ≤ i.val
  · simp [leading_subspace_coordinate_eq_zero T _ hj hx i hi]
  · exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (T.singularValues_nonneg j) (T.singularValues_nonneg i)).mpr
        (T.singularValues_antitone (by omega))) (sq_nonneg _)

private theorem image_norm_le_of_coordinates_eq_zero (T : E →ₗ[𝕜] F) (j : ℕ)
    (x : E) (hx : ∀ i : Fin (finrank 𝕜 E), i.val < j → (right_basis T).repr x i = 0) :
    ‖T x‖ ≤ T.singularValues j * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (T.singularValues_nonneg j) (norm_nonneg _))).mp
  rw [weighted_norm_sq, mul_pow, ← sum_coordinate_norm_sq T, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < j
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (T.singularValues_nonneg i) (T.singularValues_nonneg j)).mpr
        (T.singularValues_antitone (by omega))) (sq_nonneg _)

private theorem image_norm_le (T : E →ₗ[𝕜] F) (j : ℕ)
    (hj : j ≤ finrank 𝕜 E) {x : E} (hx : leading_coordinates T j hj x = 0) (hunit : ‖x‖ = 1) :
    ‖T x‖ ≤ T.singularValues j := by
  simpa [hunit] using image_norm_le_of_coordinates_eq_zero T j x
    (fun i hi => repr_eq_zero_of_leading_coordinates T j hj hx i hi)

private theorem exists_unit_vector_in_kernel {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [FiniteDimensional 𝕜 G] (S : Submodule 𝕜 E) (C : E →ₗ[𝕜] G)
    (h : finrank 𝕜 G < finrank 𝕜 S) : ∃ x ∈ S, ‖x‖ = 1 ∧ C x = 0 := by
  let L := C.comp S.subtype
  have hL := L.finrank_range_add_finrank_ker
  have hdim : finrank 𝕜 L.range ≤ finrank 𝕜 G := Submodule.finrank_le _
  have hker : 0 < finrank 𝕜 L.ker := by omega
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  let u : E := (z : S)
  have hu : u ≠ 0 := fun hz' ↦ hz (Subtype.ext (Subtype.ext hz'))
  let c : 𝕜 := (↑(‖u‖⁻¹) : 𝕜)
  refine ⟨c • u, S.smul_mem _ (z : S).prop, ?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · rw [map_smul]
    exact (congrArg (c • ·) (LinearMap.mem_ker.mp z.prop)).trans (smul_zero _)

/-- The output lengths obtained on unit vectors in a given input subspace. -/
def unit_image_lengths (T : E →ₗ[𝕜] F) (S : Submodule 𝕜 E) : Set ℝ :=
  {r | ∃ x ∈ S, ‖x‖ = 1 ∧ ‖T x‖ = r}

omit [FiniteDimensional 𝕜 F] in
/-- Every nonzero input subspace has a unit vector on which the output norm is least. -/
theorem exists_least_unit_image_length (T : E →ₗ[𝕜] F) (S : Submodule 𝕜 E)
    (hdim : 0 < finrank 𝕜 S) : ∃ r, IsLeast (unit_image_lengths T S) r := by
  letI := FiniteDimensional.proper_rclike 𝕜 S
  let f : S → ℝ := fun x => ‖T x‖
  have hC : Continuous f := (T.continuous_of_finiteDimensional.comp continuous_subtype_val).norm
  have hSphere : (Metric.sphere (0 : S) 1).Nonempty := by
    have hzero : finrank 𝕜 (Fin 0 → 𝕜) = 0 := by simp
    obtain ⟨x, hx, hunit, _⟩ := exists_unit_vector_in_kernel S (0 : E →ₗ[𝕜] (Fin 0 → 𝕜))
      (hzero.symm ▸ hdim)
    exact ⟨⟨x, hx⟩, mem_sphere_zero_iff_norm.mpr hunit⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : S) 1).exists_isMinOn hSphere hC.continuousOn
  refine ⟨f x, ⟨x, x.prop, mem_sphere_zero_iff_norm.mp hx, rfl⟩, ?_⟩
  rintro r ⟨y, hy, hunit, rfl⟩
  exact hmin (mem_sphere_zero_iff_norm.mpr hunit : (⟨y, hy⟩ : S) ∈ Metric.sphere 0 1)

private theorem right_basis_image_norm (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    ‖T (right_basis T i)‖ = T.singularValues i := by
  apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp
  rw [weighted_norm_sq]
  have coordinate (j : Fin (finrank 𝕜 E)) :
      ‖(right_basis T).repr (right_basis T i) j‖ ^ 2 = if j = i then 1 else 0 := by
    rw [(right_basis T).repr_apply_apply, orthonormal_iff_ite.mp (right_basis T).orthonormal]
    split_ifs <;> simp
  simp_rw [coordinate, mul_ite, mul_one, mul_zero]
  simp

/-- The `j`th zero-indexed singular value is the maximum, over input subspaces of
 dimension `j+1`, of the minimum output norm on their unit spheres. -/
theorem singular_value_is_greatest_least_unit_image_length (T : E →ₗ[𝕜] F) (j : ℕ)
    (hj : j < finrank 𝕜 E) :
    IsGreatest {r | ∃ S : Submodule 𝕜 E,
      finrank 𝕜 S = j + 1 ∧ IsLeast (unit_image_lengths T S) r} (T.singularValues j) := by
  let j' : Fin (finrank 𝕜 E) := ⟨j, hj⟩
  have hle : j + 1 ≤ finrank 𝕜 E := hj
  let P := leading_subspace T (j + 1) hle
  constructor
  · refine ⟨P, finrank_leading_subspace T _ hle, ⟨?_, ?_⟩⟩
    · refine ⟨right_basis T j', ?_, (right_basis T).orthonormal.1 j', right_basis_image_norm T j'⟩
      exact Submodule.subset_span ⟨(⟨j, Nat.lt_succ_self j⟩ : Fin (j+1)), rfl⟩
    · rintro r ⟨x, hP, hx, rfl⟩
      exact image_norm_ge T j hle hP hx
  · rintro r ⟨S, hS, hr⟩
    let C := leading_coordinates T j (Nat.le_of_lt hj)
    have hd : finrank 𝕜 (Fin j → 𝕜) < finrank 𝕜 S := by simp [hS]
    obtain ⟨x, hx, hunit, hCx⟩ := exists_unit_vector_in_kernel S C hd
    exact (hr.2 ⟨x, hx, hunit, rfl⟩).trans (image_norm_le T j (Nat.le_of_lt hj) hCx hunit)

/-- Subtracting a rank-at-most-`k` competitor dominates every shifted singular value.
 The result includes the zero-padded tail. -/
theorem singular_value_le_low_rank_sub_singular_value (T B : E →ₗ[𝕜] F) (k j : ℕ)
    (hB : finrank 𝕜 B.range ≤ k) : T.singularValues (k + j) ≤ (T - B).singularValues j := by
  by_cases h : k + j < finrank 𝕜 E
  · let R := T - B
    have hj : j ≤ finrank 𝕜 E := by omega
    have hk : k + j + 1 ≤ finrank 𝕜 E := h
    let P := leading_subspace T (k + j + 1) hk
    let C := B.rangeRestrict.prod (leading_coordinates R j hj)
    have hP : finrank 𝕜 P = k + j + 1 := finrank_leading_subspace T _ hk
    have hd : finrank 𝕜 (B.range × (Fin j → 𝕜)) < finrank 𝕜 P := by
      rw [Module.finrank_prod, hP, Module.finrank_fin_fun]
      omega
    obtain ⟨x, hx, hunit, hCx⟩ := exists_unit_vector_in_kernel P C hd
    have hBx : B x = 0 := congrArg (fun z : B.range × (Fin j → 𝕜) => (z.1 : F)) hCx
    have hR : leading_coordinates R j hj x = 0 := congrArg Prod.snd hCx
    calc
      T.singularValues (k + j) ≤ ‖T x‖ := image_norm_ge T _ hk hx hunit
      _ = ‖R x‖ := by simp [R, LinearMap.sub_apply, hBx]
      _ ≤ R.singularValues j := image_norm_le R j hj hR hunit
  · rw [T.singularValues_of_finrank_le (Nat.le_of_not_gt h)]
    exact (T - B).singularValues_nonneg j

private noncomputable def coordinate_projection (T : E →ₗ[𝕜] F)
    (keep : Fin (finrank 𝕜 E) → Prop) [DecidablePred keep] : E →ₗ[𝕜] E :=
  let b := (right_basis T).toBasis.equivFun
  let project : (Fin (finrank 𝕜 E) → 𝕜) →ₗ[𝕜] (Fin (finrank 𝕜 E) → 𝕜) :=
    LinearMap.pi fun i => if keep i then LinearMap.proj i else 0
  b.symm.toLinearMap.comp (project.comp b.toLinearMap)

private theorem coordinate_projection_repr (T : E →ₗ[𝕜] F)
    (keep : Fin (finrank 𝕜 E) → Prop) [DecidablePred keep] (x : E) (i : Fin (finrank 𝕜 E)) :
    (right_basis T).repr (coordinate_projection T keep x) i =
      if keep i then (right_basis T).repr x i else 0 := by
  simp only [coordinate_projection, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← (right_basis T).coe_toBasis_repr_apply]
  rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  by_cases hi : keep i <;> simp [hi]

/-- Retain the first `k` right singular directions and set all other directions to zero. -/
noncomputable def truncate (T : E →ₗ[𝕜] F) (k : ℕ) : E →ₗ[𝕜] F :=
  T.comp (coordinate_projection T (fun i => i.val < k))

private theorem sub_truncate_eq (T : E →ₗ[𝕜] F) (k : ℕ) :
    T - truncate T k = T.comp (coordinate_projection T (fun i => k ≤ i.val)) := by
  ext x
  rw [LinearMap.sub_apply, truncate, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub]
  congr 1
  apply (right_basis T).repr.injective
  ext i
  simp only [map_sub, PiLp.sub_apply, coordinate_projection_repr]
  by_cases hi : i.val < k
  · simp [hi, Nat.not_le_of_gt hi]
  · simp [hi, Nat.le_of_not_gt hi]

/-- The retained singular directions span an output space of dimension at most `k`. -/
theorem truncate_rank_le (T : E →ₗ[𝕜] F) (k : ℕ) : finrank 𝕜 (truncate T k).range ≤ k := by
  let P := leading_subspace T (min k (finrank 𝕜 E)) (min_le_right _ _)
  let cut := coordinate_projection T (fun i => i.val < k)
  let b := right_basis T
  have hcut (x : E) : cut x ∈ P := by
    rw [← b.sum_repr (cut x)]
    apply P.sum_mem
    intro i _
    change b.repr (cut x) i • b i ∈ P
    rw [coordinate_projection_repr]
    by_cases hi : i.val < k
    · rw [if_pos hi]
      exact P.smul_mem _ (Submodule.subset_span ⟨⟨i.val, lt_min hi i.isLt⟩, rfl⟩)
    · rw [if_neg hi, zero_smul]
      exact P.zero_mem
  have h_range : (truncate T k).range ≤ P.map T := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨cut x, hcut x, rfl⟩
  calc
    finrank 𝕜 (truncate T k).range ≤ finrank 𝕜 (P.map T) := Submodule.finrank_mono h_range
    _ ≤ finrank 𝕜 P := Submodule.finrank_map_le T P
    _ = min k (finrank 𝕜 E) := finrank_leading_subspace T _ _
    _ ≤ k := min_le_left _ _

private theorem coordinate_projection_norm_le (T : E →ₗ[𝕜] F)
    (keep : Fin (finrank 𝕜 E) → Prop) [DecidablePred keep] (x : E) :
    ‖coordinate_projection T keep x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sum_coordinate_norm_sq T (coordinate_projection T keep x), ← sum_coordinate_norm_sq T x]
  apply Finset.sum_le_sum
  intro i _
  rw [coordinate_projection_repr]
  by_cases hi : keep i <;> simp [hi]

private noncomputable def coordinate_window (T : E →ₗ[𝕜] F) (k j : ℕ) :
    E →ₗ[𝕜] (Fin j → 𝕜) :=
  LinearMap.pi fun i : Fin j =>
    if h : k + i.val < finrank 𝕜 E then (right_basis T).toBasis.coord ⟨k + i, h⟩ else 0

private theorem repr_eq_zero_of_coordinates_cut (T : E →ₗ[𝕜] F) (k j : ℕ) {x : E}
    (hx : coordinate_window T k j x = 0) (i : Fin (finrank 𝕜 E)) (hi : i.val < k + j) :
    (right_basis T).repr (coordinate_projection T (fun a => k ≤ a.val) x) i = 0 := by
  rw [coordinate_projection_repr]
  by_cases hk : k ≤ i.val
  · rw [if_pos hk]
    let a : Fin j := ⟨i.val - k, by omega⟩
    have ha : k + a.val = i.val := Nat.add_sub_of_le hk
    have ha' : k + a.val < finrank 𝕜 E := ha ▸ i.isLt
    have hz := congrFun hx a
    simpa [coordinate_window, ha, ha', Module.Basis.coord_apply] using hz
  · simp [hk]

/-- The actual residual of an ordered singular truncation has the whole omitted singular
 sequence, including multiplicities and trailing zeros. -/
theorem singular_value_sub_truncate (T : E →ₗ[𝕜] F) (k j : ℕ) :
    (T - truncate T k).singularValues j = T.singularValues (k + j) := by
  apply le_antisymm ?_ (singular_value_le_low_rank_sub_singular_value T (truncate T k) k j
    (truncate_rank_le T k))
  by_cases h : j < finrank 𝕜 E
  · let R := T - truncate T k
    have hj : j + 1 ≤ finrank 𝕜 E := h
    let P := leading_subspace R (j + 1) hj
    let D := coordinate_projection T (fun i => k ≤ i.val)
    have hdim : finrank 𝕜 (Fin j → 𝕜) < finrank 𝕜 P := by
      rw [Module.finrank_fin_fun, finrank_leading_subspace R _ hj]
      exact Nat.lt_succ_self _
    obtain ⟨x, hPx, hunit, hCx⟩ := exists_unit_vector_in_kernel P (coordinate_window T k j) hdim
    have hD : ‖D x‖ ≤ 1 := by
      simpa only [hunit] using coordinate_projection_norm_le T (fun i => k ≤ i.val) x
    calc
      R.singularValues j ≤ ‖R x‖ := image_norm_ge R _ hj hPx hunit
      _ = ‖T (D x)‖ := by rw [show R = T.comp D from sub_truncate_eq T k, LinearMap.comp_apply]
      _ ≤ T.singularValues (k + j) * ‖D x‖ := image_norm_le_of_coordinates_eq_zero T _ _
        (fun i hi => repr_eq_zero_of_coordinates_cut T k j hCx i hi)
      _ ≤ T.singularValues (k + j) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (T.singularValues_nonneg (k + j))
  · rw [(T - truncate T k).singularValues_of_finrank_le (Nat.le_of_not_gt h)]
    exact T.singularValues_nonneg _

/-- If `k` is at least the rank, the truncation recovers the original map. -/
theorem truncate_eq_self_of_rank_le (T : E →ₗ[𝕜] F) (k : ℕ) (hk : finrank 𝕜 T.range ≤ k) :
    truncate T k = T := by
  have h : (T - truncate T k).singularValues = 0 := by
    ext j
    rw [Finsupp.zero_apply, singular_value_sub_truncate, T.singularValues_eq_zero_iff_le_finrank_range]
    exact hk.trans (Nat.le_add_right _ _)
  exact (sub_eq_zero.mp ((T - truncate T k).singularValues_eq_zero_iff.mp h)).symm

/-- The operator norm is the first singular value, also for the zero-dimensional domain. -/
theorem operator_norm_eq_first_singular_value (T : E →ₗ[𝕜] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  refine le_antisymm (T.toContinuousLinearMap.opNorm_le_bound (T.singularValues_nonneg 0) ?_) ?_
  · intro x
    exact image_norm_le_of_coordinates_eq_zero T 0 x (fun _ h => (Nat.not_lt_zero _ h).elim)
  · by_cases hdim : 0 < finrank 𝕜 E
    · let i : Fin (finrank 𝕜 E) := ⟨0, hdim⟩
      have h := T.toContinuousLinearMap.le_opNorm (right_basis T i)
      change ‖T (right_basis T i)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖right_basis T i‖ at h
      simpa only [right_basis_image_norm, (right_basis T).orthonormal.1 i, mul_one] using h
    · rw [T.singularValues_of_finrank_le (Nat.le_of_not_gt hdim)]
      exact norm_nonneg _

/-- The optimal operator-norm error under a rank budget. -/
theorem is_least_operator_norm_low_rank_error (T : E →ₗ[𝕜] F) (k : ℕ) :
    IsLeast {r | ∃ B : E →ₗ[𝕜] F, finrank 𝕜 B.range ≤ k ∧
      ‖(T - B).toContinuousLinearMap‖ = r} (T.singularValues k) := by
  constructor
  · refine ⟨truncate T k, truncate_rank_le T k, ?_⟩
    rw [operator_norm_eq_first_singular_value, singular_value_sub_truncate, Nat.add_zero]
  · rintro r ⟨B, hB, rfl⟩
    rw [operator_norm_eq_first_singular_value]
    simpa using singular_value_le_low_rank_sub_singular_value T B k 0 hB

/-- The Schatten expression from the singular values padded to the input dimension. -/
noncomputable def schatten_norm (T : E →ₗ[𝕜] F) (q : ℝ) : ℝ :=
  (∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ q) ^ (1 / q)

private theorem shifted_sum_singular_value_rpow (T : E →ₗ[𝕜] F) (k : ℕ) {q : ℝ} (hq : 0 < q) :
    (∑ j : Fin (finrank 𝕜 E), T.singularValues (k + j) ^ q) =
      ∑ i ∈ Finset.Ico k (min (finrank 𝕜 E) (finrank 𝕜 F)), T.singularValues i ^ q := by
  let p := min (finrank 𝕜 E) (finrank 𝕜 F)
  have hdim : finrank 𝕜 T.range ≤ p := le_min T.finrank_range_le (Submodule.finrank_le _)
  rw [Fin.sum_univ_eq_sum_range (fun j => T.singularValues (k + j) ^ q), Finset.sum_Ico_eq_sum_range]
  change (∑ j ∈ Finset.range (finrank 𝕜 E), T.singularValues (k + j) ^ q) =
    ∑ j ∈ Finset.range (p - k), T.singularValues (k + j) ^ q
  symm
  refine Finset.sum_subset (Finset.range_mono (le_trans (Nat.sub_le _ _) (min_le_left _ _))) ?_
  intro j _ hj
  have hp : p ≤ k + j := by
    have hj' : p - k ≤ j := le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    omega
  rw [T.singularValues_eq_zero_iff_le_finrank_range.mpr (hdim.trans hp), Real.zero_rpow hq.ne']

/-- All Schatten exponents at least one use the same optimal truncation. -/
theorem is_least_schatten_low_rank_error (T : E →ₗ[𝕜] F) (k : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    IsLeast {r | ∃ B : E →ₗ[𝕜] F, finrank 𝕜 B.range ≤ k ∧ schatten_norm (T - B) q = r}
      ((∑ i ∈ Finset.Ico k (min (finrank 𝕜 E) (finrank 𝕜 F)), T.singularValues i ^ q) ^ (1 / q)) := by
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [← shifted_sum_singular_value_rpow T k hq']
  constructor
  · refine ⟨truncate T k, truncate_rank_le T k, ?_⟩
    simp only [schatten_norm, singular_value_sub_truncate]
  · rintro r ⟨B, hB, rfl⟩
    unfold schatten_norm
    apply Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (T.singularValues_nonneg _) _))
      ?_ (one_div_nonneg.mpr hq'.le)
    exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (T.singularValues_nonneg _)
      (singular_value_le_low_rank_sub_singular_value T B k i hB) hq'.le

/-- The sum of squared singular values is the sum of squared image norms in any
 orthonormal basis. -/
theorem sum_singular_value_sq_eq_sum_image_norm_sq (T : E →ₗ[𝕜] F)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) :
    ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
  simp_rw [weighted_norm_sq T (b _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have hsum := b.sum_sq_norm_inner_left (right_basis T j)
  rw [(right_basis T).orthonormal.1 j, one_pow] at hsum
  simp_rw [OrthonormalBasis.repr_apply_apply, hsum, mul_one]

/-- Exercise 19.4 uses two distinct singular values of the same residual. A rank-one
 truncation attains both bounds and leaves only the two indicated nonzero axes. -/
theorem six_four_two_rank_one_approximation (T : E →ₗ[𝕜] F)
    (hE : finrank 𝕜 E = 4) (hF : finrank 𝕜 F = 3)
    (h₁ : T.singularValues 1 = 4) (h₂ : T.singularValues 2 = 2) :
    (∀ B : E →ₗ[𝕜] F, finrank 𝕜 B.range ≤ 1 →
      4 ≤ ‖(T - B).toContinuousLinearMap‖ ∧ 4 ≤ (T - B).singularValues 0 ∧
      2 ≤ (T - B).singularValues 1) ∧
    finrank 𝕜 (truncate T 1).range ≤ 1 ∧ ‖(T - truncate T 1).toContinuousLinearMap‖ = 4 ∧
      (T - truncate T 1).singularValues 0 = 4 ∧ (T - truncate T 1).singularValues 1 = 2 ∧
      ∀ j ≥ 2, (T - truncate T 1).singularValues j = 0 := by
  refine ⟨?_, truncate_rank_le T 1, ?_, ?_, ?_, ?_⟩
  · intro B hB
    have hfirst : 4 ≤ (T - B).singularValues 0 := h₁ ▸ singular_value_le_low_rank_sub_singular_value T B 1 0 hB
    refine ⟨?_, hfirst, h₂ ▸ singular_value_le_low_rank_sub_singular_value T B 1 1 hB⟩
    simpa only [operator_norm_eq_first_singular_value] using hfirst
  · rw [operator_norm_eq_first_singular_value, singular_value_sub_truncate]
    exact h₁
  · rw [singular_value_sub_truncate]
    exact h₁
  · rw [singular_value_sub_truncate]
    exact h₂
  · intro j hj
    rw [singular_value_sub_truncate, T.singularValues_eq_zero_iff_le_finrank_range]
    have hdim : finrank 𝕜 T.range ≤ min (finrank 𝕜 E) (finrank 𝕜 F) :=
      le_min T.finrank_range_le (Submodule.finrank_le _)
    rw [hE, hF] at hdim
    omega

private theorem singular_value_adjoint_le (T : E →ₗ[𝕜] F) (k : ℕ) :
    T.adjoint.singularValues k ≤ T.singularValues k := by
  let B := truncate T k
  have h_rank : finrank 𝕜 B.adjoint.range ≤ k := by
    rw [B.finrank_range_adjoint]
    exact truncate_rank_le T k
  have h := singular_value_le_low_rank_sub_singular_value T.adjoint B.adjoint k 0 h_rank
  rw [Nat.add_zero, ← operator_norm_eq_first_singular_value] at h
  have h_adjoint : T.adjoint - B.adjoint = (T - B).adjoint := (map_sub LinearMap.adjoint T B).symm
  rw [h_adjoint, LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map,
    operator_norm_eq_first_singular_value, singular_value_sub_truncate, Nat.add_zero] at h
  exact h

/-- The nonzero singular sequences of a map and its adjoint agree, with zero padding on
 either side. -/
theorem singular_value_adjoint (T : E →ₗ[𝕜] F) (k : ℕ) :
    T.adjoint.singularValues k = T.singularValues k := by
  refine le_antisymm (singular_value_adjoint_le T k) ?_
  simpa only [LinearMap.adjoint_adjoint] using singular_value_adjoint_le T.adjoint k

/-- Sum of squared images of an arbitrary orthonormal basis for a map and the corresponding
 sum for its adjoint. This includes rectangular maps. -/
theorem sum_image_norm_sq_eq_sum_adjoint_image_norm_sq (T : E →ₗ[𝕜] F)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (right : OrthonormalBasis ι 𝕜 E) (left : OrthonormalBasis κ 𝕜 F) :
    ∑ i, ‖T (right i)‖ ^ 2 = ∑ j, ‖T.adjoint (left j)‖ ^ 2 := by
  conv_lhs =>
    enter [2, i]
    rw [← left.sum_sq_norm_inner_right (T (right i))]
  simp_rw [← T.adjoint_inner_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact right.sum_sq_norm_inner_left (T.adjoint (left j))

open scoped Matrix.Norms.Frobenius in
/-- In Euclidean coordinates the Schatten expression at exponent two is the matrix
 Frobenius norm. -/
theorem schatten_two_eq_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : schatten_norm (Matrix.toEuclideanLin A) 2 = ‖A‖ := by
  unfold schatten_norm
  simp only [Real.rpow_two]
  rw [sum_singular_value_sq_eq_sum_image_norm_sq _ (EuclideanSpace.basisFun n 𝕜), Matrix.frobenius_norm_def]
  congr 1
  simp_rw [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply, Real.rpow_two]
  rw [Finset.sum_comm]

/-- The threshold identity for a weighted retained energy. The cut includes every weight
 strictly above the threshold and excludes every weight strictly below it. -/
theorem weighted_projection_deficit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (w t : ι → ℝ) (β : ℝ)
    (high : ∀ i, β < w i → i ∈ I) (low : ∀ i, w i < β → i ∉ I) :
    (∑ i ∈ I, w i) - ∑ i, w i * t i =
      (∑ i ∈ Finset.univ.filter (fun i => β < w i), (w i - β) * (1 - t i)) +
        (∑ i ∈ Finset.univ.filter (fun i => w i < β), (β - w i) * t i) +
        β * (I.card - ∑ i, t i) := by
  classical
  let keep : ι → ℝ := fun i => if i ∈ I then 1 else 0
  have hK : (∑ i, keep i) = I.card := by
    simp only [keep, ← Finset.sum_filter]
    simp
  have hW : (∑ i, keep i * w i) = ∑ i ∈ I, w i := by
    simp only [keep, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    simp
  have term (i : ι) : keep i * w i - w i * t i =
      (if β < w i then (w i - β) * (1 - t i) else 0) +
        (if w i < β then (β - w i) * t i else 0) + β * (keep i - t i) := by
    rcases lt_trichotomy (w i) β with hi | hi | hi
    · simp only [keep, if_neg (low i hi), if_neg (not_lt_of_ge hi.le), if_pos hi]
      ring
    · rw [hi]
      simp only [lt_irrefl, if_false, zero_add]
      ring
    · simp only [keep, if_pos (high i hi), if_pos hi, if_neg (not_lt_of_ge hi.le)]
      ring
  rw [← hW, ← Finset.sum_sub_distrib]
  simp_rw [term, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hK]

/-- Under a positive threshold, the deficit vanishes exactly at full mass, with full
 weight on every direction above the threshold and zero weight below it. -/
theorem weighted_projection_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (w t : ι → ℝ) {β : ℝ} (hβ : 0 < β)
    (high : ∀ i, β < w i → i ∈ I) (low : ∀ i, w i < β → i ∉ I)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (mass : ∑ i, t i ≤ I.card) :
    (∑ i, w i * t i) = ∑ i ∈ I, w i ↔
      (∑ i, t i) = I.card ∧ (∀ i, β < w i → t i = 1) ∧ (∀ i, w i < β → t i = 0) := by
  classical
  have positive (i : ι) (hi : i ∈ Finset.univ.filter (fun j => β < w j)) :
      0 ≤ (w i - β) * (1 - t i) :=
    mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le) (sub_nonneg.mpr (ht i).2)
  have negative (i : ι) (hi : i ∈ Finset.univ.filter (fun j => w j < β)) :
      0 ≤ (β - w i) * t i :=
    mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le) (ht i).1
  have identity := weighted_projection_deficit I w t β high low
  constructor
  · intro heq
    rw [heq, sub_self] at identity
    have ha := Finset.sum_nonneg positive
    have hb := Finset.sum_nonneg negative
    have hc := mul_nonneg hβ.le (sub_nonneg.mpr mass)
    have hA : (∑ i ∈ Finset.univ.filter (fun i => β < w i), (w i - β) * (1 - t i)) = 0 := by linarith
    have hB : (∑ i ∈ Finset.univ.filter (fun i => w i < β), (β - w i) * t i) = 0 := by linarith
    have hC : β * (I.card - ∑ i, t i) = 0 := by linarith
    refine ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left hβ.ne')).symm, ?_, ?_⟩
    · intro i hi
      have hm : i ∈ Finset.univ.filter (fun j => β < w j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hterm := Finset.single_le_sum positive hm
      rw [hA] at hterm
      have hz := le_antisymm hterm (positive i hm)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (sub_pos.mpr hi)))).symm
    · intro i hi
      have hm : i ∈ Finset.univ.filter (fun j => w j < β) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hterm := Finset.single_le_sum negative hm
      rw [hB] at hterm
      exact (mul_eq_zero.mp (le_antisymm hterm (negative i hm))).resolve_left (ne_of_gt (sub_pos.mpr hi))
  · rintro ⟨hMass, hHigh, hLow⟩
    have hA : (∑ i ∈ Finset.univ.filter (fun i => β < w i), (w i - β) * (1 - t i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hHigh i (Finset.mem_filter.mp hi).2]
    have hB : (∑ i ∈ Finset.univ.filter (fun i => w i < β), (β - w i) * t i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hLow i (Finset.mem_filter.mp hi).2]
    rw [hA, hB, hMass] at identity
    exact (sub_eq_zero.mp (by simpa using identity)).symm

/-- Frobenius energy expressed in the singular values, without a choice of coordinates. -/
noncomputable def frobenius_sq (T : E →ₗ[𝕜] F) : ℝ :=
  ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2

private theorem frobenius_sq_nonneg (T : E →ₗ[𝕜] F) : 0 ≤ frobenius_sq T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobenius_sq_eq_zero (T : E →ₗ[𝕜] F) : frobenius_sq T = 0 ↔ T = 0 := by
  constructor
  · intro h
    apply T.singularValues_eq_zero_iff.mp
    ext j
    rw [Finsupp.zero_apply]
    by_cases hj : j < finrank 𝕜 E
    · let i : Fin (finrank 𝕜 E) := ⟨j, hj⟩
      have hi : T.singularValues i ^ 2 ≤ frobenius_sq T :=
        Finset.single_le_sum (f := fun z : Fin (finrank 𝕜 E) => T.singularValues z ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [h] at hi
      have hzero : T.singularValues i ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
      exact eq_zero_of_pow_eq_zero hzero
    · exact T.singularValues_of_finrank_le (Nat.le_of_not_gt hj)
  · rintro rfl
    simp [frobenius_sq, LinearMap.singularValues_zero]

private noncomputable def projected (T : E →ₗ[𝕜] F) (S : Submodule 𝕜 F) : E →ₗ[𝕜] F :=
  S.starProjection.toLinearMap.comp T

omit [FiniteDimensional 𝕜 E] in
private theorem projected_range_le (T : E →ₗ[𝕜] F) (S : Submodule 𝕜 F) : (projected T S).range ≤ S := by
  rintro y ⟨x, rfl⟩
  exact S.starProjection_apply_mem (T x)

private theorem frobenius_sq_split (T B : E →ₗ[𝕜] F) (S : Submodule 𝕜 F) (hB : B.range ≤ S) :
    frobenius_sq (T - B) = frobenius_sq (T - projected T S) + frobenius_sq (projected T S - B) := by
  let b := stdOrthonormalBasis 𝕜 E
  simp only [frobenius_sq, sum_singular_value_sq_eq_sum_image_norm_sq _ b, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let x := b i
  have hP : S.starProjection (T x) - B x ∈ S :=
    S.sub_mem (S.starProjection_apply_mem _) (hB (LinearMap.mem_range_self B x))
  have hOrth := S.inner_left_of_mem_orthogonal hP (S.sub_starProjection_mem_orthogonal (T x))
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth
  have hsum : T x - S.starProjection (T x) + (S.starProjection (T x) - B x) = T x - B x := by abel
  rw [hsum] at h
  simpa only [pow_two, LinearMap.sub_apply, LinearMap.comp_apply, projected,
    ContinuousLinearMap.coe_coe] using h

private theorem frobenius_sq_projection_split (T : E →ₗ[𝕜] F) (S : Submodule 𝕜 F) :
    frobenius_sq T = frobenius_sq (T - projected T S) + frobenius_sq (projected T S) := by
  simpa only [sub_zero] using frobenius_sq_split T 0 S (by simp)

private theorem projection_mass {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι 𝕜 F)
    (S : Submodule 𝕜 F) : ∑ i, ‖S.starProjection (u i)‖ ^ 2 = (finrank 𝕜 S : ℝ) := by
  let uS := stdOrthonormalBasis 𝕜 S
  have project_norm (x : F) :
      ‖S.starProjection x‖ ^ 2 = ∑ j, ‖⟪(uS j : F), x⟫_𝕜‖ ^ 2 := by
    rw [Submodule.starProjection_apply]
    change ‖S.orthogonalProjection x‖ ^ 2 = _
    rw [← uS.sum_sq_norm_inner_right (S.orthogonalProjection x)]
    simp_rw [S.inner_orthogonalProjection_eq_of_mem_left]
  simp_rw [project_norm]
  rw [Finset.sum_comm]
  simp_rw [u.sum_sq_norm_inner_left]
  have hunit (i : Fin (finrank 𝕜 S)) : ‖(uS i : F)‖ = 1 := uS.orthonormal.1 i
  simp [hunit]

private theorem frobenius_sq_projected (T : E →ₗ[𝕜] F) (S : Submodule 𝕜 F) :
    frobenius_sq (projected T S) =
      ∑ j : Fin (finrank 𝕜 F), T.singularValues j ^ 2 * ‖S.starProjection (right_basis T.adjoint j)‖ ^ 2 := by
  let u := right_basis T.adjoint
  let b := right_basis T
  haveI := FiniteDimensional.complete 𝕜 F
  have self_adjoint : (S.starProjection.toLinearMap).adjoint = S.starProjection.toLinearMap := by
    exact congrArg ContinuousLinearMap.toLinearMap (isSelfAdjoint_starProjection S).star_eq
  have projected_adjoint : (projected T S).adjoint = T.adjoint.comp S.starProjection.toLinearMap := by
    rw [projected, LinearMap.adjoint_comp, self_adjoint]
  rw [frobenius_sq, sum_singular_value_sq_eq_sum_image_norm_sq _ b,
    sum_image_norm_sq_eq_sum_adjoint_image_norm_sq _ b u]
  simp only [projected_adjoint, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  simp_rw [weighted_norm_sq T.adjoint, singular_value_adjoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have hsum : (∑ i, ‖(right_basis T.adjoint).repr (S.starProjection (u i)) j‖ ^ 2) =
        ‖S.starProjection (u j)‖ ^ 2 := by
    simp_rw [OrthonormalBasis.repr_apply_apply, ← S.inner_starProjection_left_eq_right]
    exact u.sum_sq_norm_inner_left (S.starProjection (u j))
  rw [hsum]

private theorem frobenius_sq_error (T B : E →ₗ[𝕜] F) (S : Submodule 𝕜 F) (hB : B.range ≤ S) :
    frobenius_sq (T - B) = frobenius_sq T - frobenius_sq (projected T S) + frobenius_sq (projected T S - B) := by
  linarith only [frobenius_sq_split T B S hB, frobenius_sq_projection_split T S]

private theorem squared_projection_eq_one {x : F} (S : Submodule 𝕜 F) (hx : ‖x‖ = 1) :
    ‖S.starProjection x‖ ^ 2 = 1 ↔ x ∈ S := by
  rw [S.mem_iff_norm_starProjection, hx]
  simpa only [one_pow] using sq_eq_sq₀ (norm_nonneg (S.starProjection x)) zero_le_one

private theorem squared_projection_eq_zero {x : F} (S : Submodule 𝕜 F) :
    ‖S.starProjection x‖ ^ 2 = 0 ↔ x ∈ Sᗮ := by
  rw [← S.starProjection_apply_eq_zero_iff]
  exact ⟨fun h => norm_eq_zero.mp (eq_zero_of_pow_eq_zero h), fun h => by simp [h]⟩

/-- A codomain orthonormal basis in which the left Gram operator has the squared singular values in order. -/
noncomputable def left_singular_basis (T : E →ₗ[𝕜] F) :
    OrthonormalBasis (Fin (finrank 𝕜 F)) 𝕜 F := right_basis T.adjoint

/-- The left Gram eigenvalue in the ordered codomain basis agrees with the input singular sequence. -/
theorem left_singular_basis_gram (T : E →ₗ[𝕜] F) (j : Fin (finrank 𝕜 F)) :
    (T ∘ₗ T.adjoint) (left_singular_basis T j) =
      (↑(T.singularValues j ^ 2) : 𝕜) • left_singular_basis T j := by
  simpa only [left_singular_basis, LinearMap.adjoint_adjoint, singular_value_adjoint] using
    right_basis_gram T.adjoint j

open scoped Matrix.Norms.Frobenius in
/-- Frobenius energy of the associated Euclidean operator is the squared coordinate-matrix norm. -/
theorem frobenius_sq_to_euclidean_lin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : frobenius_sq (Matrix.toEuclideanLin A) = ‖A‖ ^ 2 := by
  have h : Real.sqrt (frobenius_sq (Matrix.toEuclideanLin A)) = ‖A‖ := by
    simpa only [schatten_norm, frobenius_sq, Real.rpow_two, Real.sqrt_eq_rpow] using schatten_two_eq_frobenius A
  rw [← h, Real.sq_sqrt (frobenius_sq_nonneg _)]

/-- The Frobenius optimum at positive rank budget `k` below the rank of `T` occurs
 exactly at `PT`, where `P` projects onto a `k`-dimensional subspace that includes every
 left singular direction whose squared weight is above the cutoff and excludes every
 direction strictly below it. Choices inside a tied cutoff eigenspace are free. -/
theorem is_frobenius_optimal_iff_projection (T B : E →ₗ[𝕜] F) (k : ℕ)
    (hk : 0 < k) (hRank : k < finrank 𝕜 T.range) :
    (finrank 𝕜 B.range ≤ k ∧ ∀ C : E →ₗ[𝕜] F, finrank 𝕜 C.range ≤ k →
      frobenius_sq (T - B) ≤ frobenius_sq (T - C)) ↔
    ∃ S : Submodule 𝕜 F, finrank 𝕜 S = k ∧ B = S.starProjection.toLinearMap.comp T ∧
      (∀ j : Fin (finrank 𝕜 F), T.singularValues (k - 1) ^ 2 < T.singularValues j ^ 2 →
        left_singular_basis T j ∈ S) ∧
      (∀ j : Fin (finrank 𝕜 F), T.singularValues j ^ 2 < T.singularValues (k - 1) ^ 2 →
        left_singular_basis T j ∈ Sᗮ) := by
  classical
  let u := right_basis T.adjoint
  let w (j : Fin (finrank 𝕜 F)) := T.singularValues j ^ 2
  let β := T.singularValues (k - 1) ^ 2
  let I := Finset.univ.filter (fun i : Fin (finrank 𝕜 F) => i.val < k)
  let t (S : Submodule 𝕜 F) (i : Fin (finrank 𝕜 F)) := ‖S.starProjection (u i)‖ ^ 2
  let top := ∑ i ∈ I, w i
  have hdim : k ≤ finrank 𝕜 F := hRank.le.trans (Submodule.finrank_le _)
  have hI : I.card = k := by
    change (Finset.univ.filter fun i : Fin (finrank 𝕜 F) => i.val < k).card = k
    rw [Fin.card_filter_val_lt, min_eq_right hdim]
  have hβ : 0 < β := sq_pos_of_pos ((T.singularValues_pos_iff_lt_finrank_range).mpr (by omega))
  have hweight {a b : ℕ} (hab : a ≤ b) : T.singularValues b ^ 2 ≤ T.singularValues a ^ 2 :=
    (sq_le_sq₀ (T.singularValues_nonneg b) (T.singularValues_nonneg a)).mpr (T.singularValues_antitone hab)
  have high (i : Fin (finrank 𝕜 F)) (hi : β < w i) : i ∈ I := by
    by_contra h
    have h' : k ≤ i.val := Nat.le_of_not_gt (fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    exact (not_lt_of_ge (hweight (by omega : k - 1 ≤ i.val))) hi
  have low (i : Fin (finrank 𝕜 F)) (hi : w i < β) : i ∉ I := by
    intro h
    have h' : i.val < k := (Finset.mem_filter.mp h).2
    exact (not_lt_of_ge (hweight (by omega : i.val ≤ k - 1))) hi
  have mass (S : Submodule 𝕜 F) : (∑ i, t S i) = (finrank 𝕜 S : ℝ) := projection_mass u S
  have coefficients (S : Submodule 𝕜 F) (i : Fin (finrank 𝕜 F)) : 0 ≤ t S i ∧ t S i ≤ 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    have hn := S.norm_starProjection_apply_le (u i)
    rw [u.orthonormal.1 i] at hn
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hn
  have energy (S : Submodule 𝕜 F) : frobenius_sq (projected T S) = ∑ i, w i * t S i :=
    frobenius_sq_projected T S
  have bound (S : Submodule 𝕜 F) (hS : finrank 𝕜 S ≤ k) : frobenius_sq (projected T S) ≤ top := by
    have hM : ∑ i, t S i ≤ (I.card : ℝ) := by rw [mass, hI]; exact_mod_cast hS
    have hid := weighted_projection_deficit I w (t S) β high low
    have hA : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => β < w i), (w i - β) * (1 - t S i) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
        (sub_nonneg.mpr (coefficients S i).2)
    have hB : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => w i < β), (β - w i) * t S i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
        (coefficients S i).1
    rw [energy]
    change (∑ i, w i * t S i) ≤ ∑ i ∈ I, w i
    linarith only [hid, hA, hB, mul_nonneg hβ.le (sub_nonneg.mpr hM)]
  have equality (S : Submodule 𝕜 F) (hS : finrank 𝕜 S ≤ k) :
      frobenius_sq (projected T S) = top ↔
        finrank 𝕜 S = k ∧ (∀ i, β < w i → u i ∈ S) ∧ (∀ i, w i < β → u i ∈ Sᗮ) := by
    have hM : ∑ i, t S i ≤ (I.card : ℝ) := by rw [mass, hI]; exact_mod_cast hS
    rw [energy]
    show (∑ i, w i * t S i) = ∑ i ∈ I, w i ↔ _
    rw [weighted_projection_eq_iff I w (t S) hβ high low (coefficients S) hM, mass, hI]
    simp only [Nat.cast_inj, t, squared_projection_eq_one S (u.orthonormal.1 _), squared_projection_eq_zero]
  let S₀ := leading_subspace T.adjoint k hdim
  have hS₀ : finrank 𝕜 S₀ = k := finrank_leading_subspace T.adjoint k hdim
  have optimal_energy : frobenius_sq (projected T S₀) = top := by
    apply (equality S₀ hS₀.le).mpr
    refine ⟨hS₀, ?_, ?_⟩
    · intro i hi
      exact Submodule.subset_span ⟨⟨i.val, (Finset.mem_filter.mp (high i hi)).2⟩, rfl⟩
    · intro i hi x hx
      have hki : k ≤ i.val := Nat.le_of_not_gt (fun h => low i hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [inner_eq_zero_symm, ← u.repr_apply_apply]
      exact leading_subspace_coordinate_eq_zero T.adjoint k hdim hx i hki
  have rank_projected (S : Submodule 𝕜 F) (hS : finrank 𝕜 S = k) :
      finrank 𝕜 (projected T S).range ≤ k := (Submodule.finrank_mono (projected_range_le T S)).trans hS.le
  have optimal_error : frobenius_sq (T - projected T S₀) = frobenius_sq T - top := by
    linarith only [frobenius_sq_projection_split T S₀, optimal_energy]
  constructor
  · rintro ⟨hB, hopt⟩
    have hbase := hopt (projected T S₀) (rank_projected S₀ hS₀)
    rw [optimal_error] at hbase
    have herror := frobenius_sq_error T B B.range le_rfl
    have henergy := bound B.range hB
    have hd : frobenius_sq (projected T B.range - B) = 0 := by
      linarith only [hbase, herror, henergy, frobenius_sq_nonneg (projected T B.range - B)]
    have hEqEnergy : frobenius_sq (projected T B.range) = top := by
      linarith only [hbase, herror, henergy, hd]
    have hc := (equality B.range hB).mp hEqEnergy
    exact ⟨B.range, hc.1, (sub_eq_zero.mp ((frobenius_sq_eq_zero _).mp hd)).symm, hc.2⟩
  · rintro ⟨S, hS, rfl, hHigh, hLow⟩
    refine ⟨rank_projected S hS, ?_⟩
    intro C hC
    have hEnergy := (equality S hS.le).mpr ⟨hS, hHigh, hLow⟩
    change frobenius_sq (T - projected T S) ≤ frobenius_sq (T - C)
    linarith only [frobenius_sq_projection_split T S, hEnergy, frobenius_sq_error T C C.range le_rfl,
      bound C.range hC, frobenius_sq_nonneg (projected T C.range - C)]

/-- The truncation is the sum of the retained right singular components. -/
theorem truncate_apply (T : E →ₗ[𝕜] F) (k : ℕ) (x : E) :
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank 𝕜 E = _)
    truncate T k x = ∑ i, if i.val < k then (b.repr x i) • T (b i) else 0 := by
  let b := right_basis T
  let P := coordinate_projection T (fun i => i.val < k)
  change T (P x) = ∑ i : Fin (finrank 𝕜 E), if i.val < k then (b.repr x i) • T (b i) else 0
  rw [← b.sum_repr (P x), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, coordinate_projection_repr]
  by_cases h : i.val < k <;> simp [h, b]

/-- The sum of squared singular values is the real trace of the Gram operator. -/
theorem frobenius_sq_eq_gram_trace (T : E →ₗ[𝕜] F) :
    frobenius_sq T = RCLike.re (LinearMap.trace 𝕜 E (T.adjoint ∘ₗ T)) := by
  rw [T.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues (rfl : finrank 𝕜 E = _)]
  simp only [frobenius_sq, T.sq_singularValues_fin rfl]

omit [FiniteDimensional 𝕜 F] in
private theorem orthogonal_of_not_selected {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : OrthonormalBasis κ 𝕜 F) (e : ι → κ) {i : κ} (h : ∀ j, e j ≠ i) :
    u i ∈ (Submodule.span 𝕜 (Set.range (u ∘ e)))ᗮ := by
  intro x hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  rw [← hc, sum_inner]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [inner_smul_left, orthonormal_iff_ite.mp u.orthonormal, h j]

/-- The Frobenius best approximation is unique exactly when there is a strict gap
 between the last retained and the first omitted singular value. -/
theorem exists_unique_frobenius_optimal_iff_gap (T : E →ₗ[𝕜] F) (k : ℕ)
    (hk : 0 < k) (hRank : k < finrank 𝕜 T.range) :
    (∃! B : E →ₗ[𝕜] F, finrank 𝕜 B.range ≤ k ∧
      ∀ C : E →ₗ[𝕜] F, finrank 𝕜 C.range ≤ k → frobenius_sq (T - B) ≤ frobenius_sq (T - C)) ↔
      T.singularValues k < T.singularValues (k - 1) := by
  classical
  let u := left_singular_basis T
  let w (i : Fin (finrank 𝕜 F)) := T.singularValues i ^ 2
  let β := T.singularValues (k - 1) ^ 2
  have hdim : k < finrank 𝕜 F := hRank.trans_le (Submodule.finrank_le _)
  let front : Fin k → Fin (finrank 𝕜 F) := Fin.castLE hdim.le
  let a : Fin (finrank 𝕜 F) := ⟨k - 1, by omega⟩
  let z : Fin (finrank 𝕜 F) := ⟨k, hdim⟩
  let S₀ := Submodule.span 𝕜 (Set.range (u ∘ front))
  let best (B : E →ₗ[𝕜] F) := finrank 𝕜 B.range ≤ k ∧ ∀ C : E →ₗ[𝕜] F,
    finrank 𝕜 C.range ≤ k → frobenius_sq (T - B) ≤ frobenius_sq (T - C)
  have hS₀ : finrank 𝕜 S₀ = k := finrank_leading_subspace T.adjoint k hdim.le
  have order {p q : ℕ} (h : p ≤ q) : T.singularValues q ^ 2 ≤ T.singularValues p ^ 2 :=
    (sq_le_sq₀ (T.singularValues_nonneg q) (T.singularValues_nonneg p)).mpr (T.singularValues_antitone h)
  have upper_index {i : Fin (finrank 𝕜 F)} (hi : β < w i) : i.val < k := by
    by_contra hn
    exact (not_lt_of_ge (order (by omega : k - 1 ≤ i.val))) hi
  have front_weight (i : Fin k) : β ≤ w (front i) := by
    change T.singularValues (k - 1) ^ 2 ≤ T.singularValues i.val ^ 2
    exact order (by omega)
  have selected_optimal (e : Fin k → Fin (finrank 𝕜 F)) (he : Function.Injective e)
      (hHigh : ∀ i, β < w i → i ∈ Set.range e) (hLow : ∀ i, w i < β → i ∉ Set.range e) :
      best (projected T (Submodule.span 𝕜 (Set.range (u ∘ e)))) := by
    apply (is_frobenius_optimal_iff_projection T _ k hk hRank).mpr
    refine ⟨Submodule.span 𝕜 (Set.range (u ∘ e)), ?_, rfl, ?_, ?_⟩
    · rw [finrank_span_eq_card (u.orthonormal.linearIndependent.comp e he), Fintype.card_fin]
    · intro i hi
      obtain ⟨j, rfl⟩ := hHigh i hi
      exact Submodule.subset_span ⟨j, rfl⟩
    · intro i hi
      exact orthogonal_of_not_selected u e fun j hj => hLow i hi ⟨j, hj⟩
  have best₀ : best (projected T S₀) := by
    apply selected_optimal front (Fin.castLE_injective hdim.le)
    · intro i hi
      exact ⟨⟨i.val, upper_index hi⟩, rfl⟩
    · rintro i hi ⟨j, rfl⟩
      exact (not_lt_of_ge (front_weight j)) hi
  change (∃! B, best B) ↔ _
  constructor
  · rintro ⟨B, _, unique⟩
    by_contra hgap
    have heq : T.singularValues (k - 1) = T.singularValues k :=
      le_antisymm (le_of_not_gt hgap) (T.singularValues_antitone (Nat.sub_le k 1))
    have hz : w z = β := by simp [w, z, β, heq]
    let swap : Fin k → Fin (finrank 𝕜 F) := fun i => if i.val = k - 1 then z else front i
    have swap_injective : Function.Injective swap := by
      intro i j h
      have hij := congrArg Fin.val h
      by_cases hi : i.val = k - 1 <;> by_cases hj : j.val = k - 1
      · exact Fin.ext (hi.trans hj.symm)
      · simp [swap, hi, hj, z, front] at hij
        omega
      · simp [swap, hi, hj, z, front] at hij
        omega
      · exact Fin.ext (by simpa [swap, hi, hj, front] using hij)
    let S₁ := Submodule.span 𝕜 (Set.range (u ∘ swap))
    have best₁ : best (projected T S₁) := by
      apply selected_optimal swap swap_injective
      · intro i hi
        have hne : i.val ≠ k - 1 := by
          intro h
          change β < T.singularValues i.val ^ 2 at hi
          rw [h] at hi
          exact (lt_irrefl β) hi
        exact ⟨⟨i.val, upper_index hi⟩, by simp [swap, hne, front]⟩
      · rintro _ hi ⟨i, rfl⟩
        by_cases h : i.val = k - 1
        · simp [swap, h, hz] at hi
        · exact (not_lt_of_ge (front_weight i)) (by simpa only [swap, if_neg h] using hi)
    have h₀ : u a ∈ S₀ := Submodule.subset_span ⟨⟨k - 1, by omega⟩, rfl⟩
    have h₁ : u a ∈ S₁ᗮ := by
      apply orthogonal_of_not_selected u swap
      intro i hi
      have he := congrArg Fin.val hi
      by_cases hh : i.val = k - 1
      · simp [swap, hh, a, z] at he
        omega
      · exact hh (by simpa only [swap, if_neg hh, a, front, Fin.val_castLE] using he)
    have hβ : 0 < β := sq_pos_of_pos (T.singularValues_pos_iff_lt_finrank_range.mpr (by omega))
    have hβK : (↑β : 𝕜) ≠ 0 := by exact_mod_cast hβ.ne'
    let x : E := ((↑β : 𝕜)⁻¹) • T.adjoint (u a)
    have hg : T (T.adjoint (u a)) = (↑β : 𝕜) • u a := left_singular_basis_gram T a
    have hx : T x = u a := by
      change T (((↑β : 𝕜)⁻¹) • T.adjoint (u a)) = u a
      rw [map_smul, hg, smul_smul, inv_mul_cancel₀ hβK, one_smul]
    have hsame := congrArg (fun D : E →ₗ[𝕜] F => D x) ((unique _ best₀).trans (unique _ best₁).symm)
    change S₀.starProjection (T x) = S₁.starProjection (T x) at hsame
    rw [hx, S₀.starProjection_eq_self_iff.mpr h₀, S₁.starProjection_apply_eq_zero_iff.mpr h₁] at hsame
    exact u.orthonormal.linearIndependent.ne_zero a hsame
  · intro hgap
    refine ⟨projected T S₀, best₀, ?_⟩
    intro B hB
    obtain ⟨S, hS, hB_eq, _, hLow⟩ := (is_frobenius_optimal_iff_projection T B k hk hRank).mp hB
    have hβ : T.singularValues k ^ 2 < β :=
      (sq_lt_sq₀ (T.singularValues_nonneg k) (T.singularValues_nonneg (k - 1))).mpr hgap
    have hle : S ≤ S₀ := by
      intro x hx
      rw [← u.sum_repr x]
      apply S₀.sum_mem
      intro i _
      by_cases hi : i.val < k
      · exact S₀.smul_mem _ (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
      · have hw : w i < β := (order (Nat.le_of_not_gt hi)).trans_lt hβ
        have hor : u i ∈ Sᗮ := hLow i hw
        have hcoord : u.repr x i = 0 := by
          rw [u.repr_apply_apply, inner_eq_zero_symm]
          exact S.inner_right_of_mem_orthogonal hx hor
        simp [hcoord]
    have hSS : S = S₀ := Submodule.eq_of_le_of_finrank_eq hle (hS.trans hS₀.symm)
    rw [hB_eq, hSS]
    rfl

/-- With a positive first singular value, the rank-one truncation uses the first
 right singular vector and the unit output vector in its image direction. -/
theorem truncate_one_rank_one_formula (T : E →ₗ[𝕜] F)
    (hE : 0 < finrank 𝕜 E) (hσ : 0 < T.singularValues 0) :
    let v := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank 𝕜 E = _) ⟨0, hE⟩
    ‖v‖ = 1 ∧ ∃ u : F, ‖u‖ = 1 ∧
      (∀ x, truncate T 1 x = ((↑(T.singularValues 0) : 𝕜) * ⟪v, x⟫_𝕜) • u) := by
  let i : Fin (finrank 𝕜 E) := ⟨0, hE⟩
  let v := right_basis T i
  let σ : 𝕜 := ↑(T.singularValues 0)
  let u := σ⁻¹ • T v
  change ‖v‖ = 1 ∧ ∃ u : F, ‖u‖ = 1 ∧
    (∀ x, truncate T 1 x = (σ * ⟪v, x⟫_𝕜) • u)
  have hσK : σ ≠ 0 := by
    change (↑(T.singularValues 0) : 𝕜) ≠ 0
    exact_mod_cast hσ.ne'
  refine ⟨(right_basis T).orthonormal.1 i, u, ?_, ?_⟩
  · change ‖σ⁻¹ • T v‖ = 1
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hσ, right_basis_image_norm T i]
    exact inv_mul_cancel₀ hσ.ne'
  · intro x
    rw [truncate_apply T 1 x]
    rw [Finset.sum_eq_single i]
    · change (if i.val < 1 then ((right_basis T).repr x i) • T v else 0) =
        (σ * ⟪v, x⟫_𝕜) • u
      rw [if_pos Nat.zero_lt_one, (right_basis T).repr_apply_apply]
      change ⟪v, x⟫_𝕜 • T v = (σ * ⟪v, x⟫_𝕜) • (σ⁻¹ • T v)
      rw [smul_smul, mul_comm σ, mul_assoc, mul_inv_cancel₀ hσK, mul_one]
    · intro j _ hj
      have hz : ¬j.val < 1 := by
        intro h
        apply hj
        apply Fin.ext
        change j.val = 0
        omega
      rw [if_neg hz]
    · simp

end MathLibrary.LinearAlgebra.LowRankApproximation
