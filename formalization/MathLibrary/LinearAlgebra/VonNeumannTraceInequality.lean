import MathLibrary.LinearAlgebra.DoublySubstochasticRearrangement
import MathLibrary.LinearAlgebra.SingularValuePerturbation
import Mathlib.Analysis.InnerProductSpace.Trace

namespace MathLibrary.LinearAlgebra

open Module
open InnerProductSpace
open SingularValuePerturbation
open scoped BigOperators InnerProductSpace Matrix

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem overlap_sum_le_one {r : ℕ} {left : Fin r → F} {right : Fin r → E}
    (hl : Orthonormal 𝕜 left) (hr : Orthonormal 𝕜 right) {x : F} {y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∑ j, ‖⟪left j, x⟫_𝕜‖ * ‖⟪right j, y⟫_𝕜‖ ≤ 1 := by
  have hab (j : Fin r) :
      2 * (‖⟪left j, x⟫_𝕜‖ * ‖⟪right j, y⟫_𝕜‖) ≤
        ‖⟪left j, x⟫_𝕜‖ ^ 2 + ‖⟪right j, y⟫_𝕜‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖⟪left j, x⟫_𝕜‖ - ‖⟪right j, y⟫_𝕜‖)]
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hab j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hleft := hl.sum_inner_products_le (s := Finset.univ) x
  have hright := hr.sum_inner_products_le (s := Finset.univ) y
  rw [hx, one_pow] at hleft
  rw [hy, one_pow] at hright
  linarith only [hs, hleft, hright]

private theorem overlap_doubly_substochastic {r : ℕ}
    {u p : Fin r → F} {v q : Fin r → E}
    (hu : Orthonormal 𝕜 u) (hp : Orthonormal 𝕜 p)
    (hv : Orthonormal 𝕜 v) (hq : Orthonormal 𝕜 q) :
    DoublySubstochastic (fun i j ↦ ‖⟪u i, p j⟫_𝕜‖ * ‖⟪q j, v i⟫_𝕜‖) := by
  refine ⟨fun i j => mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_, ?_⟩
  · intro i
    simp_rw [norm_inner_symm (u i)]
    exact overlap_sum_le_one hp hq (hu.norm_eq_one i) (hv.norm_eq_one i)
  · intro j
    simp_rw [norm_inner_symm (q j)]
    exact overlap_sum_le_one hu hv (hp.norm_eq_one j) (hq.norm_eq_one j)

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

private theorem positive_singular_frame_expansion (T : E →ₗ[𝕜] F) :
    let frame := canonical_leading_singular_frame T (finrank 𝕜 T.range) le_rfl
    T = ∑ i : Fin (finrank 𝕜 T.range), (T.singularValues i : 𝕜) • (rankOne 𝕜 (frame.left i) (frame.right i)).toLinearMap := by
  classical
  let k := finrank 𝕜 T.range
  let frame := canonical_leading_singular_frame T k le_rfl
  change T = ∑ i : Fin k, (T.singularValues i : 𝕜) • (rankOne 𝕜 (frame.left i) (frame.right i)).toLinearMap
  have left_mem (i : Fin k) : frame.left i ∈ T.range := by
    have hσ : (T.singularValues i : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (T.singularValues_pos_iff_lt_finrank_range.mpr i.isLt).ne'
    have hx := T.range.smul_mem (T.singularValues i : 𝕜)⁻¹ (T.mem_range_self (frame.right i))
    rwa [frame.apply_right, smul_smul, inv_mul_cancel₀ hσ, one_smul] at hx
  -- These orthonormal vectors form a basis of the range because there are exactly k.
  let leftInRange (i : Fin k) : T.range := ⟨frame.left i, left_mem i⟩
  have hOrtho : Orthonormal 𝕜 leftInRange :=
    T.range.subtypeₗᵢ.orthonormal_comp_iff.mp frame.left_orthonormal
  have hSpan : Submodule.span 𝕜 (Set.range leftInRange) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hOrtho.linearIndependent, Fintype.card_fin]
  let basis := OrthonormalBasis.mk hOrtho hSpan.ge
  have basis_eq (i : Fin k) : basis i = leftInRange i := by
    exact congrFun (OrthonormalBasis.coe_mk hOrtho hSpan.ge) i
  ext x
  let y : T.range := ⟨T x, T.mem_range_self x⟩
  have hsum := congrArg (fun z : T.range => (z : F)) (basis.sum_repr' y)
  simp only [Submodule.coe_sum, Submodule.coe_smul, basis_eq, Submodule.coe_inner] at hsum
  change (∑ i, ⟪frame.left i, T x⟫_𝕜 • frame.left i) = T x at hsum
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply]
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← T.adjoint_inner_left, frame.adjoint_apply_left, inner_smul_left, starRingEnd_apply,
    RCLike.star_def, RCLike.conj_ofReal, smul_smul]

private theorem extend_initial_orthonormal {k r : ℕ} (hkr : k ≤ r)
    (hr : r ≤ finrank 𝕜 E) {v : Fin k → E} (hv : Orthonormal 𝕜 v) :
    ∃ w : Fin r → E, Orthonormal 𝕜 w ∧ ∀ i : Fin k, w (Fin.castLE hkr i) = v i := by
  classical
  let s : Set (Fin (finrank 𝕜 E)) := {i | i.val < k}
  let initial (i : Fin (finrank 𝕜 E)) : E :=
    if hi : i.val < k then v ⟨i.val, hi⟩ else 0
  let restrictIndex (i : s) : Fin k := ⟨i.val.val, i.prop⟩
  have he : Function.Injective restrictIndex :=
    fun _ _ hij => Subtype.ext (Fin.ext (congrArg (fun j : Fin k => j.val) hij))
  have h : Orthonormal 𝕜 (s.restrict initial) := by
    convert hv.comp restrictIndex he using 1
    funext i
    exact dif_pos i.prop
  obtain ⟨w, hw⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : finrank 𝕜 E = Fintype.card (Fin (finrank 𝕜 E))) h
  refine ⟨w ∘ Fin.castLE hr, w.orthonormal.comp _ (Fin.castLE_injective hr), ?_⟩
  intro i
  change w (Fin.castLE hr (Fin.castLE hkr i)) = v i
  rw [hw _ (show i.val < k from i.isLt)]
  exact dif_pos i.isLt

private theorem exists_thin_singular_expansion (T : E →ₗ[𝕜] F) :
    let r := min (finrank 𝕜 F) (finrank 𝕜 E)
    ∃ (left : Fin r → F) (right : Fin r → E),
      Orthonormal 𝕜 left ∧ Orthonormal 𝕜 right ∧
      T = ∑ i : Fin r, (T.singularValues i : 𝕜) • (rankOne 𝕜 (left i) (right i)).toLinearMap := by
  classical
  let k := finrank 𝕜 T.range
  let frame := canonical_leading_singular_frame T k le_rfl
  let r := min (finrank 𝕜 F) (finrank 𝕜 E)
  have hkr : k ≤ r := le_min T.range.finrank_le T.finrank_range_le
  obtain ⟨left, hleft, hleft_eq⟩ := extend_initial_orthonormal hkr (min_le_left _ _)
    frame.left_orthonormal
  obtain ⟨right, hright, hright_eq⟩ := extend_initial_orthonormal hkr (min_le_right _ _)
    frame.right_orthonormal
  refine ⟨left, right, hleft, hright, ?_⟩
  -- The completed vectors contribute zero beyond the rank.
  let term (i : Fin r) : E →ₗ[𝕜] F :=
    (T.singularValues i : 𝕜) • (rankOne 𝕜 (left i) (right i)).toLinearMap
  let e := Fin.castLEEmb hkr
  change T = ∑ i, term i
  rw [← Finset.sum_subset (f := term) (Finset.subset_univ (Finset.univ.map e)) ?_,
    Finset.sum_map, positive_singular_frame_expansion T]
  · apply Finset.sum_congr rfl
    intro i _
    change (T.singularValues i : 𝕜) • (rankOne 𝕜 (frame.left i) (frame.right i)).toLinearMap =
      (T.singularValues i : 𝕜) •
        (rankOne 𝕜 (left (Fin.castLE hkr i)) (right (Fin.castLE hkr i))).toLinearMap
    rw [hleft_eq, hright_eq]
  · intro i _ hi
    have hik : k ≤ i.val := by
      by_contra! h
      exact hi (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hzero := T.singularValues_eq_zero_iff_le_finrank_range.mpr hik
    simp [term, hzero]

private theorem trace_adjoint_comp_of_expansions {r : ℕ} {S T : E →ₗ[𝕜] F}
    {u p : Fin r → F} {v q : Fin r → E} {a b : Fin r → ℝ}
    (hS : S = ∑ i, (a i : 𝕜) • (rankOne 𝕜 (u i) (v i)).toLinearMap)
    (hT : T = ∑ j, (b j : 𝕜) • (rankOne 𝕜 (p j) (q j)).toLinearMap) :
    LinearMap.trace 𝕜 E (S.adjoint ∘ₗ T) =
      ∑ i, ∑ j, (a i : 𝕜) * (b j : 𝕜) * (⟪u i, p j⟫_𝕜 * ⟪q j, v i⟫_𝕜) := by
  letI := FiniteDimensional.complete 𝕜 E
  letI := FiniteDimensional.complete 𝕜 F
  have hAdj : S.adjoint = ∑ i, (a i : 𝕜) • (rankOne 𝕜 (v i) (u i)).toLinearMap := by
    rw [hS, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smulₛₗ, starRingEnd_apply, RCLike.star_def, RCLike.conj_ofReal]
    congr 1
    change (ContinuousLinearMap.adjoint (rankOne 𝕜 (u i) (v i))).toLinearMap =
      (rankOne 𝕜 (v i) (u i)).toLinearMap
    rw [adjoint_rankOne]
  let R (i : Fin r) := (a i : 𝕜) • (rankOne 𝕜 (v i) (u i)).toLinearMap
  let P (j : Fin r) := (b j : 𝕜) • (rankOne 𝕜 (p j) (q j)).toLinearMap
  have hProduct : (∑ i, R i) ∘ₗ (∑ j, P j) = ∑ i, ∑ j, R i ∘ₗ P j := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_comm
  change S.adjoint = ∑ i, R i at hAdj
  change T = ∑ j, P j at hT
  rw [hAdj, hT, hProduct]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [R, P]
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← ContinuousLinearMap.coe_comp,
    rankOne_comp_rankOne]
  change LinearMap.trace 𝕜 E
    ((a i : 𝕜) • (b j : 𝕜) • ⟪u i, p j⟫_𝕜 • (rankOne 𝕜 (v i) (q j)).toLinearMap) = _
  simp only [map_smul, trace_rankOne, smul_eq_mul, mul_assoc]

private theorem trace_adjoint_comp_le (S T : E →ₗ[𝕜] F) :
    ‖LinearMap.trace 𝕜 E (S.adjoint ∘ₗ T)‖ ≤
      ∑ i : Fin (min (finrank 𝕜 F) (finrank 𝕜 E)), S.singularValues i * T.singularValues i := by
  let r := min (finrank 𝕜 F) (finrank 𝕜 E)
  obtain ⟨u, v, hu, hv, hS⟩ := exists_thin_singular_expansion S
  obtain ⟨p, q, hp, hq, hT⟩ := exists_thin_singular_expansion T
  let D : Matrix (Fin r) (Fin r) ℝ := fun i j ↦ ‖⟪u i, p j⟫_𝕜‖ * ‖⟪q j, v i⟫_𝕜‖
  let a (i : Fin r) := S.singularValues i
  let b (i : Fin r) := T.singularValues i
  have ha (i : Fin r) : 0 ≤ a i := S.singularValues_nonneg _
  have hb (i : Fin r) : 0 ≤ b i := T.singularValues_nonneg _
  rw [trace_adjoint_comp_of_expansions hS hT]
  calc
    _ ≤ ∑ i, ∑ j, ‖(a i : 𝕜) * (b j : 𝕜) * (⟪u i, p j⟫_𝕜 * ⟪q j, v i⟫_𝕜)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = ∑ i, ∑ j, a i * b j * D i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (ha i), abs_of_nonneg (hb j), D]
    _ ≤ ∑ i, a i * b i :=
      doubly_substochastic_rearrangement (overlap_doubly_substochastic hu hp hv hq)
        (fun _ _ h => S.singularValues_antitone h) (fun _ _ h => T.singularValues_antitone h) ha hb

/-- The von Neumann trace inequality over the real or complex field.
The singular values are Mathlib's ordered values of the corresponding Euclidean maps.
Math Workspace anchor: h-46a1a198931bebb4 -/
theorem von_neumann_trace_inequality {m n : ℕ} (A B : Matrix (Fin m) (Fin n) 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ ∑ i : Fin (min m n),
      A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues i := by
  have hTrace :
      LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin n))
        (A.toEuclideanLin.adjoint ∘ₗ B.toEuclideanLin) = (Aᴴ * B).trace := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp_rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [← Matrix.toLin_mul, LinearMap.trace_eq_matrix_trace 𝕜
        (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis, LinearMap.toMatrix_toLin]
  have h := trace_adjoint_comp_le A.toEuclideanLin B.toEuclideanLin
  rw [hTrace] at h
  have hdim : min (finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)))
      (finrank 𝕜 (EuclideanSpace 𝕜 (Fin n))) = min m n := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact h.trans_eq (congrArg (fun d : ℕ => ∑ i : Fin d,
    A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues i) hdim)

/-- The transpose and absolute value formulation for real matrices in Theorem 167.2.
Math Workspace anchor: h-46a1a198931bebb4 -/
theorem von_neumann_trace_inequality_real {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    |(Aᵀ * B).trace| ≤ ∑ i : Fin (min m n),
      A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues i := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Real.norm_eq_abs] using
    von_neumann_trace_inequality A B

end MathLibrary.LinearAlgebra
