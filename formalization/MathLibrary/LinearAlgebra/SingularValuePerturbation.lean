import MathLibrary.LinearAlgebra.LowRankApproximation
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra.SingularValuePerturbation

open Module Matrix
open scoped InnerProductSpace
open MathLibrary.LinearAlgebra.LowRankApproximation

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private theorem singular_value_le_add_error (A B : E →ₗ[𝕜] F) (j : ℕ) :
    B.singularValues j ≤ A.singularValues j + ‖(B - A).toContinuousLinearMap‖ := by
  by_cases hj : j < finrank 𝕜 E
  · obtain ⟨S, hS, hB⟩ := (singular_value_is_greatest_least_unit_image_length B j hj).1
    have hdim : 0 < finrank 𝕜 S := by rw [hS]; omega
    obtain ⟨a, ha⟩ := exists_least_unit_image_length A S hdim
    obtain ⟨x, hx, hunit, hAx⟩ := ha.1
    have hAx' : a ≤ A.singularValues j :=
      (singular_value_is_greatest_least_unit_image_length A j hj).2 ⟨S, hS, ha⟩
    have herror := (B - A).toContinuousLinearMap.le_opNorm x
    change ‖(B - A) x‖ ≤ _ at herror
    rw [hunit, mul_one] at herror
    calc
      B.singularValues j ≤ ‖B x‖ := hB.2 ⟨x, hx, hunit, rfl⟩
      _ = ‖A x + (B - A) x‖ := by rw [LinearMap.sub_apply, add_sub_cancel]
      _ ≤ ‖A x‖ + ‖(B - A) x‖ := norm_add_le _ _
      _ ≤ A.singularValues j + ‖(B - A).toContinuousLinearMap‖ :=
        add_le_add (hAx.trans_le hAx') herror
  · rw [B.singularValues_of_finrank_le (Nat.le_of_not_gt hj)]
    exact add_nonneg (A.singularValues_nonneg _) (norm_nonneg _)

/-- “奇异值的扰动界”, with Mathlib's zero-padded indexing for rectangular operators. -/
theorem abs_singular_value_sub_le (A B : E →ₗ[𝕜] F) (j : ℕ) :
    |B.singularValues j - A.singularValues j| ≤ ‖(B - A).toContinuousLinearMap‖ := by
  have hAB := singular_value_le_add_error A B j
  have hBA := singular_value_le_add_error B A j
  rw [show A - B = -(B - A) by abel, map_neg, norm_neg] at hBA
  rw [abs_le]
  constructor <;> linarith only [hAB, hBA]

/-- A strict threshold separated from every singular value gives the same numerical rank. -/
theorem numerical_rank_eq_of_threshold_gap (A B : E →ₗ[𝕜] F) (τ : ℝ)
    (h : ∀ j < min (finrank 𝕜 E) (finrank 𝕜 F),
      ‖(B - A).toContinuousLinearMap‖ < |A.singularValues j - τ|) :
    ((Finset.range (min (finrank 𝕜 E) (finrank 𝕜 F))).filter
      (fun j => τ < B.singularValues j)).card =
    ((Finset.range (min (finrank 𝕜 E) (finrank 𝕜 F))).filter
      (fun j => τ < A.singularValues j)).card := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  have hg := h j (Finset.mem_range.mp hj)
  obtain ⟨h₁, h₂⟩ := abs_le.mp (abs_singular_value_sub_le A B j)
  by_cases ha : τ < A.singularValues j
  · rw [abs_of_pos (sub_pos.mpr ha)] at hg
    have hb : τ < B.singularValues j := by linarith
    exact iff_of_true hb ha
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt ha))] at hg
    have hb : ¬τ < B.singularValues j := by linarith
    exact iff_of_false hb ha

/-- A spectral gap loses at most twice the perturbation size, also at the zero-padded boundary. -/
theorem singular_value_gap_lower_bound (A B : E →ₗ[𝕜] F) (k : ℕ) :
    A.singularValues (k - 1) - A.singularValues k - 2 * ‖(B - A).toContinuousLinearMap‖ ≤
      B.singularValues (k - 1) - B.singularValues k := by
  obtain ⟨h₁, _⟩ := abs_le.mp (abs_singular_value_sub_le A B (k - 1))
  obtain ⟨_, h₂⟩ := abs_le.mp (abs_singular_value_sub_le A B k)
  linarith only [h₁, h₂]

/-- At less than half the original gap the perturbed cutoff still lies in a strict gap. -/
theorem singular_value_gap_persists (A B : E →ₗ[𝕜] F) (k : ℕ)
    (he : ‖(B - A).toContinuousLinearMap‖ <
      (A.singularValues (k - 1) - A.singularValues k) / 2) :
    B.singularValues k < B.singularValues (k - 1) := by
  linarith only [he, singular_value_gap_lower_bound A B k]

/-- The off-diagonal Hermitian dilation on the Euclidean direct sum, with the output first. -/
noncomputable def hermitian_dilation (A : E →ₗ[𝕜] F) :
    WithLp 2 (F × E) →ₗ[𝕜] WithLp 2 (F × E) :=
  LinearMap.withLpMap 2 ((A ∘ₗ LinearMap.snd 𝕜 F E).prod
    (A.adjoint ∘ₗ LinearMap.fst 𝕜 F E))

@[simp]
theorem hermitian_dilation_apply (A : E →ₗ[𝕜] F) (x : WithLp 2 (F × E)) :
    hermitian_dilation A x = WithLp.toLp 2 (A x.snd, A.adjoint x.fst) := rfl

theorem hermitian_dilation_is_symmetric (A : E →ₗ[𝕜] F) :
    (hermitian_dilation A).IsSymmetric := by
  intro x y
  change ⟪A x.snd, y.fst⟫_𝕜 + ⟪A.adjoint x.fst, y.snd⟫_𝕜 =
    ⟪x.fst, A y.snd⟫_𝕜 + ⟪x.snd, A.adjoint y.fst⟫_𝕜
  rw [A.adjoint_inner_left, A.adjoint_inner_right]
  exact add_comm _ _

theorem hermitian_dilation_sub (A B : E →ₗ[𝕜] F) :
    hermitian_dilation (B - A) = hermitian_dilation B - hermitian_dilation A := by
  ext x
  apply WithLp.ofLp_injective
  change ((B - A) x.snd, (B - A).adjoint x.fst) =
    (B x.snd - A x.snd, B.adjoint x.fst - A.adjoint x.fst)
  rw [map_sub]
  rfl

/-- The balanced scaling of two directions in the Euclidean direct sum. -/
noncomputable def balanced_vector (u : F) (v : E) : WithLp 2 (F × E) :=
  (↑((Real.sqrt 2)⁻¹) : 𝕜) • WithLp.toLp 2 (u, v)

theorem hermitian_dilation_apply_balanced_vector (A : E →ₗ[𝕜] F) {u : F} {v : E} {s : ℝ}
    (h₁ : A v = (s : 𝕜) • u) (h₂ : A.adjoint u = (s : 𝕜) • v) :
    hermitian_dilation A (balanced_vector (𝕜 := 𝕜) u v) = (s : 𝕜) • balanced_vector (𝕜 := 𝕜) u v := by
  have h : hermitian_dilation A (WithLp.toLp 2 (u, v)) =
      (s : 𝕜) • WithLp.toLp 2 (u, v) := by
    apply WithLp.ofLp_injective
    exact Prod.ext h₁ h₂
  rw [balanced_vector, map_smul, h, smul_comm (↑((Real.sqrt 2)⁻¹) : 𝕜) (s : 𝕜)]

theorem hermitian_dilation_apply_balanced_vector_neg (A : E →ₗ[𝕜] F) {u : F} {v : E} {s : ℝ}
    (h₁ : A v = (s : 𝕜) • u) (h₂ : A.adjoint u = (s : 𝕜) • v) :
    hermitian_dilation A (balanced_vector (𝕜 := 𝕜) u (-v)) = (↑(-s) : 𝕜) • balanced_vector (𝕜 := 𝕜) u (-v) := by
  apply hermitian_dilation_apply_balanced_vector
  · simp [h₁, neg_smul]
  · simp [h₂]

theorem hermitian_dilation_mem_ker (A : E →ₗ[𝕜] F) (x : WithLp 2 (F × E)) :
    x ∈ (hermitian_dilation A).ker ↔ x.fst ∈ A.adjoint.ker ∧ x.snd ∈ A.ker := by
  simp only [LinearMap.mem_ker, hermitian_dilation_apply]
  constructor
  · intro h
    exact ⟨congrArg (fun y : WithLp 2 (F × E) => y.snd) h,
      congrArg (fun y : WithLp 2 (F × E) => y.fst) h⟩
  · rintro ⟨h₁, h₂⟩
    apply WithLp.ofLp_injective
    exact Prod.ext h₂ h₁

private noncomputable def hermitian_dilation_ker_equiv (A : E →ₗ[𝕜] F) :
    (hermitian_dilation A).ker ≃ₗ[𝕜] A.adjoint.ker × A.ker where
  toFun x :=
    (⟨x.val.fst, ((hermitian_dilation_mem_ker A x).mp x.prop).1⟩,
      ⟨x.val.snd, ((hermitian_dilation_mem_ker A x).mp x.prop).2⟩)
  invFun x := ⟨WithLp.toLp 2 (x.1, x.2),
    (hermitian_dilation_mem_ker A _).mpr ⟨x.1.prop, x.2.prop⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Zero eigenvectors account for the full rectangular excess, as well as both kernels. -/
theorem finrank_ker_hermitian_dilation (A : E →ₗ[𝕜] F) :
    finrank 𝕜 (hermitian_dilation A).ker + 2 * finrank 𝕜 A.range =
      finrank 𝕜 F + finrank 𝕜 E := by
  rw [(hermitian_dilation_ker_equiv A).finrank_eq, Module.finrank_prod]
  have hA := A.finrank_range_add_finrank_ker
  have hAdj := A.adjoint.finrank_range_add_finrank_ker
  rw [A.finrank_range_adjoint] at hAdj
  omega

/-- The Euclidean operator norm is preserved by the Hermitian dilation. -/
theorem operator_norm_hermitian_dilation (A : E →ₗ[𝕜] F) :
    ‖(hermitian_dilation A).toContinuousLinearMap‖ = ‖A.toContinuousLinearMap‖ := by
  haveI := FiniteDimensional.complete 𝕜 E
  haveI := FiniteDimensional.complete 𝕜 F
  have hAdj : ‖A.adjoint.toContinuousLinearMap‖ = ‖A.toContinuousLinearMap‖ := by
    rw [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map]
  apply le_antisymm
  · apply (hermitian_dilation A).toContinuousLinearMap.opNorm_le_bound (norm_nonneg _)
    intro x
    change ‖hermitian_dilation A x‖ ≤ ‖A.toContinuousLinearMap‖ * ‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    change ‖A x.snd‖ ^ 2 + ‖A.adjoint x.fst‖ ^ 2 ≤
      ‖A.toContinuousLinearMap‖ ^ 2 * ‖x.fst‖ ^ 2 + ‖A.toContinuousLinearMap‖ ^ 2 * ‖x.snd‖ ^ 2
    have h₁ : ‖A x.snd‖ ≤ ‖A.toContinuousLinearMap‖ * ‖x.snd‖ :=
      A.toContinuousLinearMap.le_opNorm x.snd
    have h₂ : ‖A.adjoint x.fst‖ ≤ ‖A.toContinuousLinearMap‖ * ‖x.fst‖ := by
      rw [← hAdj]
      exact A.adjoint.toContinuousLinearMap.le_opNorm x.fst
    calc
      _ ≤ (‖A.toContinuousLinearMap‖ * ‖x.snd‖) ^ 2 +
          (‖A.toContinuousLinearMap‖ * ‖x.fst‖) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (pow_le_pow_left₀ (norm_nonneg _) h₂ _)
      _ = _ := by rw [mul_pow, mul_pow, add_comm]
  · apply A.toContinuousLinearMap.opNorm_le_bound (norm_nonneg _)
    intro x
    have h := (hermitian_dilation A).toContinuousLinearMap.le_opNorm
      (WithLp.toLp 2 (0, x) : WithLp 2 (F × E))
    have hnorm (z : WithLp 2 (F × E)) : ‖z‖ = Real.sqrt (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]
    change ‖hermitian_dilation A (WithLp.toLp 2 (0, x))‖ ≤
      ‖(hermitian_dilation A).toContinuousLinearMap‖ * ‖(WithLp.toLp 2 (0, x) : WithLp 2 (F × E))‖ at h
    rw [hermitian_dilation_apply, hnorm (WithLp.toLp 2 _), hnorm (WithLp.toLp 2 (0, x))] at h
    simpa [Real.sqrt_sq (norm_nonneg _)] using h

private theorem gram_action (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    T.adjoint (T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)) =
      (↑(T.singularValues i ^ 2) : 𝕜) • T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i := by
  rw [T.sq_singularValues_fin rfl i]
  exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i

private theorem image_norm_of_right_basis (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    ‖T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)‖ = T.singularValues i := by
  let v := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i
  have hunit : ‖v‖ = 1 := (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).orthonormal.1 i
  have heigen : T.adjoint (T v) = (↑(T.singularValues i ^ 2) : 𝕜) • v := gram_action T i
  apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp
  change ‖T v‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜) (T v), ← T.adjoint_inner_right, heigen, inner_smul_right,
    RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner, hunit, one_pow, mul_one]

/-- A separated Sylvester operator controls the operator norm through its largest singular
direction. The two inequalities describe the real parts of the two quadratic forms. -/
theorem norm_le_separated_sylvester (D : F →ₗ[𝕜] F) (L : E →ₗ[𝕜] E)
    (X : E →ₗ[𝕜] F) {a b : ℝ} (hab : b < a)
    (hD : ∀ x, RCLike.re ⟪X x, D (X x)⟫_𝕜 ≤ b * ‖X x‖ ^ 2)
    (hL : ∀ x, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_𝕜) :
    ‖X.toContinuousLinearMap‖ ≤ ‖(X ∘ₗ L - D ∘ₗ X).toContinuousLinearMap‖ / (a - b) := by
  let R := X ∘ₗ L - D ∘ₗ X
  let s := X.singularValues 0
  have hs0 : 0 ≤ s := X.singularValues_nonneg 0
  rw [operator_norm_eq_first_singular_value]
  change s ≤ ‖R.toContinuousLinearMap‖ / (a - b)
  by_cases hs : s = 0
  · rw [hs]
    exact div_nonneg (norm_nonneg _) (sub_pos.mpr hab).le
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hdim : 0 < finrank 𝕜 E :=
      (X.singularValues_pos_iff_lt_finrank_range.mp hspos).trans_le X.finrank_range_le
    let i : Fin (finrank 𝕜 E) := ⟨0, hdim⟩
    let v := X.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i
    have hv : ‖v‖ = 1 := (X.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).orthonormal.1 i
    have hXv : ‖X v‖ = s := image_norm_of_right_basis X i
    have hGram : X.adjoint (X v) = (↑(s ^ 2) : 𝕜) • v := gram_action X i
    have hInner : RCLike.re ⟪X v, R v⟫_𝕜 =
        s ^ 2 * RCLike.re ⟪v, L v⟫_𝕜 - RCLike.re ⟪X v, D (X v)⟫_𝕜 := by
      change RCLike.re ⟪X v, X (L v) - D (X v)⟫_𝕜 = _
      rw [inner_sub_right, map_sub, ← X.adjoint_inner_left, hGram, inner_smul_left]
      rw [starRingEnd_apply, RCLike.star_def, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    have hUpper : RCLike.re ⟪X v, R v⟫_𝕜 ≤ s * ‖R.toContinuousLinearMap‖ := by
      have hR := R.toContinuousLinearMap.le_opNorm v
      change ‖R v‖ ≤ ‖R.toContinuousLinearMap‖ * ‖v‖ at hR
      rw [hv, mul_one] at hR
      rw [← hXv]
      exact (re_inner_le_norm (𝕜 := 𝕜) _ _).trans
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    have hLowL := hL v
    rw [hv, one_pow, mul_one] at hLowL
    have hUpD := hD v
    rw [hXv] at hUpD
    have hLow : s * (s * (a - b)) ≤ RCLike.re ⟪X v, R v⟫_𝕜 := by
      rw [hInner, show s * (s * (a - b)) = s ^ 2 * a - b * s ^ 2 by ring]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hLowL (sq_nonneg s)) hUpD
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr
      (le_of_mul_le_mul_left (hLow.trans hUpper) hspos)


/-- The sum of all eigenspaces strictly above a real cutoff. -/
noncomputable def spectral_upper_space (H : E →ₗ[𝕜] E) (hH : H.IsSymmetric) (b : ℝ) :
    Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun i : {i : Fin (finrank 𝕜 E) // b < hH.eigenvalues rfl i} =>
    hH.eigenvectorBasis rfl i.val)

private theorem spectral_upper_space_eigenvector_mem (H : E →ₗ[𝕜] E)
    (hH : H.IsSymmetric) {b : ℝ} (i : Fin (finrank 𝕜 E)) (hi : b < hH.eigenvalues rfl i) :
    hH.eigenvectorBasis rfl i ∈ spectral_upper_space H hH b :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

private theorem spectral_upper_space_invariant (H : E →ₗ[𝕜] E) (hH : H.IsSymmetric) (b : ℝ) :
    ∀ x ∈ spectral_upper_space H hH b, H x ∈ spectral_upper_space H hH b := by
  change spectral_upper_space H hH b ≤ (spectral_upper_space H hH b).comap H
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change H (hH.eigenvectorBasis rfl i.val) ∈ spectral_upper_space H hH b
  rw [hH.apply_eigenvectorBasis]
  exact (spectral_upper_space H hH b).smul_mem _
    (spectral_upper_space_eigenvector_mem H hH i.val i.prop)

omit [FiniteDimensional 𝕜 E] in
private theorem orthogonal_invariant_of_symmetric (H : E →ₗ[𝕜] E) (hH : H.IsSymmetric)
    (S : Submodule 𝕜 E) (hS : ∀ x ∈ S, H x ∈ S) (x : E) (hx : x ∈ Sᗮ) : H x ∈ Sᗮ := by
  refine (S.mem_orthogonal _).mpr fun z hz => ?_
  rw [← hH]
  exact S.inner_right_of_mem_orthogonal (hS z hz) hx

private theorem star_projection_commutes_of_invariant (H : E →ₗ[𝕜] E)
    (hH : H.IsSymmetric) (S : Submodule 𝕜 E) (hS : ∀ x ∈ S, H x ∈ S) (x : E) :
    S.starProjection (H x) = H (S.starProjection x) := by
  apply S.eq_starProjection_of_mem_orthogonal (hS _ (S.starProjection_apply_mem x))
  rw [← map_sub]
  exact orthogonal_invariant_of_symmetric H hH S hS _
    (S.sub_starProjection_mem_orthogonal x)

private theorem symmetric_quadratic_formula (H : E →ₗ[𝕜] E) (hH : H.IsSymmetric) (x : E) :
    RCLike.re ⟪x, H x⟫_𝕜 =
      ∑ i, hH.eigenvalues rfl i * ‖(hH.eigenvectorBasis rfl).repr x i‖ ^ 2 := by
  rw [← (hH.eigenvectorBasis rfl).repr.inner_map_map, PiLp.inner_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hH.eigenvectorBasis_apply_self_apply]
  change RCLike.re ⟪(hH.eigenvectorBasis rfl).repr x i,
    (↑(hH.eigenvalues rfl i) : 𝕜) • (hH.eigenvectorBasis rfl).repr x i⟫_𝕜 = _
  rw [inner_smul_right, RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]

theorem quadratic_le_on_spectral_upper_space_orthogonal (H : E →ₗ[𝕜] E)
    (hH : H.IsSymmetric) (b : ℝ) (x : E) (hx : x ∈ (spectral_upper_space H hH b)ᗮ) :
    RCLike.re ⟪x, H x⟫_𝕜 ≤ b * ‖x‖ ^ 2 := by
  rw [symmetric_quadratic_formula H hH, ← (hH.eigenvectorBasis rfl).repr.norm_map x,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : b < hH.eigenvalues rfl i
  · have hz := (spectral_upper_space H hH b).inner_right_of_mem_orthogonal
      (spectral_upper_space_eigenvector_mem H hH i hi) hx
    rw [(hH.eigenvectorBasis rfl).repr_apply_apply, hz]
    simp
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg _)

private theorem spectral_upper_space_mem_of_eigen (H : E →ₗ[𝕜] E) (hH : H.IsSymmetric)
    {b c : ℝ} (hbc : b < c) (x : E) (hx : H x = (c : 𝕜) • x) :
    x ∈ spectral_upper_space H hH b := by
  let e := hH.eigenvectorBasis rfl
  rw [← e.sum_repr x]
  apply (spectral_upper_space H hH b).sum_mem
  intro i _
  by_cases hi : b < hH.eigenvalues rfl i
  · exact (spectral_upper_space H hH b).smul_mem _
      (spectral_upper_space_eigenvector_mem H hH i hi)
  · have he := congrArg (fun y => e.repr y i) hx
    change (hH.eigenvectorBasis rfl).repr (H x) i =
      (hH.eigenvectorBasis rfl).repr ((c : 𝕜) • x) i at he
    rw [hH.eigenvectorBasis_apply_self_apply, map_smul, PiLp.smul_apply, smul_eq_mul] at he
    have hne : (↑(hH.eigenvalues rfl i) : 𝕜) - ↑c ≠ 0 :=
      sub_ne_zero.mpr fun bad => (ne_of_lt ((le_of_not_gt hi).trans_lt hbc))
        (RCLike.ofReal_injective bad)
    have hm : ((↑(hH.eigenvalues rfl i) : 𝕜) - ↑c) * e.repr x i = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact he
    rw [(mul_eq_zero.mp hm).resolve_left hne, zero_smul]
    exact (spectral_upper_space H hH b).zero_mem

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

private theorem projection_error_le_of_quadratic_gap (H H' : E →ₗ[𝕜] E)
    (hH : H.IsSymmetric) (Q : Submodule 𝕜 E) (hQ : ∀ x ∈ Q, H x ∈ Q)
    (W : G →ₗ[𝕜] E) (L : G →ₗ[𝕜] G) {a b : ℝ} (hab : b < a)
    (hUpper : ∀ x ∈ Q, RCLike.re ⟪x, H x⟫_𝕜 ≤ b * ‖x‖ ^ 2)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖) (heig : ∀ x, H' (W x) = W (L x))
    (hL : ∀ x, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_𝕜) :
    ‖(Q.starProjection.toLinearMap ∘ₗ W).toContinuousLinearMap‖ ≤
      ‖(H' - H).toContinuousLinearMap‖ / (a - b) := by
  let X : G →ₗ[𝕜] E := Q.starProjection.toLinearMap ∘ₗ W
  let R := X ∘ₗ L - H ∘ₗ X
  let ε := ‖(H' - H).toContinuousLinearMap‖
  have hD (x : G) : RCLike.re ⟪X x, H (X x)⟫_𝕜 ≤ b * ‖X x‖ ^ 2 :=
    hUpper _ (Q.starProjection_apply_mem (W x))
  have hR_apply (x : G) : R x = Q.starProjection ((H' - H) (W x)) := by
    change Q.starProjection (W (L x)) - H (Q.starProjection (W x)) =
      Q.starProjection (H' (W x) - H (W x))
    rw [map_sub, heig, star_projection_commutes_of_invariant H hH Q hQ]
  have hR : ‖R.toContinuousLinearMap‖ ≤ ε := by
    apply R.toContinuousLinearMap.opNorm_le_bound (norm_nonneg _)
    intro x
    change ‖R x‖ ≤ ε * ‖x‖
    rw [hR_apply]
    calc
      _ ≤ ‖(H' - H) (W x)‖ := Q.norm_starProjection_apply_le _
      _ ≤ ε * ‖W x‖ := (H' - H).toContinuousLinearMap.le_opNorm _
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (hW x) (norm_nonneg _)
  exact (norm_le_separated_sylvester H L X hab hD hL).trans
    (div_le_div_of_nonneg_right hR (sub_pos.mpr hab).le)

/-- A unit-frame perturbation above a separated spectral cutoff gives the Sylvester
bound on the operator norm of its component below the cutoff. -/
theorem spectral_projection_error_le (H H' : E →ₗ[𝕜] E) (hH : H.IsSymmetric)
    (W : G →ₗ[𝕜] E) (L : G →ₗ[𝕜] G) {a b : ℝ} (hab : b < a)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖) (heig : ∀ x, H' (W x) = W (L x))
    (hL : ∀ x, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_𝕜) :
    ‖(((spectral_upper_space H hH b)ᗮ.starProjection.toLinearMap) ∘ₗ W).toContinuousLinearMap‖ ≤
      ‖(H' - H).toContinuousLinearMap‖ / (a - b) := by
  let P := spectral_upper_space H hH b
  let Q := Pᗮ
  have hQ : ∀ x ∈ Q, H x ∈ Q := orthogonal_invariant_of_symmetric H hH P
    (spectral_upper_space_invariant H hH b)
  exact projection_error_le_of_quadratic_gap H H' hH Q hQ W L hab
    (quadratic_le_on_spectral_upper_space_orthogonal H hH b) hW heig hL

/-- A residual bound for a single approximate eigenvector above the cutoff. -/
theorem spectral_projection_residual_le (H : E →ₗ[𝕜] E) (hH : H.IsSymmetric)
    {b a : ℝ} (hab : b < a) (w : E) :
    ‖(spectral_upper_space H hH b)ᗮ.starProjection w‖ ≤
      ‖H w - (a : 𝕜) • w‖ / (a - b) := by
  let P := spectral_upper_space H hH b
  let Q := Pᗮ
  let y := Q.starProjection w
  have hQ : ∀ x ∈ Q, H x ∈ Q := orthogonal_invariant_of_symmetric H hH P
    (spectral_upper_space_invariant H hH b)
  have hy : y ∈ Q := Q.starProjection_apply_mem w
  have hRay := quadratic_le_on_spectral_upper_space_orthogonal H hH b y hy
  by_cases h0 : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [h0]
    exact div_nonneg (norm_nonneg _) (sub_pos.mpr hab).le
  · have hp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hProj : (a : 𝕜) • y - H y = Q.starProjection ((a : 𝕜) • w - H w) := by
      rw [map_sub, map_smul, star_projection_commutes_of_invariant H hH Q hQ]
    have hEst : RCLike.re ⟪y, (a : 𝕜) • y - H y⟫_𝕜 ≤ ‖y‖ * ‖H w - (a : 𝕜) • w‖ := by
      refine (re_inner_le_norm (𝕜 := 𝕜) _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [hProj, norm_sub_rev (H w)]
      exact Q.norm_starProjection_apply_le _
    have hLow : ‖y‖ * ((a - b) * ‖y‖) ≤ RCLike.re ⟪y, (a : 𝕜) • y - H y⟫_𝕜 := by
      rw [inner_sub_right, map_sub, inner_smul_right, RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]
      rw [show ‖y‖ * ((a - b) * ‖y‖) = a * ‖y‖ ^ 2 - b * ‖y‖ ^ 2 by ring]
      exact sub_le_sub_left hRay _
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr
      ((mul_comm ‖y‖ (a - b)).trans_le (le_of_mul_le_mul_left (hLow.trans hEst) hp))


/-- Paired orthonormal left and right directions for the first k singular values. -/
structure LeadingSingularFrame (A : E →ₗ[𝕜] F) (k : ℕ) where
  left : Fin k → F
  right : Fin k → E
  left_orthonormal : Orthonormal 𝕜 left
  right_orthonormal : Orthonormal 𝕜 right
  apply_right : ∀ i, A (right i) = (↑(A.singularValues i) : 𝕜) • left i
  adjoint_apply_left : ∀ i, A.adjoint (left i) = (↑(A.singularValues i) : 𝕜) • right i

private noncomputable def right_gram_basis (A : E →ₗ[𝕜] F) :
    OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E :=
  A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

private noncomputable def left_of_right (A : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) : F :=
  (↑(A.singularValues i) : 𝕜)⁻¹ • A (right_gram_basis A i)

private theorem apply_right_gram_basis (A : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E))
    (hi : 0 < A.singularValues i) :
    A (right_gram_basis A i) = (↑(A.singularValues i) : 𝕜) • left_of_right A i := by
  rw [left_of_right, smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hi.ne'), one_smul]

private theorem adjoint_apply_left_of_right (A : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E))
    (hi : 0 < A.singularValues i) :
    A.adjoint (left_of_right A i) = (↑(A.singularValues i) : 𝕜) • right_gram_basis A i := by
  rw [left_of_right, map_smul]
  change (↑(A.singularValues i) : 𝕜)⁻¹ •
    A.adjoint (A (A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)) = _
  rw [gram_action, smul_smul, RCLike.ofReal_pow, pow_two, ← mul_assoc,
    inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hi.ne'), one_mul]
  rfl

private theorem left_of_right_inner (A : E →ₗ[𝕜] F) (i j : Fin (finrank 𝕜 E))
    (hi : 0 < A.singularValues i) (hj : 0 < A.singularValues j) :
    ⟪left_of_right A i, left_of_right A j⟫_𝕜 =
      if i = j then 1 else 0 := by
  classical
  have hdef : left_of_right A j = (↑(A.singularValues j) : 𝕜)⁻¹ •
      A (right_gram_basis A j) := rfl
  rw [hdef, inner_smul_right, ← A.adjoint_inner_left,
    adjoint_apply_left_of_right A i hi, inner_smul_left, starRingEnd_apply, RCLike.star_def,
    RCLike.conj_ofReal, orthonormal_iff_ite.mp (right_gram_basis A).orthonormal]
  by_cases h : i = j
  · subst j
    have hs : (↑(A.singularValues i) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hi.ne'
    simp [hs]
  · simp [h]

/-- The Gram eigenbasis and its normalized images supply paired leading frames
as long as all selected singular values are positive. -/
noncomputable def canonical_leading_singular_frame (A : E →ₗ[𝕜] F) (k : ℕ)
    (hk : k ≤ finrank 𝕜 A.range) : LeadingSingularFrame A k := by
  classical
  let e := Fin.castLE (hk.trans A.finrank_range_le)
  have hp (i : Fin k) : 0 < A.singularValues (e i) :=
    A.singularValues_pos_iff_lt_finrank_range.mpr (i.isLt.trans_le hk)
  refine ⟨fun i => left_of_right A (e i), fun i => right_gram_basis A (e i), ?_,
    (right_gram_basis A).orthonormal.comp e (Fin.castLE_injective _), ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have he : Function.Injective e := Fin.castLE_injective _
    simpa only [he.eq_iff] using left_of_right_inner A (e i) (e j) (hp i) (hp j)
  · intro i
    exact apply_right_gram_basis A (e i) (hp i)
  · intro i
    exact adjoint_apply_left_of_right A (e i) (hp i)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
theorem inner_balanced_vector (u u' : F) (v v' : E) :
    ⟪balanced_vector (𝕜 := 𝕜) u v, balanced_vector (𝕜 := 𝕜) u' v'⟫_𝕜 =
      (2 : 𝕜)⁻¹ * (⟪u, u'⟫_𝕜 + ⟪v, v'⟫_𝕜) := by
  rw [balanced_vector, balanced_vector, inner_smul_left, inner_smul_right, starRingEnd_apply,
    RCLike.star_def, RCLike.conj_ofReal]
  change _ * (_ * (⟪u, u'⟫_𝕜 + ⟪v, v'⟫_𝕜)) = _
  have h : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [← mul_assoc, ← RCLike.ofReal_mul, ← sq, h, RCLike.ofReal_inv, RCLike.ofReal_ofNat]

theorem LeadingSingularFrame.orthonormal_balanced_vector {A : E →ₗ[𝕜] F} {k : ℕ}
    (p : LeadingSingularFrame A k) :
    Orthonormal 𝕜 (fun i => balanced_vector (𝕜 := 𝕜) (p.left i) (p.right i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_balanced_vector, orthonormal_iff_ite.mp p.left_orthonormal,
    orthonormal_iff_ite.mp p.right_orthonormal]
  by_cases h : i = j
  · rw [if_pos h, one_add_one_eq_two]
    exact inv_mul_cancel₀ (by norm_num)
  · simp [h]


private noncomputable def signed_dilation_vector {A : E →ₗ[𝕜] F} {k : ℕ}
    (p : LeadingSingularFrame A k) (i : Fin k × Bool) : WithLp 2 (F × E) :=
  balanced_vector (𝕜 := 𝕜) (p.left i.1) (if i.2 then p.right i.1 else -p.right i.1)

private theorem signed_dilation_vector_orthonormal {A : E →ₗ[𝕜] F} {k : ℕ}
    (p : LeadingSingularFrame A k) : Orthonormal 𝕜 (signed_dilation_vector p) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, s⟩ ⟨j, t⟩
  dsimp only [signed_dilation_vector]
  rw [inner_balanced_vector]
  by_cases h : i = j
  · subst j
    have hl := p.left_orthonormal.1 i
    have hr := p.right_orthonormal.1 i
    cases s <;> cases t <;> simp [hl, hr] <;> norm_num
  · cases s <;> cases t <;>
      simp [orthonormal_iff_ite.mp p.left_orthonormal, orthonormal_iff_ite.mp p.right_orthonormal, h]

private theorem hermitian_dilation_signed_vector {A : E →ₗ[𝕜] F} {k : ℕ}
    (p : LeadingSingularFrame A k) (i : Fin k × Bool) :
    hermitian_dilation A (signed_dilation_vector p i) =
      (↑(if i.2 then A.singularValues i.1 else -A.singularValues i.1) : 𝕜) •
        signed_dilation_vector p i := by
  rcases i with ⟨i, s⟩
  cases s
  · exact hermitian_dilation_apply_balanced_vector_neg A (p.apply_right i) (p.adjoint_apply_left i)
  · exact hermitian_dilation_apply_balanced_vector A (p.apply_right i) (p.adjoint_apply_left i)

private abbrev DilationEigenIndex (A : E →ₗ[𝕜] F) :=
  (Fin (finrank 𝕜 A.range) × Bool) ⊕ Fin (finrank 𝕜 (hermitian_dilation A).ker)

private noncomputable def dilation_eigenfamily (A : E →ₗ[𝕜] F) :
    DilationEigenIndex A → WithLp 2 (F × E) :=
  Sum.elim (signed_dilation_vector (canonical_leading_singular_frame A _ le_rfl))
    (fun i => (stdOrthonormalBasis 𝕜 (hermitian_dilation A).ker i :
      (hermitian_dilation A).ker))

private noncomputable def dilation_eigenvalue (A : E →ₗ[𝕜] F) : DilationEigenIndex A → ℝ :=
  Sum.elim (fun i => if i.2 then A.singularValues i.1 else -A.singularValues i.1) (fun _ => 0)

private theorem dilation_eigenfamily_apply (A : E →ₗ[𝕜] F) (i : DilationEigenIndex A) :
    hermitian_dilation A (dilation_eigenfamily A i) =
      (↑(dilation_eigenvalue A i) : 𝕜) • dilation_eigenfamily A i := by
  cases i with
  | inl i => exact hermitian_dilation_signed_vector _ _
  | inr i =>
    simp only [dilation_eigenfamily, dilation_eigenvalue, Sum.elim_inr, RCLike.ofReal_zero, zero_smul]
    exact LinearMap.mem_ker.mp (stdOrthonormalBasis 𝕜 (hermitian_dilation A).ker i).prop

private theorem dilation_signed_kernel_orthogonal (A : E →ₗ[𝕜] F)
    (i : Fin (finrank 𝕜 A.range) × Bool) (z : (hermitian_dilation A).ker) :
    ⟪dilation_eigenfamily A (Sum.inl i), (z : WithLp 2 (F × E))⟫_𝕜 = 0 := by
  have hp := A.singularValues_pos_iff_lt_finrank_range.mpr i.1.isLt
  have hc : dilation_eigenvalue A (Sum.inl i) ≠ 0 := by
    rcases i with ⟨i, s⟩
    cases s <;> simpa [dilation_eigenvalue] using hp.ne'
  have h := hermitian_dilation_is_symmetric A (dilation_eigenfamily A (Sum.inl i)) z
  rw [dilation_eigenfamily_apply A (Sum.inl i), LinearMap.mem_ker.mp z.prop,
    inner_zero_right, inner_smul_left, starRingEnd_apply, RCLike.star_def, RCLike.conj_ofReal] at h
  exact (mul_eq_zero.mp h).resolve_left (RCLike.ofReal_ne_zero.mpr hc)

private theorem dilation_eigenfamily_orthonormal (A : E →ₗ[𝕜] F) :
    Orthonormal 𝕜 (dilation_eigenfamily A) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa only [dilation_eigenfamily, Sum.elim_inl, Sum.inl.injEq] using
        orthonormal_iff_ite.mp (signed_dilation_vector_orthonormal
          (canonical_leading_singular_frame A _ le_rfl)) i j
    | inr j =>
      rw [if_neg (Sum.inl_ne_inr)]
      exact dilation_signed_kernel_orthogonal A i _
  | inr i =>
    cases j with
    | inl j =>
      rw [if_neg (Sum.inr_ne_inl), inner_eq_zero_symm]
      exact dilation_signed_kernel_orthogonal A j _
    | inr j =>
      simpa only [dilation_eigenfamily, Sum.elim_inr, Sum.inr.injEq] using
        orthonormal_iff_ite.mp (stdOrthonormalBasis 𝕜 (hermitian_dilation A).ker).orthonormal i j

private theorem dilation_eigenfamily_span (A : E →ₗ[𝕜] F) :
    Submodule.span 𝕜 (Set.range (dilation_eigenfamily A)) = ⊤ := by
  apply (dilation_eigenfamily_orthonormal A).linearIndependent.span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    (WithLp.linearEquiv 2 𝕜 (F × E)).finrank_eq, Module.finrank_prod]
  have h := finrank_ker_hermitian_dilation A
  omega

/-- The complete orthonormal signed spectrum including all rectangular zero directions. -/
theorem hermitian_dilation_has_orthonormal_eigenbasis (A : E →ₗ[𝕜] F) :
    ∃ e : OrthonormalBasis (DilationEigenIndex A) 𝕜 (WithLp 2 (F × E)),
      ∀ i, e i = dilation_eigenfamily A i ∧
        hermitian_dilation A (e i) = (↑(dilation_eigenvalue A i) : 𝕜) • e i := by
  let e := OrthonormalBasis.mk (dilation_eigenfamily_orthonormal A) (dilation_eigenfamily_span A).ge
  refine ⟨e, fun i => ⟨?_, ?_⟩⟩
  · simp [e]
  · simpa only [e, OrthonormalBasis.coe_mk] using dilation_eigenfamily_apply A i


/-- In the product orthonormal bases the dilation has the advertised two-by-two block matrix. -/
theorem to_matrix_hermitian_dilation {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : E →ₗ[𝕜] F)
    (u : OrthonormalBasis ι 𝕜 F) (v : OrthonormalBasis κ 𝕜 E) :
    LinearMap.toMatrix (u.prod v).toBasis (u.prod v).toBasis (hermitian_dilation A) =
      Matrix.fromBlocks 0 (LinearMap.toMatrix v.toBasis u.toBasis A)
        (LinearMap.toMatrix v.toBasis u.toBasis A)ᴴ 0 := by
  rw [← LinearMap.toMatrix_adjoint v u A]
  ext i j
  cases i <;> cases j <;>
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]

omit [FiniteDimensional 𝕜 E] in
private theorem eigenvector_mem_span_above (H : E →ₗ[𝕜] E) (hH : H.IsSymmetric)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 E) (d : ι → ℝ)
    (he : ∀ i, H (e i) = (↑(d i) : 𝕜) • e i) {a b : ℝ} (hab : b < a)
    (x : E) (hx : H x = (a : 𝕜) • x) :
    x ∈ Submodule.span 𝕜 (Set.range (fun i : {i // b < d i} => e i.val)) := by
  let P := Submodule.span 𝕜 (Set.range (fun i : {i // b < d i} => e i.val))
  rw [← e.sum_repr x]
  apply P.sum_mem
  intro i _
  by_cases hi : b < d i
  · exact P.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · have hh := hH (e i) x
    rw [he, hx, inner_smul_left, inner_smul_right, starRingEnd_apply,
      RCLike.star_def, RCLike.conj_ofReal] at hh
    have hm : ((↑(d i) : 𝕜) - ↑a) * ⟪e i, x⟫_𝕜 = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact hh
    have hn : (↑(d i) : 𝕜) - ↑a ≠ 0 :=
      sub_ne_zero.mpr fun bad => (ne_of_lt ((le_of_not_gt hi).trans_lt hab))
        (RCLike.ofReal_injective bad)
    rw [e.repr_apply_apply, (mul_eq_zero.mp hm).resolve_left hn, zero_smul]
    exact P.zero_mem

private theorem spectral_upper_space_eq_span_of_eigenbasis (H : E →ₗ[𝕜] E)
    (hH : H.IsSymmetric) (b : ℝ) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 E)
    (d : ι → ℝ) (he : ∀ i, H (e i) = (↑(d i) : 𝕜) • e i) :
    spectral_upper_space H hH b = Submodule.span 𝕜 (Set.range (fun i : {i // b < d i} => e i.val)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact eigenvector_mem_span_above H hH e d he hi _ (hH.apply_eigenvectorBasis rfl i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact spectral_upper_space_mem_of_eigen H hH hi _ (he i)

private theorem spectral_upper_space_dilation_eq_canonical (A : E →ₗ[𝕜] F) {k : ℕ}
    (hk : 0 < k) (hr : k ≤ finrank 𝕜 A.range) (hg : A.singularValues k < A.singularValues (k - 1)) :
    let p := canonical_leading_singular_frame A k hr
    spectral_upper_space (hermitian_dilation A) (hermitian_dilation_is_symmetric A)
      (A.singularValues k) =
        Submodule.span 𝕜 (Set.range (fun i => balanced_vector (𝕜 := 𝕜) (p.left i) (p.right i))) := by
  intro p
  let H := hermitian_dilation A
  let b := A.singularValues k
  let S := Submodule.span 𝕜 (Set.range (fun i => balanced_vector (𝕜 := 𝕜) (p.left i) (p.right i)))
  have hH := hermitian_dilation_is_symmetric A
  apply le_antisymm
  · obtain ⟨e, he⟩ := hermitian_dilation_has_orthonormal_eigenbasis A
    rw [spectral_upper_space_eq_span_of_eigenbasis H hH b e (dilation_eigenvalue A) (fun i => (he i).2)]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    change e i ∈ S
    rw [(he i).1]
    cases i with
    | inl i =>
      rcases i with ⟨i, s⟩
      cases s
      · exact (not_lt_of_ge ((neg_nonpos.mpr (A.singularValues_nonneg _)).trans
          (A.singularValues_nonneg k)) hi).elim
      · by_cases hi' : i.val < k
        · exact Submodule.subset_span ⟨⟨i.val, hi'⟩, rfl⟩
        · exact (not_lt_of_ge (A.singularValues_antitone (Nat.le_of_not_gt hi')) hi).elim
    | inr i =>
      exact (not_lt_of_ge (A.singularValues_nonneg k) hi).elim
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : b < A.singularValues i := hg.trans_le (A.singularValues_antitone (by omega))
    exact spectral_upper_space_mem_of_eigen H hH hi _
      (hermitian_dilation_apply_balanced_vector A (p.apply_right i) (p.adjoint_apply_left i))

/-- With a strict singular gap the cutoff is exactly the span of the balanced leading pairs,
independently of the orthonormal frame chosen within that spectral block. -/
theorem spectral_upper_space_dilation_eq_span (A : E →ₗ[𝕜] F) {k : ℕ} (hk : 0 < k)
    (hg : A.singularValues k < A.singularValues (k - 1)) (p : LeadingSingularFrame A k) :
    spectral_upper_space (hermitian_dilation A) (hermitian_dilation_is_symmetric A)
      (A.singularValues k) =
        Submodule.span 𝕜 (Set.range (fun i => balanced_vector (𝕜 := 𝕜) (p.left i) (p.right i))) := by
  have hp : 0 < A.singularValues (k - 1) := (A.singularValues_nonneg k).trans_lt hg
  have hR := A.singularValues_pos_iff_lt_finrank_range.mp hp
  have hr : k ≤ finrank 𝕜 A.range := by omega
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : A.singularValues k < A.singularValues i :=
      hg.trans_le (A.singularValues_antitone (by omega))
    exact spectral_upper_space_mem_of_eigen (hermitian_dilation A)
      (hermitian_dilation_is_symmetric A) hi _
      (hermitian_dilation_apply_balanced_vector A (p.apply_right i) (p.adjoint_apply_left i))
  · rw [spectral_upper_space_dilation_eq_canonical A hk hr hg,
      finrank_span_eq_card p.orthonormal_balanced_vector.linearIndependent,
      finrank_span_eq_card
        (canonical_leading_singular_frame A k hr).orthonormal_balanced_vector.linearIndependent]

private noncomputable def frame_map {k : ℕ} (v : Fin k → E) :
    EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] E :=
  (EuclideanSpace.basisFun (Fin k) 𝕜).toBasis.constr 𝕜 v

omit [FiniteDimensional 𝕜 E] in
private theorem frame_map_basis {k : ℕ} (v : Fin k → E) (i : Fin k) :
    frame_map v (EuclideanSpace.basisFun (Fin k) 𝕜 i) = v i :=
  (EuclideanSpace.basisFun (Fin k) 𝕜).toBasis.constr_basis 𝕜 v i

omit [FiniteDimensional 𝕜 E] in
private theorem frame_map_norm {k : ℕ} {v : Fin k → E} (hv : Orthonormal 𝕜 v)
    (x : EuclideanSpace 𝕜 (Fin k)) : ‖frame_map v x‖ = ‖x‖ := by
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  have hOn : Orthonormal 𝕜 (frame_map v ∘ e.toBasis) := by
    have h : (frame_map v ∘ e.toBasis) = v := funext (frame_map_basis v)
    rw [h]
    exact hv
  let U : EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] E :=
    LinearMap.isometryOfOrthonormal (frame_map v) (v := e.toBasis) e.orthonormal hOn
  exact U.norm_map x

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
private theorem frame_map_balanced {k : ℕ} (u : Fin k → F) (v : Fin k → E)
    (x : EuclideanSpace 𝕜 (Fin k)) :
    frame_map (fun i => balanced_vector (𝕜 := 𝕜) (u i) (v i)) x =
      balanced_vector (𝕜 := 𝕜) (frame_map u x) (frame_map v x) := by
  let W : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] WithLp 2 (F × E) :=
    (↑((Real.sqrt 2)⁻¹) : 𝕜) • ((WithLp.linearEquiv 2 𝕜 (F × E)).symm.toLinearMap ∘ₗ
      (frame_map u).prod (frame_map v))
  change frame_map (fun i => balanced_vector (𝕜 := 𝕜) (u i) (v i)) x = W x
  have h : frame_map (fun i => balanced_vector (𝕜 := 𝕜) (u i) (v i)) = W := by
    apply (EuclideanSpace.basisFun (Fin k) 𝕜).toBasis.ext
    intro i
    change frame_map _ (EuclideanSpace.basisFun _ 𝕜 i) =
      balanced_vector (𝕜 := 𝕜) (frame_map u (EuclideanSpace.basisFun _ 𝕜 i))
        (frame_map v (EuclideanSpace.basisFun _ 𝕜 i))
    rw [frame_map_basis, frame_map_basis, frame_map_basis]
  rw [h]


private theorem frame_map_intertwines {A : E →ₗ[𝕜] F} {k : ℕ} (p : LeadingSingularFrame A k) :
    let W := frame_map (fun i => balanced_vector (𝕜 := 𝕜) (p.left i) (p.right i))
    let L := (Matrix.diagonal (fun i : Fin k => (↑(A.singularValues i) : 𝕜))).toEuclideanLin
    ∀ z, hermitian_dilation A (W z) = W (L z) := by
  intro W L
  have h : hermitian_dilation A ∘ₗ W = W ∘ₗ L := by
    let e := EuclideanSpace.basisFun (Fin k) 𝕜
    refine e.toBasis.ext fun i => ?_
    have hLi : L (e i) = (↑(A.singularValues i) : 𝕜) • e i := by
      change (Matrix.diagonal (fun j : Fin k => (↑(A.singularValues j) : 𝕜))).toEuclideanLin
        (e i) = _
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact (hasEigenvector_toLin_diagonal _ i e.toBasis).apply_eq_smul
    change hermitian_dilation A (W (e i)) = W (L (e i))
    rw [hLi, map_smul]
    change hermitian_dilation A (frame_map _ (EuclideanSpace.basisFun _ 𝕜 i)) =
      (↑(A.singularValues i) : 𝕜) • frame_map _ (EuclideanSpace.basisFun _ 𝕜 i)
    rw [frame_map_basis]
    exact hermitian_dilation_apply_balanced_vector A (p.apply_right i) (p.adjoint_apply_left i)
  exact fun z => DFunLike.congr_fun h z

private theorem diagonal_quadratic_lower {k : ℕ} (d : Fin k → ℝ) (a : ℝ)
    (h : ∀ i, a ≤ d i) (x : EuclideanSpace 𝕜 (Fin k)) :
    a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (Matrix.diagonal (fun i => (d i : 𝕜))).toEuclideanLin x⟫_𝕜 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, PiLp.inner_apply, map_sum]
  apply Finset.sum_le_sum
  intro i _
  have hcoord : ((Matrix.diagonal (fun j => (d j : 𝕜))).toEuclideanLin x) i =
      (d i : 𝕜) • x i := by
    change Matrix.mulVec (Matrix.diagonal (fun j => (d j : 𝕜))) (WithLp.ofLp x) i = _
    rw [Matrix.mulVec_diagonal]
    rfl
  rw [hcoord, inner_smul_right, RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

private theorem projection_error_le_of_mem (S : Submodule 𝕜 E) (x : E) {z : E} (hz : z ∈ S) :
    ‖x - S.starProjection x‖ ≤ ‖x - z‖ := by
  rw [S.starProjection_minimal]
  have hb : BddBelow (Set.range fun y : S => ‖x - (y : E)‖) := by
    exact ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hb (⟨z, hz⟩ : S)

private theorem balanced_projection_distances (S : Submodule 𝕜 (WithLp 2 (F × E)))
    (L : Submodule 𝕜 F) (R : Submodule 𝕜 E)
    (hL : ∀ x ∈ S, (WithLp.fst x) ∈ L) (hR : ∀ x ∈ S, (WithLp.snd x) ∈ R)
    (u : F) (v : E) :
    Real.sqrt (‖u - L.starProjection u‖ ^ 2 + ‖v - R.starProjection v‖ ^ 2) ≤
      Real.sqrt 2 * ‖Sᗮ.starProjection (balanced_vector (𝕜 := 𝕜) u v)‖ := by
  let x := balanced_vector (𝕜 := 𝕜) u v
  let p := S.starProjection x
  let y := Sᗮ.starProjection x
  have hy : y = x - p := S.starProjection_orthogonal_val x
  have hp := S.starProjection_apply_mem x
  have hroot : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs : (↑(Real.sqrt 2) : 𝕜) * ↑((Real.sqrt 2)⁻¹) = 1 := by
    rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), RCLike.ofReal_one]
  have hu : (↑(Real.sqrt 2) : 𝕜) • y.fst = u - (↑(Real.sqrt 2) : 𝕜) • p.fst := by
    rw [hy, WithLp.sub_fst, smul_sub]
    change (↑(Real.sqrt 2) : 𝕜) • ((↑((Real.sqrt 2)⁻¹) : 𝕜) • u) -
      (↑(Real.sqrt 2) : 𝕜) • p.fst = _
    rw [smul_smul, hs, one_smul]
  have hv : (↑(Real.sqrt 2) : 𝕜) • y.snd = v - (↑(Real.sqrt 2) : 𝕜) • p.snd := by
    rw [hy, WithLp.sub_snd, smul_sub]
    change (↑(Real.sqrt 2) : 𝕜) • ((↑((Real.sqrt 2)⁻¹) : 𝕜) • v) -
      (↑(Real.sqrt 2) : 𝕜) • p.snd = _
    rw [smul_smul, hs, one_smul]
  have hU := projection_error_le_of_mem L u (L.smul_mem (↑(Real.sqrt 2) : 𝕜) (hL p hp))
  have hV := projection_error_le_of_mem R v (R.smul_mem (↑(Real.sqrt 2) : 𝕜) (hR p hp))
  rw [← hu, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hroot] at hU
  rw [← hv, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hroot] at hV
  change Real.sqrt (‖u - L.starProjection u‖ ^ 2 + ‖v - R.starProjection v‖ ^ 2) ≤
    Real.sqrt 2 * ‖y‖
  apply (Real.sqrt_le_left (mul_nonneg hroot (norm_nonneg _))).mpr
  calc
    _ ≤ (Real.sqrt 2 * ‖y.fst‖) ^ 2 + (Real.sqrt 2 * ‖y.snd‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hU _) (pow_le_pow_left₀ (norm_nonneg _) hV _)
    _ = _ := by simp only [mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]

/-- The positive spectral block exists on both sides of the perturbation. -/
theorem positive_singular_frames_of_gap (A B : E →ₗ[𝕜] F) {k : ℕ} (hk : 0 < k)
    (he : ‖(B - A).toContinuousLinearMap‖ < A.singularValues (k - 1) - A.singularValues k) :
    Nonempty (LeadingSingularFrame A k) ∧ Nonempty (LeadingSingularFrame B k) := by
  obtain ⟨hl, _⟩ := abs_le.mp (abs_singular_value_sub_le A B (k - 1))
  have hb := A.singularValues_nonneg k
  have hA : 0 < A.singularValues (k - 1) := by
    have hε := norm_nonneg (B - A).toContinuousLinearMap
    linarith
  have hB : 0 < B.singularValues (k - 1) := by linarith
  have hrA := A.singularValues_pos_iff_lt_finrank_range.mp hA
  have hrB := B.singularValues_pos_iff_lt_finrank_range.mp hB
  exact ⟨⟨canonical_leading_singular_frame A k (by omega)⟩,
    ⟨canonical_leading_singular_frame B k (by omega)⟩⟩

/-- “跨谱间隔的子空间误差”. The original projection uses the precise positive spectral
cutoff. Both joint coordinate errors are bounded for any chosen leading perturbed frame. -/
theorem leading_singular_subspaces_perturbation (A B : E →ₗ[𝕜] F) {k : ℕ}
    (hk : 0 < k)
    (he : ‖(B - A).toContinuousLinearMap‖ < A.singularValues (k - 1) - A.singularValues k)
    (p : LeadingSingularFrame A k) (q : LeadingSingularFrame B k) :
    let ε := ‖(B - A).toContinuousLinearMap‖
    let g := A.singularValues (k - 1) - A.singularValues k
    let P := spectral_upper_space (hermitian_dilation A) (hermitian_dilation_is_symmetric A)
      (A.singularValues k)
    let PL := Submodule.span 𝕜 (Set.range p.left)
    let PR := Submodule.span 𝕜 (Set.range p.right)
    let W := frame_map (fun i => balanced_vector (𝕜 := 𝕜) (q.left i) (q.right i))
    let U := frame_map q.left
    let V := frame_map q.right
    ‖(Pᗮ.starProjection.toLinearMap ∘ₗ W).toContinuousLinearMap‖ ≤ ε / (g - ε) ∧
      ∀ z : EuclideanSpace 𝕜 (Fin k),
        Real.sqrt (‖U z - PL.starProjection (U z)‖ ^ 2 +
          ‖V z - PR.starProjection (V z)‖ ^ 2) ≤
          Real.sqrt 2 * (ε / (g - ε)) * ‖z‖ := by
  intro ε g P PL PR W U V
  let a := B.singularValues (k - 1)
  let b := A.singularValues k
  let L := (Matrix.diagonal (fun i : Fin k => (↑(B.singularValues i) : 𝕜))).toEuclideanLin
  have hd : g - ε ≤ a - b := by
    have h := (abs_le.mp (abs_singular_value_sub_le A B (k - 1))).1
    change -ε ≤ a - A.singularValues (k - 1) at h
    change A.singularValues (k - 1) - b - ε ≤ a - b
    linarith
  have he' : ε < g := he
  have hDen : 0 < g - ε := sub_pos.mpr he'
  have ha : b < a := sub_pos.mp (hDen.trans_le hd)
  have hW (z : EuclideanSpace 𝕜 (Fin k)) : ‖W z‖ ≤ ‖z‖ :=
    (frame_map_norm q.orthonormal_balanced_vector z).le
  have hL (z : EuclideanSpace 𝕜 (Fin k)) : a * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, L z⟫_𝕜 :=
    diagonal_quadratic_lower (fun i => B.singularValues i) a
      (fun i => B.singularValues_antitone (by omega)) z
  have h := spectral_projection_error_le (hermitian_dilation A) (hermitian_dilation B)
    (hermitian_dilation_is_symmetric A) W L ha hW (frame_map_intertwines q) hL
  rw [← hermitian_dilation_sub, operator_norm_hermitian_dilation] at h
  have hNorm : ‖(Pᗮ.starProjection.toLinearMap ∘ₗ W).toContinuousLinearMap‖ ≤ ε / (g - ε) :=
    h.trans (div_le_div_of_nonneg_left (norm_nonneg _) hDen hd)
  refine ⟨hNorm, ?_⟩
  have hg : A.singularValues k < A.singularValues (k - 1) := by
    have hε : 0 ≤ ε := norm_nonneg _
    change ε < A.singularValues (k - 1) - A.singularValues k at he'
    linarith
  have hP : P = Submodule.span 𝕜 (Set.range
      (fun i => balanced_vector (𝕜 := 𝕜) (p.left i) (p.right i))) :=
    spectral_upper_space_dilation_eq_span A hk hg p
  let fst := LinearMap.fst 𝕜 F E ∘ₗ (WithLp.linearEquiv 2 𝕜 (F × E)).toLinearMap
  let snd := LinearMap.snd 𝕜 F E ∘ₗ (WithLp.linearEquiv 2 𝕜 (F × E)).toLinearMap
  have hpLeft : P ≤ PL.comap fst := by
    rw [hP]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (↑((Real.sqrt 2)⁻¹) : 𝕜) • p.left i ∈ PL
    exact PL.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hpRight : P ≤ PR.comap snd := by
    rw [hP]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (↑((Real.sqrt 2)⁻¹) : 𝕜) • p.right i ∈ PR
    exact PR.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  intro z
  have hz := ((Pᗮ.starProjection.toLinearMap ∘ₗ W).toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  change ‖Pᗮ.starProjection (W z)‖ ≤ (ε / (g - ε)) * ‖z‖ at hz
  calc
    _ ≤ Real.sqrt 2 * ‖Pᗮ.starProjection (balanced_vector (𝕜 := 𝕜) (U z) (V z))‖ :=
      balanced_projection_distances P PL PR
        (fun x hx => hpLeft hx) (fun x hx => hpRight hx) _ _
    _ ≤ _ := by
      rw [← frame_map_balanced, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

end MathLibrary.LinearAlgebra.SingularValuePerturbation
