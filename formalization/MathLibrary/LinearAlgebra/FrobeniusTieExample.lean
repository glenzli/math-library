import MathLibrary.LinearAlgebra.LowRankApproximation
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module Matrix InnerProductSpace
open MathLibrary.LinearAlgebra.LowRankApproximation
open scoped Matrix InnerProductSpace

namespace MathLibrary.LinearAlgebra.FrobeniusTieExample

noncomputable section

variable (K : Type*) [RCLike K]

private abbrev Vec := EuclideanSpace K (Fin 4)
private abbrev e := EuclideanSpace.basisFun (Fin 4) K

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

/-- The matrix in Exercise 19.2. -/
def diagonal_with_tie : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal ![5, 3, 3, 1]

private abbrev operator := (diagonal_with_tie K).toEuclideanLin
private def weights : Fin 4 → ℝ := ![25, 9, 9, 1]
private def gram_matrix : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal (RCLike.ofReal ∘ weights)

private theorem apply_diagonal (d : Fin 4 → K) (x : Vec K) (i : Fin 4) :
    (Matrix.diagonal d).toEuclideanLin x i = d i * x i := by
  rw [Matrix.toLpLin_apply]
  exact Matrix.mulVec_diagonal d x.ofLp i

private theorem operator_adjoint : (operator K).adjoint = operator K := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, diagonal_with_tie,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext i
  fin_cases i <;> simp

private theorem gram_eq :
    (operator K).adjoint ∘ₗ operator K = (gram_matrix K).toEuclideanLin := by
  rw [operator_adjoint]
  ext x i
  change (operator K) ((operator K) x) i = (gram_matrix K).toEuclideanLin x i
  simp only [operator, diagonal_with_tie, gram_matrix, apply_diagonal, Function.comp_apply]
  fin_cases i <;> norm_num [weights, RCLike.ofReal_ofNat] <;> ring

private theorem gram_hermitian : (gram_matrix K).IsHermitian := by
  change (gram_matrix K)ᴴ = gram_matrix K
  rw [gram_matrix, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp [Function.comp_def, RCLike.star_def]

private theorem gram_weights_antitone : Antitone weights := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [weights] <;> norm_num

private theorem gram_eigenvalues (i : Fin 4) :
    (gram_hermitian K).eigenvalues₀ i = weights i := by
  let canonical : Fin 4 → ℝ := (gram_hermitian K).eigenvalues₀
  have hRoots : (gram_matrix K).charpoly.roots =
      (List.ofFn (RCLike.ofReal ∘ weights : Fin 4 → K) : Multiset K) := by
    rw [gram_matrix, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp [Fin.univ_val_map]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hRoots' := ((gram_hermitian K).roots_charpoly_eq_eigenvalues₀).symm.trans hRoots
  have hMulti : (List.ofFn canonical : Multiset ℝ) = (List.ofFn weights : Multiset ℝ) := by
    simpa [canonical, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def]
      using congrArg (Multiset.map (RCLike.re : K → ℝ)) hRoots'
  have hPerm : List.Perm (List.ofFn canonical) (List.ofFn weights) := Quotient.exact hMulti
  have hLists := hPerm.eq_of_pairwise'
    ((gram_hermitian K).eigenvalues₀_antitone.sortedGE_ofFn.pairwise)
    gram_weights_antitone.sortedGE_ofFn.pairwise
  exact congrFun (List.ofFn_injective hLists) i

private theorem singular_values_sq (i : Fin 4) :
    (operator K).singularValues i ^ 2 = weights i := by
  rw [(operator K).sq_singularValues_fin finrank_euclideanSpace_fin i]
  have transfer {G H : Vec K →ₗ[K] Vec K}
      (hG : G.IsSymmetric) (hH : H.IsSymmetric) (h : G = H) :
      hG.eigenvalues finrank_euclideanSpace_fin i =
        hH.eigenvalues finrank_euclideanSpace_fin i := by
    subst H
    rfl
  rw [transfer _ (Matrix.isHermitian_iff_isSymmetric.mp (gram_hermitian K)) (gram_eq K)]
  exact gram_eigenvalues K i

private theorem rank_operator : finrank K (operator K).range = 4 := by
  have h3 : 0 < (operator K).singularValues 3 := by
    have h := singular_values_sq K 3
    have hnonneg := (operator K).singularValues_nonneg 3
    norm_num [weights] at h
    by_contra! hnonpos
    have hz := le_antisymm hnonpos hnonneg
    simp [hz] at h
  have hLower := ((operator K).singularValues_pos_iff_lt_finrank_range).mp h3
  have hUpper := Submodule.finrank_le (operator K).range
  rw [finrank_euclideanSpace_fin] at hUpper
  omega

private theorem axis_coordinate (j i : Fin 4) :
    e K j i = if i = j then 1 else 0 := by
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem inner_axis (j : Fin 4) (x : Vec K) :
    ⟪e K j, x⟫_K = x j := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]


/-- The plane spanned by the second and third standard coordinate vectors. -/
def tie_middle_plane : Submodule K (EuclideanSpace K (Fin 4)) :=
  Submodule.span K {e K 1, e K 2}

private theorem mem_middle_plane (q : Vec K) :
    q ∈ tie_middle_plane K ↔ q 0 = 0 ∧ q 3 = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [Fin.ext_iff]
    | zero => simp
    | add x y _ _ hx hy =>
        simp [PiLp.add_apply, hx.1, hx.2, hy.1, hy.2]
    | smul r x _ hx =>
        simp [PiLp.smul_apply, hx.1, hx.2]
  · rintro ⟨h₀, h₃⟩
    have h : q = q 1 • e K 1 + q 2 • e K 2 := by
      ext i
      fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, h₀, h₃]
    rw [h]
    exact (tie_middle_plane K).add_mem
      ((tie_middle_plane K).smul_mem _ (Submodule.subset_span (by simp)))
      ((tie_middle_plane K).smul_mem _ (Submodule.subset_span (by simp)))

private def pair (q : Vec K) : Fin 2 → Vec K := ![e K 0, q]

private def pair_plane (q : Vec K) : Submodule K (Vec K) :=
  Submodule.span K (Set.range (pair K q))

private theorem pair_axis_mem (q : Vec K) : e K 0 ∈ pair_plane K q :=
  Submodule.subset_span ⟨0, rfl⟩

private theorem pair_vector_mem (q : Vec K) : q ∈ pair_plane K q :=
  Submodule.subset_span ⟨1, rfl⟩

private theorem pair_orthonormal (q : Vec K) (h₀ : q 0 = 0) (hq : ‖q‖ = 1) :
    Orthonormal K (pair K q) := by
  have hh : ⟪e K 0, q⟫_K = 0 := (inner_axis K 0 q).trans h₀
  have hh' : ⟪q, e K 0⟫_K = 0 := inner_eq_zero_symm.mp hh
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · change ⟪e K 0, e K 0⟫_K = 1
    rw [inner_axis, axis_coordinate, if_pos rfl]
  · exact hh
  · exact hh'
  · change ⟪q, q⟫_K = 1
    simp [inner_self_eq_norm_sq_to_K, hq]

private theorem pair_finrank (q : Vec K) (h₀ : q 0 = 0) (hq : ‖q‖ = 1) :
    finrank K (pair_plane K q) = 2 := by
  rw [pair_plane, finrank_span_eq_card (pair_orthonormal K q h₀ hq).linearIndependent,
    Fintype.card_fin]

private theorem last_axis_perpendicular (q : Vec K) (h₃ : q 3 = 0) :
    e K 3 ∈ (pair_plane K q)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  rw [inner_axis]
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · change e K 0 3 = 0
        rw [axis_coordinate, if_neg (by decide)]
      · exact h₃
  | zero => simp
  | add x y _ _ hx hy => simp [PiLp.add_apply, hx, hy]
  | smul r x _ hx => simp [PiLp.smul_apply, hx]

private theorem plane_from_middle_line (S : Submodule K (Vec K))
    (hS : finrank K S = 2) (h₀ : e K 0 ∈ S) (h₃ : e K 3 ∈ Sᗮ) :
    ∃ q : Vec K, q ∈ tie_middle_plane K ∧ ‖q‖ = 1 ∧ S = pair_plane K q := by
  let L : Submodule K (Vec K) := K ∙ e K 0
  have hAxis : e K 0 ≠ 0 := by
    intro hz
    have hp := congrArg (fun v : Vec K => v 0) hz
    change e K 0 0 = (0 : K) at hp
    rw [axis_coordinate, if_pos rfl] at hp
    exact one_ne_zero hp
  have hLdim : finrank K L = 1 := finrank_span_singleton hAxis
  have hN : ¬ S ≤ L := by
    intro h
    have hLe := Submodule.finrank_mono h
    omega
  obtain ⟨x, hx, hxL⟩ := SetLike.not_le_iff_exists.mp hN
  let y := x - x 0 • e K 0
  have hyS : y ∈ S := S.sub_mem hx (S.smul_mem (x 0) h₀)
  have hyN : y ≠ 0 := by
    intro hy
    exact hxL (Submodule.mem_span_singleton.mpr ⟨x 0, (sub_eq_zero.mp hy).symm⟩)
  have hy₀ : y 0 = 0 := by
    simp [y, PiLp.sub_apply, PiLp.smul_apply]
  have hx₃ : x 3 = 0 := by
    rw [← inner_axis K 3]
    exact Submodule.inner_left_of_mem_orthogonal hx h₃
  have hy₃ : y 3 = 0 := by
    simp [y, PiLp.sub_apply, PiLp.smul_apply, hx₃, Fin.ext_iff]
  let q := NormedSpace.normalize y
  have hqS : q ∈ S := by
    simpa [q, NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := K)] using
      S.smul_mem ((‖y‖⁻¹ : ℝ) : K) hyS
  have hq₀ : q 0 = 0 := by
    simp [q, NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := K), PiLp.smul_apply, hy₀]
  have hq₃ : q 3 = 0 := by
    simp [q, NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := K), PiLp.smul_apply, hy₃]
  have hq : ‖q‖ = 1 := NormedSpace.norm_normalize hyN
  refine ⟨q, (mem_middle_plane K q).mpr ⟨hq₀, hq₃⟩, hq, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    fin_cases i
    · exact h₀
    · exact hqS
  · rw [hS, pair_finrank K q hq₀ hq]


private abbrev left_index : Fin (finrank K (Vec K)) ≃ Fin 4 :=
  finCongr finrank_euclideanSpace_fin

private theorem left_basis_on_axis (i : Fin (finrank K (Vec K))) (j : Fin 4)
    (hi : left_index K i = j) (hj : ∀ a ≠ j, weights a ≠ weights j)
    (S : Submodule K (Vec K)) :
    left_singular_basis (operator K) i ∈ S ↔ e K j ∈ S := by
  let u := left_singular_basis (operator K) i
  have hval : (operator K).singularValues i ^ 2 = weights j :=
    (singular_values_sq K (left_index K i)).trans (congrArg weights hi)
  have heig : (gram_matrix K).toEuclideanLin u = (weights j : K) • u := by
    have hGram : (operator K) ∘ₗ (operator K).adjoint = (gram_matrix K).toEuclideanLin := by
      rw [← gram_eq, operator_adjoint]
    have hg := left_singular_basis_gram (operator K) i
    rwa [hGram, hval] at hg
  have hAxis : u = u j • e K j := by
    ext a
    change u a = (u j • e K j) a
    by_cases ha : a = j
    · subst a
      rw [PiLp.smul_apply, axis_coordinate, if_pos rfl, smul_eq_mul, mul_one]
    · have hnz : u a = 0 := by
        by_contra h
        apply hj a ha
        apply (RCLike.ofReal_injective (K := K))
        have hEq := congrArg (fun v : Vec K => v a) heig
        change (Matrix.diagonal (RCLike.ofReal ∘ weights)).toEuclideanLin u a =
          ((weights j : K) • u) a at hEq
        rw [apply_diagonal, PiLp.smul_apply, smul_eq_mul] at hEq
        exact mul_right_cancel₀ h hEq
      simp only [PiLp.smul_apply, axis_coordinate, if_neg ha, smul_eq_mul, mul_zero, hnz]
  have hNonzero : u j ≠ 0 := by
    intro h
    have hZero : u = 0 := by simpa only [h, zero_smul] using hAxis
    have hu : ‖u‖ = 1 := (left_singular_basis (operator K)).orthonormal.1 i
    simp [hZero] at hu
  change u ∈ S ↔ e K j ∈ S
  conv_lhs => rw [hAxis]
  constructor
  · intro h
    have h' := S.smul_mem (u j)⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ hNonzero, one_smul] using h'
  · exact S.smul_mem (u j)

private theorem cutoff_conditions (S : Submodule K (Vec K)) :
    ((∀ i : Fin (finrank K (Vec K)), (operator K).singularValues 1 ^ 2 <
        (operator K).singularValues i ^ 2 → left_singular_basis (operator K) i ∈ S) ∧
      (∀ i : Fin (finrank K (Vec K)), (operator K).singularValues i ^ 2 <
        (operator K).singularValues 1 ^ 2 → left_singular_basis (operator K) i ∈ Sᗮ)) ↔
      e K 0 ∈ S ∧ e K 3 ∈ Sᗮ := by
  have hTop (a : Fin 4) (ha : a ≠ 0) : weights a ≠ weights 0 := by
    fin_cases a <;> simp_all [weights]
  have hBottom (a : Fin 4) (ha : a ≠ 3) : weights a ≠ weights 3 := by
    fin_cases a <;> simp_all [weights]
  have hCutoff : (operator K).singularValues 1 ^ 2 = 9 := by
    simpa [weights] using singular_values_sq K (1 : Fin 4)
  have hWeight (i : Fin (finrank K (Vec K))) :
      (operator K).singularValues i ^ 2 = weights (left_index K i) :=
    singular_values_sq K (left_index K i)
  constructor
  · rintro ⟨hHigh, hLow⟩
    let t := left_index K
    refine ⟨(left_basis_on_axis K (t.symm 0) 0 (t.apply_symm_apply _) hTop S).mp ?_,
      (left_basis_on_axis K (t.symm 3) 3 (t.apply_symm_apply _) hBottom Sᗮ).mp ?_⟩
    · apply hHigh
      rw [hCutoff, hWeight, t.apply_symm_apply]
      norm_num [weights]
    · apply hLow
      rw [hCutoff, hWeight, t.apply_symm_apply]
      norm_num [weights]
  · rintro ⟨hFirst, hLast⟩
    constructor
    · intro i hi
      have hj : left_index K i = 0 := by
        rw [hCutoff, hWeight] at hi
        generalize left_index K i = j at hi ⊢
        fin_cases j <;> simp_all [weights]
      exact (left_basis_on_axis K i 0 hj hTop S).mpr hFirst
    · intro i hi
      have hj : left_index K i = 3 := by
        rw [hCutoff, hWeight] at hi
        generalize left_index K i = j at hi ⊢
        fin_cases j <;> simp_all [weights]
        norm_num at hi
      exact (left_basis_on_axis K i 3 hj hBottom Sᗮ).mpr hLast

/-- The proposed best matrix, with the first coordinate fixed and a free middle line. -/
def tie_approximant (q : EuclideanSpace K (Fin 4)) : Matrix (Fin 4) (Fin 4) K :=
  (5 : K) • Matrix.vecMulVec (e K 0) (star (e K 0).ofLp) +
    (3 : K) • Matrix.vecMulVec q (star q.ofLp)

private theorem approximant_operator (q : Vec K) :
    (tie_approximant K q).toEuclideanLin = (5 : K) • (rankOne K (e K 0) (e K 0)).toLinearMap +
      (3 : K) • (rankOne K q q).toLinearMap := by
  have hRankOne (x : Vec K) :
      (Matrix.vecMulVec x (star x.ofLp)).toEuclideanLin = (rankOne K x x).toLinearMap := by
    apply Matrix.toEuclideanLin.symm.injective
    rw [LinearEquiv.symm_apply_apply, symm_toEuclideanLin_rankOne]
  simp only [tie_approximant, map_add, map_smul, hRankOne]

private theorem star_projection_pair_apply (q : Vec K) (h₀ : q 0 = 0) (hq : ‖q‖ = 1)
    (x : Vec K) :
    (pair_plane K q).starProjection x = ⟪e K 0, x⟫_K • e K 0 + ⟪q, x⟫_K • q := by
  let y := ⟪e K 0, x⟫_K • e K 0 + ⟪q, x⟫_K • q
  change (pair_plane K q).starProjection x = y
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ((pair_plane K q).add_mem ((pair_plane K q).smul_mem _ (pair_axis_mem K q))
      ((pair_plane K q).smul_mem _ (pair_vector_mem K q))) ?_
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  change v ∈ Submodule.span K (Set.range (pair K q)) at hv
  have hCross : ⟪e K 0, q⟫_K = 0 := (inner_axis K 0 q).trans h₀
  have hCross' : ⟪q, e K 0⟫_K = 0 := inner_eq_zero_symm.mp hCross
  have hAxis : ⟪e K 0, e K 0⟫_K = 1 := by
    rw [inner_axis, axis_coordinate, if_pos rfl]
  have hSelf : ⟪q, q⟫_K = 1 := by simp [inner_self_eq_norm_sq_to_K, hq]
  induction hv using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      fin_cases i
      · change ⟪e K 0, x - y⟫_K = 0
        simp only [y, inner_sub_right, inner_add_right, inner_smul_right,
          hAxis, hCross, mul_one, mul_zero, add_zero, sub_self]
      · change ⟪q, x - y⟫_K = 0
        simp only [y, inner_sub_right, inner_add_right, inner_smul_right,
          hCross', hSelf, mul_zero, mul_one, zero_add, sub_self]
  | zero => rw [inner_zero_left]
  | add w z _ _ hw hz => rw [inner_add_left, hw, hz, add_zero]
  | smul a w _ hw => rw [inner_smul_left, hw, mul_zero]

private theorem operator_eigenvectors (q : Vec K) (h₀ : q 0 = 0) (h₃ : q 3 = 0) :
    operator K (e K 0) = (5 : K) • e K 0 ∧ operator K q = (3 : K) • q := by
  constructor
  · ext i
    change (operator K (e K 0)) i = ((5 : K) • e K 0) i
    simp only [operator, diagonal_with_tie, apply_diagonal, PiLp.smul_apply, axis_coordinate]
    split_ifs with hi
    · subst i
      rfl
    · simp
  · ext i
    change (operator K q) i = ((3 : K) • q) i
    simp only [operator, diagonal_with_tie, apply_diagonal, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [h₀, h₃]

private theorem approximant_eq_projection (q : Vec K) (hqMid : q ∈ tie_middle_plane K)
    (hq : ‖q‖ = 1) :
    (tie_approximant K q).toEuclideanLin =
      (pair_plane K q).starProjection.toLinearMap.comp (operator K) := by
  obtain ⟨h₀, h₃⟩ := (mem_middle_plane K q).mp hqMid
  obtain ⟨hE, hQ⟩ := operator_eigenvectors K q h₀ h₃
  apply LinearMap.ext
  intro x
  simp only [approximant_operator, LinearMap.add_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, rankOne_apply, LinearMap.comp_apply]
  rw [star_projection_pair_apply K q h₀ hq]
  have move (v : Vec K) (a : K) (ha : star a = a) (hv : operator K v = a • v) :
      ⟪v, operator K x⟫_K • v = a • ⟪v, x⟫_K • v := by
    have ha' : starRingEnd K a = a := ha
    rw [← LinearMap.adjoint_inner_left, operator_adjoint, hv, inner_smul_left, ha', smul_smul]
  rw [move (e K 0) 5 (by simp) hE, move q 3 (by simp) hQ]


private theorem rank_matrix (B : Matrix (Fin 4) (Fin 4) K) :
    B.rank = finrank K B.toEuclideanLin.range := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.rank_eq_finrank_range_toLin B (e K).toBasis (e K).toBasis

open scoped Matrix.Norms.Frobenius

private theorem operator_sub (B : Matrix (Fin 4) (Fin 4) K) :
    operator K - B.toEuclideanLin = (diagonal_with_tie K - B).toEuclideanLin :=
  (map_sub Matrix.toEuclideanLin (diagonal_with_tie K) B).symm

private theorem sq_frobenius_error (B : Matrix (Fin 4) (Fin 4) K) :
    frobenius_sq (operator K - B.toEuclideanLin) = ‖diagonal_with_tie K - B‖ ^ 2 := by
  rw [operator_sub, frobenius_sq_to_euclidean_lin]

private theorem matrix_to_operator_minimal (B : Matrix (Fin 4) (Fin 4) K) :
    (B.rank ≤ 2 ∧ ∀ C : Matrix (Fin 4) (Fin 4) K, C.rank ≤ 2 →
      ‖diagonal_with_tie K - B‖ ≤ ‖diagonal_with_tie K - C‖) ↔
    (finrank K B.toEuclideanLin.range ≤ 2 ∧ ∀ C : Vec K →ₗ[K] Vec K, finrank K C.range ≤ 2 →
      frobenius_sq (operator K - B.toEuclideanLin) ≤ frobenius_sq (operator K - C)) := by
  rw [rank_matrix]
  constructor
  · rintro ⟨hRank, hBest⟩
    refine ⟨hRank, ?_⟩
    intro C hC
    obtain ⟨M, rfl⟩ := Matrix.toEuclideanLin.surjective C
    rw [sq_frobenius_error, sq_frobenius_error]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hBest M ((rank_matrix K M).trans_le hC))
  · rintro ⟨hRank, hBest⟩
    refine ⟨hRank, ?_⟩
    intro C hC
    have hSq := hBest C.toEuclideanLin ((rank_matrix K C).symm.trans_le hC)
    rw [sq_frobenius_error, sq_frobenius_error] at hSq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- 练习 19.2. All and only the Frobenius best rank-at-most-two matrices have the
form $5e_1e_1^* + 3qq^*$, where $q$ is a unit vector in the middle plane. -/
theorem frobenius_optimal_iff (B : Matrix (Fin 4) (Fin 4) K) :
    (B.rank ≤ 2 ∧ ∀ C : Matrix (Fin 4) (Fin 4) K, C.rank ≤ 2 →
      ‖diagonal_with_tie K - B‖ ≤ ‖diagonal_with_tie K - C‖) ↔
      ∃ q : EuclideanSpace K (Fin 4), q ∈ tie_middle_plane K ∧ ‖q‖ = 1 ∧ B = tie_approximant K q := by
  have hRank : 2 < finrank K (operator K).range := by rw [rank_operator]; decide
  rw [matrix_to_operator_minimal K B, is_frobenius_optimal_iff_projection _ _ 2 (by decide) hRank]
  constructor
  · rintro ⟨S, hS, hB, hHigh, hLow⟩
    obtain ⟨h₀, h₃⟩ := (cutoff_conditions K S).mp ⟨hHigh, hLow⟩
    obtain ⟨q, hqMid, hq, rfl⟩ := plane_from_middle_line K S hS h₀ h₃
    refine ⟨q, hqMid, hq, Matrix.toEuclideanLin.injective ?_⟩
    exact hB.trans (approximant_eq_projection K q hqMid hq).symm
  · rintro ⟨q, hqMid, hq, rfl⟩
    obtain ⟨h₀, h₃⟩ := (mem_middle_plane K q).mp hqMid
    obtain ⟨hHigh, hLow⟩ := (cutoff_conditions K (pair_plane K q)).mpr
      ⟨pair_axis_mem K q, last_axis_perpendicular K q h₃⟩
    exact ⟨pair_plane K q, pair_finrank K q h₀ hq, approximant_eq_projection K q hqMid hq,
      hHigh, hLow⟩

private theorem norm_phase_of_smul {q r : Vec K} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    {a : K} (h : a • q = r) : ‖a‖ = 1 := by
  rw [← h, norm_smul, hq, mul_one] at hr
  exact hr

/-- The parameter repeats exactly when the two unit vectors differ by a unit phase. -/
theorem approximant_eq_iff_phase (q r : EuclideanSpace K (Fin 4)) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    tie_approximant K q = tie_approximant K r ↔ ∃ a : K, ‖a‖ = 1 ∧ a • q = r := by
  constructor
  · intro h
    have hOp := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A.toEuclideanLin) h
    change (tie_approximant K q).toEuclideanLin = (tie_approximant K r).toEuclideanLin at hOp
    rw [approximant_operator, approximant_operator] at hOp
    have hRankOne : (rankOne K q q).toLinearMap = (rankOne K r r).toLinearMap :=
      (smul_right_inj (by norm_num : (3 : K) ≠ 0)).mp (add_left_cancel hOp)
    have hEval := LinearMap.congr_fun hRankOne r
    have hSelf : ⟪r, r⟫_K = 1 := by simp [inner_self_eq_norm_sq_to_K, hr]
    have hRatio : ⟪q, r⟫_K • q = r := by simpa only [ContinuousLinearMap.coe_coe,
      rankOne_apply, hSelf, one_smul] using hEval
    exact ⟨⟪q, r⟫_K, norm_phase_of_smul K hq hr hRatio, hRatio⟩
  · rintro ⟨a, ha, rfl⟩
    have hConj : a * star a = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, ha]
      norm_num
    have hRankOne : (rankOne K q q).toLinearMap = (rankOne K (a • q) (a • q)).toLinearMap := by
      apply LinearMap.ext
      intro x
      simp only [ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_left, smul_smul]
      have hPhase : (starRingEnd K) a * ⟪q, x⟫_K * a = ⟪q, x⟫_K := by
        change star a * ⟪q, x⟫_K * a = ⟪q, x⟫_K
        rw [show star a * ⟪q, x⟫_K * a = (a * star a) * ⟪q, x⟫_K by ring, hConj, one_mul]
      rw [hPhase]
    apply Matrix.toEuclideanLin.injective
    rw [approximant_operator, approximant_operator, hRankOne]

/-- Equivalently, the parameter repeats exactly when it represents the same line. -/
theorem approximant_eq_iff_line (q r : EuclideanSpace K (Fin 4)) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    tie_approximant K q = tie_approximant K r ↔ (K ∙ q : Submodule K _) = K ∙ r := by
  rw [approximant_eq_iff_phase K q r hq hr, Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨a, ha, h⟩
    have ha' : a ≠ 0 := by intro hz; simp [hz] at ha
    exact ⟨Units.mk0 a ha', h⟩
  · rintro ⟨a, h⟩
    change (a : K) • q = r at h
    exact ⟨a, norm_phase_of_smul K hq hr h, h⟩

private theorem schatten_frobenius_error (B : Matrix (Fin 4) (Fin 4) K) :
    schatten_norm (operator K - B.toEuclideanLin) 2 = ‖diagonal_with_tie K - B‖ := by
  rw [operator_sub, schatten_two_eq_frobenius]

/-- The minimum Frobenius error over all rank-at-most-two matrices is $√{10}$. -/
theorem minimum_frobenius_error :
    IsLeast {r : ℝ | ∃ B : Matrix (Fin 4) (Fin 4) K, B.rank ≤ 2 ∧
      ‖diagonal_with_tie K - B‖ = r} (Real.sqrt 10) := by
  have hSet :
      {r : ℝ | ∃ B : Vec K →ₗ[K] Vec K, finrank K B.range ≤ 2 ∧
        schatten_norm (operator K - B) 2 = r} =
      {r : ℝ | ∃ B : Matrix (Fin 4) (Fin 4) K, B.rank ≤ 2 ∧ ‖diagonal_with_tie K - B‖ = r} := by
    ext r
    constructor
    · rintro ⟨B, hB, hErr⟩
      obtain ⟨A, rfl⟩ := Matrix.toEuclideanLin.surjective B
      exact ⟨A, (rank_matrix K A).trans_le hB, (schatten_frobenius_error K A).symm.trans hErr⟩
    · rintro ⟨A, hA, hErr⟩
      exact ⟨A.toEuclideanLin, (rank_matrix K A).symm.trans_le hA,
        (schatten_frobenius_error K A).trans hErr⟩
  have sumTail : (∑ i ∈ Finset.Ico 2 4, (operator K).singularValues i ^ (2 : ℝ)) = 10 := by
    have hTwo : (operator K).singularValues 2 ^ 2 = 9 := by
      simpa [weights] using singular_values_sq K (2 : Fin 4)
    have hThree : (operator K).singularValues 3 ^ 2 = 1 := by
      simpa [weights] using singular_values_sq K (3 : Fin 4)
    rw [show Finset.Ico 2 4 = {2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [Real.rpow_two, hTwo, hThree]
  have h := is_least_schatten_low_rank_error (operator K) 2 2 (by norm_num)
  rw [hSet, finrank_euclideanSpace_fin, min_self, sumTail, ← Real.sqrt_eq_rpow] at h
  exact h

end
end MathLibrary.LinearAlgebra.FrobeniusTieExample
