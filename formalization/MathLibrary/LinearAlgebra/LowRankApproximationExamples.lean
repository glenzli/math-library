import MathLibrary.LinearAlgebra.LowRankApproximation
import MathLibrary.LinearAlgebra.TensorProducts
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.LinearAlgebra.LowRankApproximationExamples

open Matrix Module
open MathLibrary.LinearAlgebra.LowRankApproximation
open MathLibrary.LinearAlgebra.TensorProducts (domainSingularValues domainSingularValues_of_gram_basis)
open scoped Matrix.Norms.Frobenius

variable (𝕜 : Type*) [RCLike 𝕜]

private noncomputable def realDiagonal {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.diagonal fun i => (v i : 𝕜)

private theorem singularValues_of_real_diagonal {n : ℕ} (v ordered : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hordered : Antitone ordered)
    (hperm : List.Perm (List.ofFn v) (List.ofFn ordered)) (i : Fin n) :
    (realDiagonal 𝕜 v).toEuclideanLin.singularValues i = ordered i := by
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let T := (realDiagonal 𝕜 v).toEuclideanLin
  have hGram :
      T.adjoint ∘ₗ T = Matrix.toLin b.toBasis b.toBasis (realDiagonal 𝕜 (fun i => v i ^ 2)) := by
    dsimp only [T]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_conjTranspose,
      ← Matrix.toLin_mul]
    congr 1
    unfold realDiagonal
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr
    funext j
    simp [RCLike.star_def, pow_two]
  have heigen (j : Fin n) : (T.adjoint ∘ₗ T) (b j) = (↑(v j ^ 2) : 𝕜) • b j := by
    rw [hGram]
    exact (hasEigenvector_toLin_diagonal (fun j => (↑(v j ^ 2) : 𝕜)) j b.toBasis).apply_eq_smul
  have heq := domainSingularValues_of_gram_basis T b v hv heigen
  let actual : Fin n → ℝ := fun j => T.singularValues j
  have hList : (List.ofFn actual : Multiset ℝ) = (List.ofFn v : Multiset ℝ) := by
    simpa only [domainSingularValues, finrank_euclideanSpace_fin, Fin.univ_val_map, actual] using heq
  have hActual : Antitone actual := fun _ _ h => T.singularValues_antitone h
  have hPerm : List.Perm (List.ofFn actual) (List.ofFn ordered) :=
    (Quotient.exact hList).trans hperm
  exact congrFun (List.ofFn_injective (hPerm.eq_of_pairwise'
    hActual.sortedGE_ofFn.pairwise hordered.sortedGE_ofFn.pairwise)) i

private theorem rank_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    finrank 𝕜 A.toEuclideanLin.range = A.rank :=
  (Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis).symm

private theorem matrix_error_set {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ)
    (err : (EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) → ℝ) :
    {r | ∃ B : Matrix (Fin n) (Fin n) 𝕜, B.rank ≤ k ∧ err (A - B).toEuclideanLin = r} =
    {r | ∃ B : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n),
        finrank 𝕜 B.range ≤ k ∧ err (A.toEuclideanLin - B) = r} := by
  ext r
  constructor
  · rintro ⟨B, hrank, hr⟩
    rw [map_sub] at hr
    exact ⟨B.toEuclideanLin, (rank_toEuclideanLin 𝕜 B).trans_le hrank, hr⟩
  · rintro ⟨B, hrank, hr⟩
    let C := (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := Fin n) (n := Fin n)).symm B
    have hC : C.toEuclideanLin = B := LinearEquiv.apply_symm_apply _ _
    refine ⟨C, by rw [← rank_toEuclideanLin 𝕜 C, hC]; exact hrank, ?_⟩
    rw [map_sub, hC]
    exact hr

private theorem diagonal_7421 (i : Fin 4) :
    (realDiagonal 𝕜 ![7, 4, 2, 1]).toEuclideanLin.singularValues i = (![7, 4, 2, 1] : Fin 4 → ℝ) i := by
  refine singularValues_of_real_diagonal 𝕜 _ _ ?_ ?_ (List.Perm.refl _) i
  · intro j
    fin_cases j <;> norm_num
  · rw [Fin.antitone_iff_succ_le]
    intro j
    fin_cases j <;> norm_num [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, Matrix.cons_val_succ']

private theorem diagonal_54321 (i : Fin 5) :
    (realDiagonal 𝕜 ![5, 4, 3, 2, 1]).toEuclideanLin.singularValues i =
      (![5, 4, 3, 2, 1] : Fin 5 → ℝ) i := by
  refine singularValues_of_real_diagonal 𝕜 _ _ ?_ ?_ (List.Perm.refl _) i
  · intro j
    fin_cases j <;> norm_num
  · rw [Fin.antitone_iff_succ_le]
    intro j
    fin_cases j <;> norm_num [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, Matrix.cons_val_succ']

private theorem diagonal_0021 (i : Fin 4) :
    (realDiagonal 𝕜 ![0, 0, 2, 1]).toEuclideanLin.singularValues i =
      (![2, 1, 0, 0] : Fin 4 → ℝ) i := by
  apply singularValues_of_real_diagonal
  · intro j
    fin_cases j <;> norm_num
  · rw [Fin.antitone_iff_succ_le]
    intro j
    fin_cases j <;> norm_num [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, Matrix.cons_val_succ']
  · simpa [List.ofFn_succ, Fin.succ, Matrix.cons_val_succ'] using
      (List.perm_append_comm (l₁ := ([0, 0] : List ℝ)) (l₂ := [2, 1]))

private theorem operator_error_is_least {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    IsLeast {r | ∃ B : Matrix (Fin n) (Fin n) 𝕜, B.rank ≤ k ∧
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ = r} (A.toEuclideanLin.singularValues k) := by
  rw [matrix_error_set 𝕜 A k (fun L => ‖L.toContinuousLinearMap‖)]
  exact is_least_operator_norm_low_rank_error A.toEuclideanLin k

private theorem schatten_error_is_least {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ)
    (q : ℝ) (hq : 1 ≤ q) :
    IsLeast {r | ∃ B : Matrix (Fin n) (Fin n) 𝕜, B.rank ≤ k ∧
      schatten_norm (A - B).toEuclideanLin q = r}
      ((∑ i ∈ Finset.Ico k n, A.toEuclideanLin.singularValues i ^ q) ^ (1 / q)) := by
  rw [matrix_error_set 𝕜 A k (fun L => schatten_norm L q)]
  simpa only [finrank_euclideanSpace_fin, min_self] using
    is_least_schatten_low_rank_error A.toEuclideanLin k q hq

/-- The three optimal errors for the exercise with diagonal entries 7, 4, 2, 1.
The displayed rank-two diagonal matrix attains all three. -/
theorem diagonal_7421_rank_two_errors :
    let A : Matrix (Fin 4) (Fin 4) 𝕜 :=
      Matrix.diagonal (fun i => (↑((![7, 4, 2, 1] : Fin 4 → ℝ) i) : 𝕜))
    let B : Matrix (Fin 4) (Fin 4) 𝕜 :=
      Matrix.diagonal (fun i => (↑((![7, 4, 0, 0] : Fin 4 → ℝ) i) : 𝕜))
    B.rank = 2 ∧
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ = 2 ∧ ‖A - B‖ = Real.sqrt 5 ∧
      schatten_norm (A - B).toEuclideanLin 1 = 3 ∧
      IsLeast {r | ∃ C : Matrix (Fin 4) (Fin 4) 𝕜, C.rank ≤ 2 ∧
        ‖(A - C).toEuclideanLin.toContinuousLinearMap‖ = r} 2 ∧
      IsLeast {r | ∃ C : Matrix (Fin 4) (Fin 4) 𝕜, C.rank ≤ 2 ∧ ‖A - C‖ = r} (Real.sqrt 5) ∧
      IsLeast {r | ∃ C : Matrix (Fin 4) (Fin 4) 𝕜, C.rank ≤ 2 ∧
        schatten_norm (A - C).toEuclideanLin 1 = r} 3 := by
  classical
  intro A B
  have h2 : A.toEuclideanLin.singularValues 2 = 2 := diagonal_7421 𝕜 (2 : Fin 4)
  have h3 : A.toEuclideanLin.singularValues 3 = 1 := diagonal_7421 𝕜 (3 : Fin 4)
  have hrank : B.rank = 2 := by
    change (realDiagonal 𝕜 ![7, 4, 0, 0]).rank = 2
    unfold realDiagonal
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hs : ((Finset.univ : Finset (Fin 4)).filter
        (fun i => (↑((![7, 4, 0, 0] : Fin 4 → ℝ) i) : 𝕜) ≠ 0)) = {0, 1} := by
      ext i
      fin_cases i <;>
        norm_num [RCLike.ofReal_eq_zero, Matrix.cons_val_succ', Matrix.cons_val_two]
    rw [hs]
    decide
  have hres : A - B = realDiagonal 𝕜 ![0, 0, 2, 1] := by
    change realDiagonal 𝕜 ![7, 4, 2, 1] - realDiagonal 𝕜 ![7, 4, 0, 0] = _
    unfold realDiagonal
    rw [Matrix.diagonal_sub]
    congr
    funext i
    fin_cases i <;> norm_num [Matrix.cons_val_succ', Matrix.cons_val_two]
  have htail (i : Fin 4) :
      (A - B).toEuclideanLin.singularValues i = (![2, 1, 0, 0] : Fin 4 → ℝ) i := by
    rw [hres]
    exact diagonal_0021 𝕜 i
  let R := A.toEuclideanLin - B.toEuclideanLin
  have t0 : R.singularValues 0 = 2 := by simpa only [R, map_sub] using htail 0
  have t1 : R.singularValues 1 = 1 := by simpa only [R, map_sub] using htail 1
  have t2 : R.singularValues 2 = 0 := by simpa only [R, map_sub] using htail 2
  have t3 : R.singularValues 3 = 0 := by simpa only [R, map_sub] using htail 3
  have hsum (q : ℝ) :
      (∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (Fin 4))), R.singularValues i ^ q) =
        2 ^ q + 1 ^ q + 0 ^ q + 0 ^ q := by
    rw [Fin.sum_univ_eq_sum_range (fun i => R.singularValues i ^ q), finrank_euclideanSpace_fin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3]
  have hOp : ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ = 2 := by
    rw [operator_norm_eq_first_singular_value]
    exact htail 0
  have hFrob : ‖A - B‖ = Real.sqrt 5 := by
    rw [← schatten_two_eq_frobenius, Real.sqrt_eq_rpow, map_sub]
    change ((∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (Fin 4))), R.singularValues i ^ (2 : ℝ)) ^
      (1 / (2 : ℝ))) = _
    rw [hsum]
    norm_num [Real.rpow_two]
  have hNuc : schatten_norm (A - B).toEuclideanLin 1 = 3 := by
    rw [map_sub]
    change ((∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (Fin 4))), R.singularValues i ^ (1 : ℝ)) ^
      (1 / (1 : ℝ))) = _
    rw [hsum]
    norm_num
  have optOp := operator_error_is_least 𝕜 A 2
  rw [h2] at optOp
  have optFrob := schatten_error_is_least 𝕜 A 2 2 (by norm_num)
  have tailFrob :
      ((∑ i ∈ Finset.Ico 2 4, A.toEuclideanLin.singularValues i ^ (2 : ℝ)) ^
        (1 / (2 : ℝ))) = Real.sqrt 5 := by
    rw [Real.sqrt_eq_rpow, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ, h2, h3, Real.rpow_two]
  rw [tailFrob] at optFrob
  simp only [schatten_two_eq_frobenius] at optFrob
  have optNuc := schatten_error_is_least 𝕜 A 2 1 (by norm_num)
  have tailNuc :
      ((∑ i ∈ Finset.Ico 2 4, A.toEuclideanLin.singularValues i ^ (1 : ℝ)) ^
        (1 / (1 : ℝ))) = 3 := by
    rw [Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ, h2, h3]
  rw [tailNuc] at optNuc
  exact ⟨hrank, hOp, hFrob, hNuc, optOp, optFrob, optNuc⟩

private theorem is_least_rank_at_threshold {M : Type*} (rank : M → ℕ) (err : M → ℝ)
    (threshold : ℝ) (k : ℕ)
    (hupper : ∃ B, rank B ≤ k ∧ err B ≤ threshold)
    (hlower : ∀ B, rank B < k → threshold < err B) :
    IsLeast {r | ∃ B, rank B = r ∧ err B ≤ threshold} k := by
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hRank, hErr⟩ := hupper
    exact ⟨B, hRank.antisymm (le_of_not_gt fun h => (not_lt_of_ge hErr) (hlower B h)), hErr⟩
  · rintro r ⟨B, rfl, hErr⟩
    exact le_of_not_gt fun h => (not_lt_of_ge hErr) (hlower B h)

/-- For the displayed diagonal matrix and error tolerance three, the smallest ranks
are two in operator norm and three in Frobenius norm. -/
theorem diagonal_54321_least_ranks_at_three :
    let A : Matrix (Fin 5) (Fin 5) 𝕜 :=
      Matrix.diagonal (fun i => (↑((![5, 4, 3, 2, 1] : Fin 5 → ℝ) i) : 𝕜))
    IsLeast {r | ∃ B : Matrix (Fin 5) (Fin 5) 𝕜, B.rank ≤ 1 ∧
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ = r} 4 ∧
      IsLeast {r | ∃ B : Matrix (Fin 5) (Fin 5) 𝕜, B.rank ≤ 2 ∧
        ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ = r} 3 ∧
      IsLeast {r | ∃ B : Matrix (Fin 5) (Fin 5) 𝕜, B.rank ≤ 2 ∧
        ‖A - B‖ = r} (Real.sqrt 14) ∧
      IsLeast {r | ∃ B : Matrix (Fin 5) (Fin 5) 𝕜, B.rank ≤ 3 ∧
        ‖A - B‖ = r} (Real.sqrt 5) ∧
      IsLeast {r | ∃ B : Matrix (Fin 5) (Fin 5) 𝕜, B.rank = r ∧
        ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ≤ 3} 2 ∧
      IsLeast {r | ∃ B : Matrix (Fin 5) (Fin 5) 𝕜, B.rank = r ∧ ‖A - B‖ ≤ 3} 3 := by
  intro A
  have h1 : A.toEuclideanLin.singularValues 1 = 4 := diagonal_54321 𝕜 (1 : Fin 5)
  have h2 : A.toEuclideanLin.singularValues 2 = 3 := diagonal_54321 𝕜 (2 : Fin 5)
  have h3 : A.toEuclideanLin.singularValues 3 = 2 := diagonal_54321 𝕜 (3 : Fin 5)
  have h4 : A.toEuclideanLin.singularValues 4 = 1 := diagonal_54321 𝕜 (4 : Fin 5)
  have hOp1 := operator_error_is_least 𝕜 A 1
  rw [h1] at hOp1
  have hOp2 := operator_error_is_least 𝕜 A 2
  rw [h2] at hOp2
  have hTail2 :
      ((∑ i ∈ Finset.Ico 2 5, A.toEuclideanLin.singularValues i ^ (2 : ℝ)) ^
        (1 / (2 : ℝ))) = Real.sqrt 14 := by
    rw [Real.sqrt_eq_rpow, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ, h2, h3, h4, Real.rpow_two]
  have hTail3 :
      ((∑ i ∈ Finset.Ico 3 5, A.toEuclideanLin.singularValues i ^ (2 : ℝ)) ^
        (1 / (2 : ℝ))) = Real.sqrt 5 := by
    rw [Real.sqrt_eq_rpow, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ, h3, h4, Real.rpow_two]
  have hFrob2 := schatten_error_is_least 𝕜 A 2 2 (by norm_num)
  have hFrob3 := schatten_error_is_least 𝕜 A 3 2 (by norm_num)
  rw [hTail2] at hFrob2
  rw [hTail3] at hFrob3
  simp only [schatten_two_eq_frobenius] at hFrob2 hFrob3
  refine ⟨hOp1, hOp2, hFrob2, hFrob3, ?_, ?_⟩
  · apply is_least_rank_at_threshold
    · obtain ⟨B, hrank, hErr⟩ := hOp2.1
      exact ⟨B, hrank, hErr.le⟩
    · intro B hrank
      exact (show (3 : ℝ) < 4 by norm_num).trans_le
        (hOp1.2 ⟨B, Nat.le_of_lt_succ hrank, rfl⟩)
  · apply is_least_rank_at_threshold
    · obtain ⟨B, hrank, hErr⟩ := hFrob3.1
      exact ⟨B, hrank, hErr.le.trans ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))⟩
    · intro B hrank
      exact ((Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)).mpr (by norm_num)).trans_le
        (hFrob2.2 ⟨B, Nat.le_of_lt_succ hrank, rfl⟩)

private theorem matrix_frobenius_minimum_is_unique {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) (value : ℝ) (hk : 0 < k) (hA : k < finrank 𝕜 A.toEuclideanLin.range)
    (hGap : A.toEuclideanLin.singularValues k < A.toEuclideanLin.singularValues (k - 1))
    (hB : B.rank ≤ k) (hErr : ‖A - B‖ = value)
    (hLeast : IsLeast {r | ∃ C : Matrix (Fin n) (Fin n) 𝕜, C.rank ≤ k ∧ ‖A - C‖ = r} value) :
    ∀ C : Matrix (Fin n) (Fin n) 𝕜, C.rank ≤ k ∧ ‖A - C‖ = value ↔ C = B := by
  intro C
  obtain ⟨L, _, hUnique⟩ :=
    (exists_unique_frobenius_optimal_iff_gap A.toEuclideanLin k hk hA).mpr hGap
  have hOpt (D : Matrix (Fin n) (Fin n) 𝕜) (hD : D.rank ≤ k) (hE : ‖A - D‖ = value) :
      finrank 𝕜 D.toEuclideanLin.range ≤ k ∧
        ∀ N : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n),
          finrank 𝕜 N.range ≤ k →
          frobenius_sq (A.toEuclideanLin - D.toEuclideanLin) ≤ frobenius_sq (A.toEuclideanLin - N) := by
    refine ⟨(rank_toEuclideanLin 𝕜 D).trans_le hD, ?_⟩
    intro N hN
    let M := (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := Fin n) (n := Fin n)).symm N
    have hM : M.toEuclideanLin = N := LinearEquiv.apply_symm_apply _ _
    have hMrank : M.rank ≤ k := by rw [← rank_toEuclideanLin 𝕜 M, hM]; exact hN
    have hLoss : ‖A - D‖ ≤ ‖A - M‖ := hE ▸ hLeast.2 ⟨M, hMrank, rfl⟩
    calc
      frobenius_sq (A.toEuclideanLin - D.toEuclideanLin) = ‖A - D‖ ^ 2 := by
        rw [← map_sub, frobenius_sq_to_euclidean_lin]
      _ ≤ ‖A - M‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hLoss
      _ = frobenius_sq (A.toEuclideanLin - N) := by
        rw [← hM, ← map_sub, frobenius_sq_to_euclidean_lin]
  constructor
  · rintro ⟨hCrank, hCerr⟩
    apply (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := Fin n) (n := Fin n)).injective
    exact (hUnique C.toEuclideanLin (hOpt C hCrank hCerr)).trans
      (hUnique B.toEuclideanLin (hOpt B hB hErr)).symm
  · rintro rfl
    exact ⟨hB, hErr⟩

/-- The strict gap between 4 and 2 makes the displayed Frobenius minimizer unique. -/
theorem diagonal_7421_rank_two_frobenius_unique :
    let A : Matrix (Fin 4) (Fin 4) 𝕜 :=
      Matrix.diagonal (fun i => (↑((![7, 4, 2, 1] : Fin 4 → ℝ) i) : 𝕜))
    let B : Matrix (Fin 4) (Fin 4) 𝕜 :=
      Matrix.diagonal (fun i => (↑((![7, 4, 0, 0] : Fin 4 → ℝ) i) : 𝕜))
    ∀ C : Matrix (Fin 4) (Fin 4) 𝕜, C.rank ≤ 2 ∧ ‖A - C‖ = Real.sqrt 5 ↔ C = B := by
  intro A B
  obtain ⟨hB, _, hErr, _, _, hLeast, _⟩ := diagonal_7421_rank_two_errors 𝕜
  have h1 : A.toEuclideanLin.singularValues 1 = 4 := diagonal_7421 𝕜 (1 : Fin 4)
  have h2 : A.toEuclideanLin.singularValues 2 = 2 := diagonal_7421 𝕜 (2 : Fin 4)
  have hA : 2 < finrank 𝕜 A.toEuclideanLin.range :=
    A.toEuclideanLin.singularValues_pos_iff_lt_finrank_range.mp (by rw [h2]; norm_num)
  have hGap : A.toEuclideanLin.singularValues 2 < A.toEuclideanLin.singularValues (2 - 1) := by
    norm_num [h1, h2]
  exact matrix_frobenius_minimum_is_unique 𝕜 A B 2 (Real.sqrt 5)
    (by norm_num) hA hGap hB.le hErr hLeast

open scoped Matrix.Norms.L2Operator in
private theorem two_diagonal_operator_norm (a b : ℝ) :
    ‖(realDiagonal 𝕜 ![a, b]).toEuclideanLin.toContinuousLinearMap‖ = max |a| |b| := by
  change ‖realDiagonal 𝕜 ![a, b]‖ = _
  rw [realDiagonal, Matrix.l2_opNorm_diagonal, Pi.norm_def, Finset.univ_fin2]
  simp [NNReal.coe_max]

private theorem two_diagonal_frobenius_sq (a b : ℝ) :
    ‖realDiagonal 𝕜 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [realDiagonal, Matrix.frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

private theorem two_diagonal_singular_values (a c : ℝ) (hc : 0 ≤ c) (hac : c ≤ a) (i : Fin 2) :
    (realDiagonal 𝕜 ![a, c]).toEuclideanLin.singularValues i = (![a, c] : Fin 2 → ℝ) i := by
  refine singularValues_of_real_diagonal 𝕜 _ _ ?_ ?_ (List.Perm.refl _) i
  · intro j
    fin_cases j
    · exact hc.trans hac
    · exact hc
  · rw [Fin.antitone_iff_succ_le]
    intro j
    fin_cases j
    exact hac

private theorem two_diagonal_rank_one_family (a c : ℝ) (hc : 0 ≤ c) (hac : c ≤ a) :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := realDiagonal 𝕜 ![a, c]
    let B := fun b : ℝ => realDiagonal 𝕜 ![b, 0]
    (∀ b, (B b).rank ≤ 1 ∧
      ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = max |a - b| c ∧
      ‖A - B b‖ ^ 2 = (a - b) ^ 2 + c ^ 2) ∧
      IsLeast {r | ∃ C : Matrix (Fin 2) (Fin 2) 𝕜, C.rank ≤ 1 ∧
        ‖(A - C).toEuclideanLin.toContinuousLinearMap‖ = r} c ∧
      IsLeast {r | ∃ C : Matrix (Fin 2) (Fin 2) 𝕜, C.rank ≤ 1 ∧ ‖A - C‖ = r} c ∧
      (∀ b, ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = c ↔ a - c ≤ b ∧ b ≤ a + c) ∧
      ∀ b, ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = c ∧ ‖A - B b‖ = c ↔ b = a := by
  intro A B
  have h1 : A.toEuclideanLin.singularValues 1 = c := two_diagonal_singular_values 𝕜 a c hc hac 1
  have hOp := operator_error_is_least 𝕜 A 1
  rw [h1] at hOp
  have hTail :
      ((∑ i ∈ Finset.Ico 1 2, A.toEuclideanLin.singularValues i ^ (2 : ℝ)) ^
        (1 / (2 : ℝ))) = c := by
    rw [Finset.sum_Ico_eq_sum_range, ← Real.sqrt_eq_rpow]
    norm_num [Finset.sum_range_succ, h1, Real.rpow_two, Real.sqrt_sq hc]
  have hFrob := schatten_error_is_least 𝕜 A 1 2 (by norm_num)
  rw [hTail] at hFrob
  simp only [schatten_two_eq_frobenius] at hFrob
  have family (b : ℝ) : (B b).rank ≤ 1 ∧
      ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = max |a - b| c ∧
      ‖A - B b‖ ^ 2 = (a - b) ^ 2 + c ^ 2 := by
    have hr : B b = Matrix.vecMulVec ![(b : 𝕜), 0] ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [B, realDiagonal, vecMulVec_apply, diagonal_apply]
    have hres : A - B b = realDiagonal 𝕜 ![a - b, c] := by
      change realDiagonal 𝕜 ![a, c] - realDiagonal 𝕜 ![b, 0] = _
      unfold realDiagonal
      rw [Matrix.diagonal_sub]
      congr
      funext i
      fin_cases i <;> norm_num [RCLike.ofReal_sub]
    refine ⟨?_, ?_, ?_⟩
    · rw [hr]
      exact Matrix.rank_vecMulVec_le _ _
    · rw [hres, two_diagonal_operator_norm, abs_of_nonneg hc]
    · rw [hres, two_diagonal_frobenius_sq]
  have hInterval (b : ℝ) :
      ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = c ↔ a - c ≤ b ∧ b ≤ a + c := by
    rw [(family b).2.1, max_eq_right_iff, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨family, hOp, hFrob, hInterval, fun b => ?_⟩
  constructor
  · rintro ⟨_, hb⟩
    have hSq := (family b).2.2
    rw [hb] at hSq
    have hz : (a - b) ^ 2 = 0 := by linarith
    have hzero : a - b = 0 := eq_zero_of_pow_eq_zero hz
    linarith
  · intro he
    subst b
    refine ⟨(hInterval a).mpr ⟨sub_le_self _ hc, le_add_of_nonneg_right hc⟩, ?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) hc).mp
    rw [(family a).2.2, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]

/-- The exercise's one-parameter family has operator-norm minimizers on the full interval
from two to six. Only the parameter four also minimizes the Frobenius error. -/
theorem diagonal_42_rank_one_family :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.diagonal (fun i => (↑((![4, 2] : Fin 2 → ℝ) i) : 𝕜))
    let B := fun b : ℝ =>
      Matrix.diagonal (fun i => (↑((![b, 0] : Fin 2 → ℝ) i) : 𝕜))
    (∀ b, (B b).rank ≤ 1 ∧
      ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = max |4 - b| 2 ∧
      ‖A - B b‖ ^ 2 = (4 - b) ^ 2 + 4) ∧
      IsLeast {r | ∃ C : Matrix (Fin 2) (Fin 2) 𝕜, C.rank ≤ 1 ∧
        ‖(A - C).toEuclideanLin.toContinuousLinearMap‖ = r} 2 ∧
      IsLeast {r | ∃ C : Matrix (Fin 2) (Fin 2) 𝕜, C.rank ≤ 1 ∧ ‖A - C‖ = r} 2 ∧
      (∀ b, ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = 2 ↔ 2 ≤ b ∧ b ≤ 6) ∧
      ∀ b, ‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = 2 ∧ ‖A - B b‖ = 2 ↔ b = 4 := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, show (4 : ℝ) - 2 = 2 by norm_num,
    show (4 : ℝ) + 2 = 6 by norm_num] using
    two_diagonal_rank_one_family 𝕜 4 2 (by norm_num) (by norm_num)

/-- For the chapter's diagonal matrix with entries three and one, the displayed
Frobenius minimizer is unique, while the entire stated interval is operator optimal. -/
theorem diagonal_31_rank_one_example :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.diagonal (fun i => (↑((![3, 1] : Fin 2 → ℝ) i) : 𝕜))
    let B := fun b : ℝ =>
      Matrix.diagonal (fun i => (↑((![b, 0] : Fin 2 → ℝ) i) : 𝕜))
    IsLeast {r | ∃ C : Matrix (Fin 2) (Fin 2) 𝕜, C.rank ≤ 1 ∧
      ‖(A - C).toEuclideanLin.toContinuousLinearMap‖ = r} 1 ∧
      IsLeast {r | ∃ C : Matrix (Fin 2) (Fin 2) 𝕜, C.rank ≤ 1 ∧ ‖A - C‖ = r} 1 ∧
      (∀ C : Matrix (Fin 2) (Fin 2) 𝕜, C.rank ≤ 1 ∧ ‖A - C‖ = 1 ↔ C = B 3) ∧
      ∀ b, (B b).rank ≤ 1 ∧
        (‖(A - B b).toEuclideanLin.toContinuousLinearMap‖ = 1 ↔ 2 ≤ b ∧ b ≤ 4) := by
  intro A B
  obtain ⟨family, hOp, hFrob, hInterval, hSame⟩ :=
    two_diagonal_rank_one_family 𝕜 3 1 (by norm_num) (by norm_num)
  have h1 : A.toEuclideanLin.singularValues 1 = 1 :=
    two_diagonal_singular_values 𝕜 3 1 (by norm_num) (by norm_num) 1
  have h0 : A.toEuclideanLin.singularValues 0 = 3 :=
    two_diagonal_singular_values 𝕜 3 1 (by norm_num) (by norm_num) 0
  have hA : 1 < finrank 𝕜 A.toEuclideanLin.range :=
    A.toEuclideanLin.singularValues_pos_iff_lt_finrank_range.mp (by rw [h1]; norm_num)
  have hGap : A.toEuclideanLin.singularValues 1 < A.toEuclideanLin.singularValues (1 - 1) := by
    norm_num [h1, h0]
  refine ⟨hOp, hFrob, matrix_frobenius_minimum_is_unique 𝕜 A (B 3) 1 1
    (by norm_num) hA hGap (family 3).1 ((hSame 3).mpr rfl).2 hFrob, ?_⟩
  intro b
  refine ⟨(family b).1, ?_⟩
  simpa only [show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] using hInterval b

end MathLibrary.LinearAlgebra.LowRankApproximationExamples
